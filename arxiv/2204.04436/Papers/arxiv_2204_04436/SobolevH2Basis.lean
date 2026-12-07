module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_04436.SobolevH2Space
public import Papers.arxiv_2204_04436.SobolevH2Appendix
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Sobolev Space `H²(0, 1)`: Singular Values, Eigenbasis Classification, and Theorem 4.2

This module formalizes the complete eigenpair classification across all three ODE cases, the
complete Hilbert bases `etaH2HilbertBasisSobolev` and `etaH2HilbertBasisL2` in `H²(0, 1)` and
`L₂(0, 1)`, Theorem `\ref{h2basis}`, and the spectral truncation bound `\eqref{eq:R}` from
Felix Bartel, *Error Guarantees for Least Squares Approximation with Noisy Samples in Domain
Adaptation* (`arXiv:2204.04436v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_04436.σH2Sq`, `Papers.arxiv_2204_04436.etaH2Lp`,
  `Papers.arxiv_2204_04436.etaH2Sobolev`: singular values and basis elements.
* `Papers.arxiv_2204_04436.sobolevH2GramOp_etaH2Sobolev`,
  `Papers.arxiv_2204_04436.sobolevH2GramOp_eigenpair_iff`: eigenvalue equations and complete
  eigenpair classification across Cases 1–3.
* `Papers.arxiv_2204_04436.etaH2HilbertBasisSobolev`,
  `Papers.arxiv_2204_04436.etaH2HilbertBasisL2`: complete Hilbert bases in `H²(0, 1)` and
  `L₂(0, 1)`.
* `Papers.arxiv_2204_04436.h2_embedding_singular_values_and_basis`,
  `Papers.arxiv_2204_04436.h2_spectral_truncation_bound`: Theorem 4.2 and `\eqref{eq:R}`.

## Source correspondence

* `paper_expand.tex`: Subsection `\ref{subs:hs}`, `\eqref{eq:R}`,
  Theorem `\ref{h2basis}`, and Appendix `\ref{app:h2}` (Cases 1–3).

## Source notes

* In Appendix `\ref{app:h2}` Case 3 (`σ² > 1`), `(cosh(tx) cos(tx))^{(4)} = -4t⁴ cosh(tx) cos(tx)`
  and `η'''(0) = 2t³(B + C) = 0` give `t = ((σ² - 1)/(4σ²))^{1/4}` and `C = -B`, matching the
  displayed `2 × 2` matrix and determinant `sinh²(t) - sin²(t) ≠ 0` in the paper.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Real

private instance instIsFiniteMeasureUnitIntervalBasis : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact isFiniteMeasure_restrict.mpr (by simp)

local instance instCompleteSpaceSobolevH2UnitBasis : CompleteSpace SobolevH2Unit :=
  isComplete_sobolevH2Unit

private lemma unitIntervalMeasure_eq_restrict :
    unitIntervalMeasure = volume.restrict (unitOpenInterval : Set ℝ) := by
  rw [unitIntervalMeasure_def, unitOpenInterval_coe]

private lemma unitOpenInterval_eq_Ioo :
    unitOpenInterval = ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ :=
  TopologicalSpace.Opens.ext unitOpenInterval_coe

private lemma aeEq_open_of_unit {f g : ℝ → ℝ} (h : f =ᵐ[unitIntervalMeasure] g) :
    f =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)] g := by
  rwa [← unitIntervalMeasure_eq_restrict]

private lemma aeEq_Ioo_of_unit {f g : ℝ → ℝ} (h : f =ᵐ[unitIntervalMeasure] g) :
    f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g := by
  rwa [← unitIntervalMeasure_def]

private lemma ae_Ioo_of_ae_unit {p : ℝ → Prop} (h : ∀ᵐ x ∂unitIntervalMeasure, p x) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), p x := by
  rwa [← unitIntervalMeasure_def]

private lemma ae_mem_Ioo_unit : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unitIntervalMeasure_def]; exact ae_restrict_mem measurableSet_Ioo

private lemma lp_L2_eq_of_ae_eq {u v : Lp ℝ 2 unitIntervalMeasure}
    (h : (u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] (v : ℝ → ℝ)) : u = v := by
  apply ext_inner_right ℝ; intro w; rw [L2.inner_def, L2.inner_def]
  exact integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])

private noncomputable def continuousToL2 {f : ℝ → ℝ} (hf : Continuous f) :
    Lp ℝ 2 unitIntervalMeasure :=
  have hex : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  (MemLp.of_bound hf.aestronglyMeasurable (Classical.choose hex) (by
    rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun x hx ↦
      Classical.choose_spec hex x (Set.Ioo_subset_Icc_self hx))).toLp f

private lemma continuousToL2_coeFn {f : ℝ → ℝ} (hf : Continuous f) :
    (continuousToL2 hf : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f := by
  dsimp only [continuousToL2]; exact MemLp.coeFn_toLp _

private lemma l2_inner_eq_intervalIntegral (u v : Lp ℝ 2 unitIntervalMeasure) :
    ⟪u, v⟫_ℝ = ∫ x in (0 : ℝ)..1, (u : ℝ → ℝ) x * (v : ℝ → ℝ) x := by
  let uf : ℝ → ℝ := fun x ↦ (u : ℝ → ℝ) x
  let vf : ℝ → ℝ := fun x ↦ (v : ℝ → ℝ) x
  change (∫ x, ⟪uf x, vf x⟫_ℝ ∂unitIntervalMeasure) = ∫ x in (0 : ℝ)..1, uf x * vf x
  rw [unitIntervalMeasure_def, setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_congr_ae
    (Filter.Eventually.of_forall fun x _ ↦ by simp [mul_comm])

private lemma intervalIntegral_congr_ae_unit {f g : ℝ → ℝ}
    (h : f =ᵐ[unitIntervalMeasure] g) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (ae_Ioo_of_ae_unit h), volume.ae_ne 1]
    with x hx hne hmem
  rw [Set.uIoc_of_le hab] at hmem
  exact hx ⟨ha.trans_lt hmem.1, lt_of_le_of_ne (hmem.2.trans hb) hne⟩

private lemma intervalIntegral_mul_congr_unit01 {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[unitIntervalMeasure] f₂) (hg : g₁ =ᵐ[unitIntervalMeasure] g₂) :
    (∫ x in (0 : ℝ)..1, f₁ x * g₁ x) = ∫ x in (0 : ℝ)..1, f₂ x * g₂ x :=
  intervalIntegral_congr_ae_unit (hf.mul hg) 0 1 le_rfl zero_le_one le_rfl

private lemma integrableOn_Ioo_of_L2 (w : Lp ℝ 2 unitIntervalMeasure) :
    IntegrableOn (w : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume := by
  let wf : ℝ → ℝ := fun x ↦ (w : ℝ → ℝ) x
  change IntegrableOn wf (Set.Ioo (0 : ℝ) 1) volume
  rw [IntegrableOn, ← unitIntervalMeasure_def]
  exact (MeasureTheory.Lp.memLp w).integrable (by norm_num)

private lemma duBoisReymond_eigenpair_regularity {u : SobolevH2Unit} {μ : ℝ}
    (hμ : μ ≠ 0) (heig : sobolevH2GramOp u = μ • u) :
    ∃ η₀ η₁ η₂ η₃ : ℝ → ℝ,
      Continuous η₀ ∧ Continuous η₁ ∧ Continuous η₂ ∧ Continuous η₃ ∧
      (∀ x : ℝ, HasDerivAt η₀ (η₁ x) x) ∧
      (∀ x : ℝ, HasDerivAt η₁ (η₂ x) x) ∧
      (∀ x : ℝ, HasDerivAt η₂ (η₃ x) x) ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt η₃ (((1 - μ) / μ) * η₀ x) (Set.Ici x) x) ∧
      η₂ 0 = 0 ∧ η₂ 1 = 0 ∧ η₃ 0 = 0 ∧ η₃ 1 = 0 ∧
      (sobolevH2ToL2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] η₀ := by
  obtain ⟨φ, φ', hφ_cont, hφ'_cont, hφ_deriv, _, _, hφ_ae, hφ'_ae, _, _⟩ :=
    sobolevH2_exists_c1_representative u
  let α : ℝ := (1 - μ) / μ
  let U1 : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, α * φ s
  let U2 : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, U1 t
  have hU1_deriv : ∀ x : ℝ, HasDerivAt U1 (α * φ x) x := fun x ↦
    ((continuous_const.mul hφ_cont).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hU1_cont : Continuous U1 :=
    continuous_iff_continuousAt.mpr fun x ↦ (hU1_deriv x).continuousAt
  have hU2_deriv : ∀ x : ℝ, HasDerivAt U2 (U1 x) x := fun x ↦
    (hU1_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hU2_cont : Continuous U2 :=
    continuous_iff_continuousAt.mpr fun x ↦ (hU2_deriv x).continuousAt
  have hU1_zero : U1 0 = 0 := intervalIntegral.integral_same
  have hU2_zero : U2 0 = 0 := intervalIntegral.integral_same
  have h_var : ∀ h : SobolevH2Unit,
      ⟪sobolevH2Deriv2L2 u, sobolevH2Deriv2L2 h⟫_ℝ =
        α * ⟪sobolevH2ToL2 u, sobolevH2ToL2 h⟫_ℝ := fun h ↦ by
    have hinner : ⟪sobolevH2GramOp u, h⟫_ℝ = μ * ⟪u, h⟫_ℝ := by
      rw [heig]; exact inner_smul_left _ _ _
    rw [sobolevH2GramOp_inner, sobolevH2Unit_inner_eq] at hinner
    have h1 : μ * ⟪sobolevH2Deriv2L2 u, sobolevH2Deriv2L2 h⟫_ℝ =
        (1 - μ) * ⟪sobolevH2ToL2 u, sobolevH2ToL2 h⟫_ℝ := by linarith
    dsimp only [α]; field_simp [hμ]; linarith
  have hU2_ac : AbsolutelyContinuousOnInterval U2 0 1 := by
    have hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ U2 U1 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (hU2_cont.locallyIntegrable.locallyIntegrableOn _)
        (hU1_cont.locallyIntegrable.locallyIntegrableOn _)
        fun x _ ↦ by simpa using (hU2_deriv x).hasFDerivAt.hasLineDerivAt 1
    exact hw.absolutelyContinuousOnInterval
      ((hU1_cont.intervalIntegrable 0 1).1.mono_set Set.Ioo_subset_Ioc_self)
      hU2_cont.continuousOn Filter.EventuallyEq.rfl zero_le_one
  have h_ibp_var : ∀ h : SobolevH2Unit, ∀ ψ ψ' : ℝ → ℝ,
      Continuous ψ' → (∀ x : ℝ, HasDerivAt ψ (ψ' x) x) →
      AbsolutelyContinuousOnInterval ψ' 0 1 →
      (∀ᵐ x, x ∈ Set.uIoc (0 : ℝ) 1 → HasDerivAt ψ' ((sobolevH2Deriv2L2 h : ℝ → ℝ) x) x) →
      (sobolevH2ToL2 h : ℝ → ℝ) =ᵐ[unitIntervalMeasure] ψ →
      ⟪sobolevH2Deriv2L2 u, sobolevH2Deriv2L2 h⟫_ℝ =
        U1 1 * ψ 1 - U2 1 * ψ' 1 + ∫ x in (0 : ℝ)..1, U2 x * (sobolevH2Deriv2L2 h : ℝ → ℝ) x := by
    intro h ψ ψ' hψ'_c hψ_d hψ'_ac hψ'_ae hψ_ae
    have hl2 : α * ⟪sobolevH2ToL2 u, sobolevH2ToL2 h⟫_ℝ =
        ∫ x in (0 : ℝ)..1, (α * φ x) * ψ x := by
      rw [l2_inner_eq_intervalIntegral, intervalIntegral_mul_congr_unit01 hφ_ae hψ_ae,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ by ring)
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hU1_deriv x) (fun x _ ↦ hψ_d x)
      ((continuous_const.mul hφ_cont).intervalIntegrable 0 1) (hψ'_c.intervalIntegrable 0 1)
    have hibp2 := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hU2_ac hψ'_ac (Filter.Eventually.of_forall fun x _ ↦ hU2_deriv x) hψ'_ae
    rw [hU1_zero, zero_mul, sub_zero] at hibp1
    rw [hU2_zero, zero_mul, sub_zero] at hibp2
    rw [h_var h, hl2, hibp2, hibp1]; ring
  have h_poly_zero : ∀ {ψ ψ' : ℝ → ℝ} (hψ : Continuous ψ) (hψ' : Continuous ψ')
      (hd1 : ∀ x, HasDerivAt ψ (ψ' x) x) (hd2 : ∀ x, HasDerivAt ψ' 0 x)
      (hac : AbsolutelyContinuousOnInterval ψ' 0 1),
      U1 1 * ψ 1 - U2 1 * ψ' 1 = 0 := by
    intro ψ ψ' hψ hψ' hd1 hd2 hac
    let hp : SobolevH2Unit := sobolevH2OfC2 hψ hψ' continuous_const hd1 hd2
    have h0_ae : (sobolevH2Deriv2L2 hp : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun _ ↦ (0 : ℝ) :=
      sobolevH2Deriv2L2_ofC2_ae hψ hψ' continuous_const hd1 hd2
    have hderiv_ae : ∀ᵐ x, x ∈ Set.uIoc (0 : ℝ) 1 →
        HasDerivAt ψ' ((sobolevH2Deriv2L2 hp : ℝ → ℝ) x) x := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (ae_Ioo_of_ae_unit h0_ae),
        volume.ae_ne 1] with x hx hne hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      rw [hx ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩]; exact hd2 x
    have hibp := h_ibp_var hp ψ ψ' hψ' hd1 hac hderiv_ae
      (sobolevH2ToL2_ofC2_ae hψ hψ' continuous_const hd1 hd2)
    have hL : ⟪sobolevH2Deriv2L2 u, sobolevH2Deriv2L2 hp⟫_ℝ = 0 := by
      rw [l2_inner_eq_intervalIntegral,
        intervalIntegral_mul_congr_unit01 Filter.EventuallyEq.rfl h0_ae]; simp
    have hR : (∫ x in (0 : ℝ)..1, U2 x * (sobolevH2Deriv2L2 hp : ℝ → ℝ) x) = 0 := by
      rw [intervalIntegral_mul_congr_unit01 Filter.EventuallyEq.rfl h0_ae]; simp
    linarith
  have hU1_one : U1 1 = 0 := by
    have h := h_poly_zero (ψ := fun _ ↦ (1 : ℝ)) (ψ' := fun _ ↦ 0)
      continuous_const continuous_const (fun x ↦ hasDerivAt_const x 1)
      (fun x ↦ hasDerivAt_const x 0)
      ((LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval)
    linarith
  have hU2_one : U2 1 = 0 := by
    have h := h_poly_zero (ψ := id) (ψ' := fun _ ↦ (1 : ℝ))
      continuous_id continuous_const (fun x ↦ hasDerivAt_id x) (fun x ↦ hasDerivAt_const x 1)
      ((LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval)
    rw [hU1_one, zero_mul, zero_sub] at h; simpa using h
  let g : Lp ℝ 2 unitIntervalMeasure := sobolevH2Deriv2L2 u - continuousToL2 hU2_cont
  let g_ext : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (g : ℝ → ℝ)
  have hg_int : IntegrableOn g_ext (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_Ioo_of_L2 g).congr_fun
      (fun x hx ↦ (Set.indicator_of_mem hx _).symm) measurableSet_Ioo
  have hg_all : Integrable g_ext volume :=
    (integrableOn_Ioo_of_L2 g).integrable_indicator measurableSet_Ioo
  let g1 : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g_ext s
  let g0 : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g1 t
  have hg1_cont : Continuous g1 :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hg_all.intervalIntegrable) 0
  have hg0_deriv : ∀ x : ℝ, HasDerivAt g0 (g1 x) x := fun x ↦
    (hg1_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hg0_cont : Continuous g0 :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg0_deriv x).continuousAt
  have hg1_weak : TauCeti.HasWeakLineDerivOn volume unitOpenInterval
      (continuousToL2 hg1_cont : ℝ → ℝ) (g : ℝ → ℝ) 1 := by
    rw [unitOpenInterval_eq_Ioo]
    have h1 : g1 =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (continuousToL2 hg1_cont : ℝ → ℝ) :=
      (aeEq_Ioo_of_unit (continuousToL2_coeFn hg1_cont)).symm
    have h2 : g_ext =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (g : ℝ → ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact Set.indicator_of_mem hx _
    exact ((TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg_int).congr_ae h1).congr_ae_deriv
      h2
  have hg0_weak : TauCeti.HasWeakLineDerivOn volume unitOpenInterval
      (continuousToL2 hg0_cont : ℝ → ℝ) (continuousToL2 hg1_cont : ℝ → ℝ) 1 := by
    have hw : TauCeti.HasWeakLineDerivOn volume unitOpenInterval g0 g1 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (hg0_cont.locallyIntegrable.locallyIntegrableOn _)
        (hg1_cont.locallyIntegrable.locallyIntegrableOn _)
        fun x _ ↦ by simpa using (hg0_deriv x).hasFDerivAt.hasLineDerivAt 1
    exact (hw.congr_ae (aeEq_open_of_unit (continuousToL2_coeFn hg0_cont)).symm).congr_ae_deriv
      (aeEq_open_of_unit (continuousToL2_coeFn hg1_cont)).symm
  let h0 : SobolevH2Unit := sobolevH2Mk (continuousToL2 hg0_cont) (continuousToL2 hg1_cont) g
    hg0_weak hg1_weak
  have hg_zero : g = 0 := by
    have hh0_repr : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩
        (continuousToL2 hg1_cont : ℝ → ℝ) (g : ℝ → ℝ) 1 := by rwa [← unitOpenInterval_eq_Ioo]
    have hg1_ac : AbsolutelyContinuousOnInterval g1 0 1 :=
      hh0_repr.absolutelyContinuousOnInterval (integrableOn_Ioo_of_L2 g) hg1_cont.continuousOn
        (aeEq_Ioo_of_unit (continuousToL2_coeFn hg1_cont)) zero_le_one
    have hg1_ae_deriv : ∀ᵐ x, x ∈ Set.uIoc (0 : ℝ) 1 →
        HasDerivAt g1 ((sobolevH2Deriv2L2 h0 : ℝ → ℝ) x) x := by
      have hm : sobolevH2Deriv2L2 h0 = g := sobolevH2Deriv2L2_mk _ _ _ _ _
      rw [hm]
      exact hh0_repr.ae_hasDerivAt hg1_cont.continuousOn
        (aeEq_Ioo_of_unit (continuousToL2_coeFn hg1_cont)) zero_le_one
    have h0_ae : (sobolevH2ToL2 h0 : ℝ → ℝ) =ᵐ[unitIntervalMeasure] g0 := by
      have hm : sobolevH2ToL2 h0 = continuousToL2 hg0_cont := sobolevH2ToL2_mk _ _ _ _ _
      rw [hm]
      exact continuousToL2_coeFn hg0_cont
    have hibp := h_ibp_var h0 g0 g1 hg1_cont hg0_deriv hg1_ac hg1_ae_deriv h0_ae
    rw [hU1_one, hU2_one, zero_mul, zero_mul, sub_zero, zero_add] at hibp
    have hinner : ⟪g, g⟫_ℝ = 0 := by
      have hsub : ⟪sobolevH2Deriv2L2 u - continuousToL2 hU2_cont, sobolevH2Deriv2L2 h0⟫_ℝ = 0 := by
        rw [inner_sub_left, hibp,
          show sobolevH2Deriv2L2 h0 = g from sobolevH2Deriv2L2_mk _ _ _ _ _,
          l2_inner_eq_intervalIntegral,
          intervalIntegral_mul_congr_unit01 (continuousToL2_coeFn hU2_cont)
            Filter.EventuallyEq.rfl, sub_self]
      have hm : sobolevH2Deriv2L2 h0 = g := sobolevH2Deriv2L2_mk _ _ _ _ _
      have hg_def : sobolevH2Deriv2L2 u - continuousToL2 hU2_cont = g := rfl
      rwa [hm, hg_def] at hsub
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hinner
  have hu2_eq : (sobolevH2Deriv2L2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] U2 := by
    rw [show sobolevH2Deriv2L2 u = continuousToL2 hU2_cont from sub_eq_zero.mp hg_zero]
    exact continuousToL2_coeFn hU2_cont
  let η₁ : ℝ → ℝ := fun x ↦ φ' 0 + ∫ s in (0 : ℝ)..x, U2 s
  let η₀ : ℝ → ℝ := fun x ↦ φ 0 + ∫ t in (0 : ℝ)..x, η₁ t
  have hη₁_deriv : ∀ x : ℝ, HasDerivAt η₁ (U2 x) x := fun x ↦
    ((hU2_cont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add (φ' 0)
  have hη₁_cont : Continuous η₁ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hη₁_deriv x).continuousAt
  have hη₀_deriv : ∀ x : ℝ, HasDerivAt η₀ (η₁ x) x := fun x ↦
    ((hη₁_cont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add (φ 0)
  have hη₀_cont : Continuous η₀ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hη₀_deriv x).continuousAt
  have hη₁_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, η₁ x = φ' x := fun x hx ↦ by
    have h2' : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩
        (sobolevH2Deriv1L2 u : ℝ → ℝ) (sobolevH2Deriv2L2 u : ℝ → ℝ) 1 := by
      rw [← unitOpenInterval_eq_Ioo]; exact (sobolevH2Deriv1L2_spec u).2
    have hftc := h2'.integral_eq_sub (integrableOn_Ioo_of_L2 _) hφ'_cont.continuousOn
      (aeEq_Ioo_of_unit hφ'_ae) ⟨le_rfl, zero_le_one⟩ hx
    rw [intervalIntegral_congr_ae_unit hu2_eq 0 x le_rfl hx.1 hx.2] at hftc
    simp [η₁, hftc]
  have hη₀_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, η₀ x = φ x := fun x hx ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hφ_deriv t) (hφ'_cont.intervalIntegrable 0 x)
    have hcongr : (∫ t in (0 : ℝ)..x, η₁ t) = ∫ t in (0 : ℝ)..x, φ' t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hx.1] at ht; exact hη₁_eq t ⟨ht.1, ht.2.trans hx.2⟩
    rw [← hcongr] at hftc; simp [η₀, hftc]
  have hη₀_ae : (sobolevH2ToL2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] η₀ := by
    filter_upwards [hφ_ae, ae_mem_Ioo_unit] with x hx hx01
    exact hx.trans (hη₀_eq x (Set.Ioo_subset_Icc_self hx01)).symm
  refine ⟨η₀, η₁, U2, U1, hη₀_cont, hη₁_cont, hU2_cont, hU1_cont,
    hη₀_deriv, hη₁_deriv, hU2_deriv, ?_, hU2_zero, hU2_one, hU1_zero, hU1_one, hη₀_ae⟩
  intro x hx
  have h := (hU1_deriv x).hasDerivWithinAt (s := Set.Ici x)
  rwa [hη₀_eq x ⟨hx.1, hx.2.le⟩]

private lemma ode4_uniqueness {f0 f1 f2 f3 : ℝ → ℝ} {α : ℝ}
    (hc0 : ContinuousOn f0 (Set.Icc 0 1)) (hc1 : ContinuousOn f1 (Set.Icc 0 1))
    (hc2 : ContinuousOn f2 (Set.Icc 0 1)) (hc3 : ContinuousOn f3 (Set.Icc 0 1))
    (hd0 : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt f0 (f1 x) (Set.Ici x) x)
    (hd1 : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt f1 (f2 x) (Set.Ici x) x)
    (hd2 : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt f2 (f3 x) (Set.Ici x) x)
    (hd3 : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt f3 (α * f0 x) (Set.Ici x) x)
    (hz0 : f0 0 = 0) (hz1 : f1 0 = 0) (hz2 : f2 0 = 0) (hz3 : f3 0 = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f0 x = 0 ∧ f1 x = 0 ∧ f2 x = 0 ∧ f3 x = 0 := by
  let F : ℝ → (Fin 4 → ℝ) := fun x ↦ ![f0 x, f1 x, f2 x, f3 x]
  let F' : ℝ → (Fin 4 → ℝ) := fun x ↦ ![f1 x, f2 x, f3 x, α * f0 x]
  have hFc : ContinuousOn F (Set.Icc 0 1) :=
    continuousOn_pi.mpr fun i ↦ by fin_cases i <;> assumption
  have hFd : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt F (F' x) (Set.Ici x) x := by
    intro x hx; rw [hasDerivWithinAt_pi]; intro i; fin_cases i
    · exact hd0 x hx
    · exact hd1 x hx
    · exact hd2 x hx
    · exact hd3 x hx
  have hF0 : F 0 = 0 := by ext i; fin_cases i <;> simp [F, hz0, hz1, hz2, hz3]
  have hbound : ∀ x ∈ Set.Ico (0 : ℝ) 1, ‖F' x‖ ≤ max 1 |α| * ‖F x‖ := by
    intro x _
    have hK1 : 1 ≤ max 1 |α| := le_max_left 1 |α|
    have hK0 : 0 ≤ max 1 |α| := le_trans zero_le_one hK1
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg (F x)))).mpr fun i ↦ ?_
    fin_cases i
    · exact (norm_le_pi_norm (F x) 1).trans (le_mul_of_one_le_left (norm_nonneg _) hK1)
    · exact (norm_le_pi_norm (F x) 2).trans (le_mul_of_one_le_left (norm_nonneg _) hK1)
    · exact (norm_le_pi_norm (F x) 3).trans (le_mul_of_one_le_left (norm_nonneg _) hK1)
    · change ‖α * f0 x‖ ≤ max 1 |α| * ‖F x‖
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (le_max_right 1 |α|) (norm_le_pi_norm (F x) 0) (abs_nonneg _) hK0
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hFc hFd hF0 hbound
  intro x hx; have hx0 := hzero x hx
  exact ⟨congrFun hx0 0, congrFun hx0 1, congrFun hx0 2, congrFun hx0 3⟩

private lemma hasDerivAt_hypTrig4 (t a b c d x : ℝ) :
    HasDerivAt (fun y ↦ a * Real.cosh (t * y) + b * Real.sinh (t * y) +
        c * Real.cos (t * y) + d * Real.sin (t * y))
      (t * (b * Real.cosh (t * x) + a * Real.sinh (t * x) +
        d * Real.cos (t * x) - c * Real.sin (t * x))) x := by
  have hm : HasDerivAt (fun y ↦ t * y) t x := by simpa using (hasDerivAt_id x).const_mul t
  convert (((hm.cosh.const_mul a).fun_add (hm.sinh.const_mul b)).fun_add
    (hm.cos.const_mul c)).fun_add (hm.sin.const_mul d) using 1
  ring

private lemma no_eigenvalue_gt_one_case3 {u : SobolevH2Unit} {μ : ℝ}
    (hu : u ≠ 0) (hμ : 1 < μ) (heig : sobolevH2GramOp u = μ • u) : False := by
  obtain ⟨η₀, η₁, η₂, η₃, hη₀c, hη₁c, hη₂c, hη₃c, hη₀d, hη₁d, hη₂d, hη₃d,
    h20, h21, h30, h31, hη₀ae⟩ := duBoisReymond_eigenpair_regularity (by linarith) heig
  let r : ℝ := (μ - 1) / μ
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  let t : ℝ := (r / 4) ^ (1 / 4 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht4 : 4 * t ^ 4 = r := by
    have h : t ^ 4 = r / 4 := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hα : (1 - μ) / μ = -(4 * t ^ 4) := by
    rw [ht4]; dsimp only [r]; field_simp [show μ ≠ 0 by linarith]; ring
  let A : ℝ := η₀ 0
  let B : ℝ := η₁ 0 / (2 * t)
  let v : ℝ → ℝ := fun x ↦ A * (Real.cosh (t * x) * Real.cos (t * x)) +
    B * (Real.cosh (t * x) * Real.sin (t * x) + Real.sinh (t * x) * Real.cos (t * x))
  let v1 : ℝ → ℝ := fun x ↦ A * t * (Real.sinh (t * x) * Real.cos (t * x) -
    Real.cosh (t * x) * Real.sin (t * x)) + 2 * B * t * (Real.cosh (t * x) * Real.cos (t * x))
  let v2 : ℝ → ℝ := fun x ↦ -2 * t ^ 2 * (A * (Real.sinh (t * x) * Real.sin (t * x)) -
    B * (Real.sinh (t * x) * Real.cos (t * x) - Real.cosh (t * x) * Real.sin (t * x)))
  let v3 : ℝ → ℝ := fun x ↦ -2 * t ^ 3 * (A * (Real.sinh (t * x) * Real.cos (t * x) +
    Real.cosh (t * x) * Real.sin (t * x)) + 2 * B * (Real.sinh (t * x) * Real.sin (t * x)))
  have hv_d : ∀ x : ℝ, HasDerivAt v (v1 x) x := fun x ↦ by
    have hm : HasDerivAt (fun y ↦ t * y) t x := by simpa using (hasDerivAt_id x).const_mul t
    convert ((hm.cosh.mul hm.cos).const_mul A).fun_add
      (((hm.cosh.mul hm.sin).fun_add (hm.sinh.mul hm.cos)).const_mul B) using 1
    simp only [v1]; ring
  have hv1_d : ∀ x : ℝ, HasDerivAt v1 (v2 x) x := fun x ↦ by
    have hm : HasDerivAt (fun y ↦ t * y) t x := by simpa using (hasDerivAt_id x).const_mul t
    convert (((hm.sinh.mul hm.cos).fun_sub (hm.cosh.mul hm.sin)).const_mul (A * t)).fun_add
      ((hm.cosh.mul hm.cos).const_mul (2 * B * t)) using 1
    simp only [v2]; ring
  have hv2_d : ∀ x : ℝ, HasDerivAt v2 (v3 x) x := fun x ↦ by
    have hm : HasDerivAt (fun y ↦ t * y) t x := by simpa using (hasDerivAt_id x).const_mul t
    convert (((hm.sinh.mul hm.sin).const_mul A).fun_sub
      (((hm.sinh.mul hm.cos).fun_sub (hm.cosh.mul hm.sin)).const_mul B)).const_mul
      (-2 * t ^ 2) using 1
    simp only [v3]; ring
  have hv3_d : ∀ x : ℝ, HasDerivAt v3 (((1 - μ) / μ) * v x) x := fun x ↦ by
    have hm : HasDerivAt (fun y ↦ t * y) t x := by simpa using (hasDerivAt_id x).const_mul t
    convert ((((hm.sinh.mul hm.cos).fun_add (hm.cosh.mul hm.sin)).const_mul A).fun_add
      ((hm.sinh.mul hm.sin).const_mul (2 * B))).const_mul (-2 * t ^ 3) using 1
    rw [hα]; simp only [v]; ring
  have hode := ode4_uniqueness (α := (1 - μ) / μ) (hη₀c.continuousOn.sub (by fun_prop))
    (hη₁c.continuousOn.sub (by fun_prop)) (hη₂c.continuousOn.sub (by fun_prop))
    (hη₃c.continuousOn.sub (by fun_prop))
    (fun x _ ↦ ((hη₀d x).sub (hv_d x)).hasDerivWithinAt)
    (fun x _ ↦ ((hη₁d x).sub (hv1_d x)).hasDerivWithinAt)
    (fun x _ ↦ ((hη₂d x).sub (hv2_d x)).hasDerivWithinAt)
    (fun x hx ↦ by
      have h := (hη₃d x hx).sub (hv3_d x).hasDerivWithinAt
      convert h using 1; simp [mul_sub])
    (by simp [v, A])
    (by
      dsimp only [v1, B]
      simp only [Pi.sub_apply, mul_zero, Real.sinh_zero, Real.sin_zero, Real.cosh_zero,
        Real.cos_zero]
      field_simp [ht.ne']; ring)
    (by simp [v2, h20]) (by simp [v3, h30])
  have hv2_1 : v2 1 = 0 := by
    have h := (hode 1 ⟨zero_le_one, le_rfl⟩).2.2.1
    change η₂ 1 - v2 1 = 0 at h
    linarith [h21]
  have hv3_1 : v3 1 = 0 := by
    have h := (hode 1 ⟨zero_le_one, le_rfl⟩).2.2.2
    change η₃ 1 - v3 1 = 0 at h
    linarith [h31]
  have e1 : A * (Real.sinh t * Real.sin t) -
      B * (Real.sinh t * Real.cos t - Real.cosh t * Real.sin t) = 0 := by
    have : -2 * t ^ 2 * (A * (Real.sinh t * Real.sin t) -
        B * (Real.sinh t * Real.cos t - Real.cosh t * Real.sin t)) = 0 := by
      simpa [v2] using hv2_1
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have e2 : A * (Real.sinh t * Real.cos t + Real.cosh t * Real.sin t) +
      2 * B * (Real.sinh t * Real.sin t) = 0 := by
    have : -2 * t ^ 3 * (A * (Real.sinh t * Real.cos t + Real.cosh t * Real.sin t) +
        2 * B * (Real.sinh t * Real.sin t)) = 0 := by simpa [v3] using hv3_1
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have hdet_pos : 0 < Real.sinh t ^ 2 - Real.sin t ^ 2 := by
    have h1 : |Real.sin t| ≤ t := by
      have hftc : Real.sin t = ∫ x in (0 : ℝ)..t, Real.cos x := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
          (Real.continuous_cos.intervalIntegrable 0 t), Real.sin_zero, sub_zero]
      rw [hftc]
      refine (intervalIntegral.abs_integral_le_integral_abs ht.le).trans ?_
      calc (∫ x in (0 : ℝ)..t, |Real.cos x|)
          ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
            intervalIntegral.integral_mono_on ht.le
              (Real.continuous_cos.abs.intervalIntegrable 0 t) intervalIntegrable_const
              fun x _ ↦ Real.abs_cos_le_one x
        _ = t := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hlt : |Real.sin t| < Real.sinh t := h1.trans_lt (Real.self_lt_sinh_iff.mpr ht)
    have hsq : |Real.sin t| ^ 2 < Real.sinh t ^ 2 := by nlinarith [abs_nonneg (Real.sin t)]
    rw [sq_abs] at hsq; linarith
  have hA0 : A = 0 := by
    have hcomb : A * (Real.sinh t ^ 2 - Real.sin t ^ 2) = 0 := by
      linear_combination 2 * (Real.sinh t * Real.sin t) * e1 +
        (Real.sinh t * Real.cos t - Real.cosh t * Real.sin t) * e2 -
        A * Real.sinh t ^ 2 * Real.sin_sq_add_cos_sq t +
        A * Real.sin t ^ 2 * Real.cosh_sq_sub_sinh_sq t
    exact (mul_eq_zero.mp hcomb).resolve_right hdet_pos.ne'
  have hB0 : B = 0 := by
    have hcomb : B * (Real.sinh t ^ 2 - Real.sin t ^ 2) = 0 := by
      linear_combination (Real.sinh t * Real.sin t) * e2 -
        (Real.sinh t * Real.cos t + Real.cosh t * Real.sin t) * e1 -
        B * Real.sinh t ^ 2 * Real.sin_sq_add_cos_sq t +
        B * Real.sin t ^ 2 * Real.cosh_sq_sub_sinh_sq t
    exact (mul_eq_zero.mp hcomb).resolve_right hdet_pos.ne'
  have hu0 : sobolevH2ToL2 u = 0 := lp_L2_eq_of_ae_eq (by
    filter_upwards [hη₀ae, Lp.coeFn_zero ℝ 2 unitIntervalMeasure, ae_mem_Ioo_unit]
      with x hx hz hx01
    have hsub := (hode x (Set.Ioo_subset_Icc_self hx01)).1
    have hvx : v x = 0 := by simp [v, hA0, hB0]
    rw [hx, sub_eq_zero.mp hsub, hvx, hz]; rfl)
  exact hu (sobolevH2ToL2_injective (hu0.trans sobolevH2ToL2.map_zero.symm))

/-! ### Singular Values, Eigenbasis, Completeness, and Theorem 4.2 -/

/-- Squared singular values `σ_k²` of `Id : H²(0, 1) ↪ L₂(0, 1)`:
`σ₀² = σ₁² = 1`, and `σ_k² = 1 / (1 + t_k⁴)` for `k ≥ 2`. -/
noncomputable def σH2Sq (k : ℕ) : ℝ :=
  if k < 2 then 1 else 1 / (1 + tH2 k ^ 4)

theorem σH2Sq_def : σH2Sq = fun k : ℕ ↦ if k < 2 then 1 else 1 / (1 + tH2 k ^ 4) := by rfl

@[simp]
theorem σH2Sq_apply (k : ℕ) : σH2Sq k = if k < 2 then 1 else 1 / (1 + tH2 k ^ 4) := by rfl

private lemma σH2Sq_zero : σH2Sq 0 = 1 := by simp

private lemma σH2Sq_one : σH2Sq 1 = 1 := by simp

theorem σH2Sq_of_two_le {k : ℕ} (hk : 2 ≤ k) : σH2Sq k = 1 / (1 + tH2 k ^ 4) := by
  simp [show ¬k < 2 by omega]

theorem σH2Sq_pos (k : ℕ) : 0 < σH2Sq k := by
  by_cases hk : k < 2
  · simp [hk]
  · rw [σH2Sq_of_two_le (by omega)]; positivity

theorem σH2Sq_antitone : Antitone σH2Sq := by
  intro j k hjk
  rcases lt_or_ge j 2 with hj | hj2
  · rcases lt_or_ge k 2 with hk | hk2
    · simp [hj, hk]
    · simp only [σH2Sq_apply, hj, ↓reduceIte, show ¬k < 2 by omega]
      exact div_le_one_of_le₀ (by linarith [pow_nonneg (by positivity : 0 ≤ tH2 k ^ 4) 1])
        (by positivity)
  · have hk2 : 2 ≤ k := hj2.trans hjk
    rw [σH2Sq_of_two_le hj2, σH2Sq_of_two_le hk2]
    have htj : 0 ≤ tH2 j := by linarith [three_mul_pi_div_two_lt_tH2 hj2, Real.pi_pos]
    have ht_le : tH2 j ≤ tH2 k := tH2_strictMonoOn.monotoneOn (by simp [hj2]) (by simp [hk2]) hjk
    gcongr

theorem σH2Sq_strictAntiOn : StrictAntiOn σH2Sq (Set.Ici 1) := by
  intro j hj k hk hjk
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hj) with rfl | hj1
  · have hk2 : 2 ≤ k := hjk
    rw [σH2Sq_one, σH2Sq_of_two_le hk2]
    have ht : 0 < tH2 k := by linarith [three_mul_pi_div_two_lt_tH2 hk2, Real.pi_pos]
    exact (div_lt_one (by positivity)).mpr (by linarith [pow_pos ht 4])
  · have hj2 : 2 ≤ j := hj1
    have hk2 : 2 ≤ k := hj2.trans hjk.le
    rw [σH2Sq_of_two_le hj2, σH2Sq_of_two_le hk2]
    have htj : 0 < tH2 j := by linarith [three_mul_pi_div_two_lt_tH2 hj2, Real.pi_pos]
    have ht_lt : tH2 j < tH2 k := tH2_strictMonoOn (by simp [hj2]) (by simp [hk2]) hjk
    have hp : tH2 j ^ 4 < tH2 k ^ 4 := pow_lt_pow_left₀ ht_lt htj.le (by norm_num)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The `k`-th `H²(0, 1)` basis function lifted to `L₂((0, 1), dx)`. -/
noncomputable def etaH2Lp (k : ℕ) : Lp ℝ 2 unitIntervalMeasure :=
  continuousToL2 (continuous_etaH2 k)

theorem etaH2Lp_coeFn (k : ℕ) : (etaH2Lp k : ℝ → ℝ) =ᵐ[unitIntervalMeasure] etaH2 k :=
  continuousToL2_coeFn (continuous_etaH2 k)

/-- First derivative of `etaH2 k` lifted to `L₂((0, 1), dx)`. -/
noncomputable def etaH2D1Lp (k : ℕ) : Lp ℝ 2 unitIntervalMeasure :=
  continuousToL2 (continuous_etaH2D1 k)

theorem etaH2D1Lp_coeFn (k : ℕ) : (etaH2D1Lp k : ℝ → ℝ) =ᵐ[unitIntervalMeasure] etaH2D1 k :=
  continuousToL2_coeFn (continuous_etaH2D1 k)

/-- Second derivative of `etaH2 k` lifted to `L₂((0, 1), dx)`. -/
noncomputable def etaH2D2Lp (k : ℕ) : Lp ℝ 2 unitIntervalMeasure :=
  continuousToL2 (continuous_etaH2D2 k)

theorem etaH2D2Lp_coeFn (k : ℕ) : (etaH2D2Lp k : ℝ → ℝ) =ᵐ[unitIntervalMeasure] etaH2D2 k :=
  continuousToL2_coeFn (continuous_etaH2D2 k)

/-- The `k`-th `H²(0, 1)` basis function lifted to `SobolevH2Unit`. -/
noncomputable def etaH2Sobolev (k : ℕ) : SobolevH2Unit :=
  sobolevH2OfC2 (continuous_etaH2 k) (continuous_etaH2D1 k) (continuous_etaH2D2 k)
    (hasDerivAt_etaH2 k) (hasDerivAt_etaH2D1 k)

theorem sobolevH2ToL2_etaH2Sobolev (k : ℕ) : sobolevH2ToL2 (etaH2Sobolev k) = etaH2Lp k :=
  lp_L2_eq_of_ae_eq
    ((sobolevH2ToL2_ofC2_ae (continuous_etaH2 k) (continuous_etaH2D1 k) (continuous_etaH2D2 k)
      (hasDerivAt_etaH2 k) (hasDerivAt_etaH2D1 k)).trans (etaH2Lp_coeFn k).symm)

theorem sobolevH2Deriv2L2_etaH2Sobolev (k : ℕ) :
    sobolevH2Deriv2L2 (etaH2Sobolev k) = etaH2D2Lp k :=
  lp_L2_eq_of_ae_eq
    ((sobolevH2Deriv2L2_ofC2_ae (continuous_etaH2 k) (continuous_etaH2D1 k) (continuous_etaH2D2 k)
      (hasDerivAt_etaH2 k) (hasDerivAt_etaH2D1 k)).trans (etaH2D2Lp_coeFn k).symm)

theorem orthonormal_etaH2Lp : Orthonormal ℝ etaH2Lp := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [l2_inner_eq_intervalIntegral,
    intervalIntegral_mul_congr_unit01 (etaH2Lp_coeFn k) (etaH2Lp_coeFn l), etaH2_orthonormal_L2]

/-- Each `etaH2Sobolev k` is an eigenfunction of `W = Id* ∘ Id : H²(0, 1) → H²(0, 1)` with
eigenvalue `σH2Sq k`. -/
theorem sobolevH2GramOp_etaH2Sobolev (k : ℕ) :
    sobolevH2GramOp (etaH2Sobolev k) = σH2Sq k • etaH2Sobolev k := by
  apply ext_inner_right ℝ
  intro v
  rw [sobolevH2GramOp_inner, inner_smul_left, sobolevH2Unit_inner_eq,
    sobolevH2ToL2_etaH2Sobolev, sobolevH2Deriv2L2_etaH2Sobolev]
  change _ = σH2Sq k * (⟪_, _⟫_ℝ + ⟪_, _⟫_ℝ)
  by_cases hk : k < 2
  · have hd2_0 : etaH2D2 k = fun _ ↦ 0 := funext fun x ↦ by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have hd1 : etaH2D1 0 x = 0 :=
          (hasDerivAt_etaH2 0 x).unique (by
            simpa [show etaH2 0 = fun _ ↦ 1 from funext etaH2_zero] using hasDerivAt_const x 1)
        have hd1_fun : etaH2D1 0 = fun _ ↦ 0 := funext fun y ↦
          (hasDerivAt_etaH2 0 y).unique (by
            simpa [show etaH2 0 = fun _ ↦ 1 from funext etaH2_zero] using hasDerivAt_const y 1)
        exact (hasDerivAt_etaH2D1 0 x).unique (by simpa [hd1_fun] using hasDerivAt_const x 0)
      · have hd1_fun : etaH2D1 1 = fun _ ↦ 2 * Real.sqrt 3 := funext fun y ↦
          (hasDerivAt_etaH2 1 y).unique (by
            have h := ((hasDerivAt_id y).const_mul (2 * Real.sqrt 3)).sub_const (Real.sqrt 3)
            simpa [show etaH2 1 = fun z ↦ 2 * Real.sqrt 3 * z - Real.sqrt 3 from
              funext etaH2_one] using h)
        exact (hasDerivAt_etaH2D1 1 x).unique
          (by simpa [hd1_fun] using hasDerivAt_const x (2 * Real.sqrt 3))
    have h0 : etaH2D2Lp k = 0 := lp_L2_eq_of_ae_eq
      ((etaH2D2Lp_coeFn k).trans (Filter.EventuallyEq.of_eq hd2_0) |>.trans
        (Lp.coeFn_zero ℝ 2 unitIntervalMeasure).symm)
    simp [σH2Sq_apply, hk, h0]
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt hk
    obtain ⟨φ, φ', _, hφ'_cont, hφ_deriv, hφ'_ac, hφ'_ae_deriv, hφ_ae, _, _, _⟩ :=
      sobolevH2_exists_c1_representative v
    have h_l2_eq : ⟪etaH2Lp k, sobolevH2ToL2 v⟫_ℝ = ∫ x in (0 : ℝ)..1, etaH2 k x * φ x := by
      rw [l2_inner_eq_intervalIntegral,
        intervalIntegral_mul_congr_unit01 (etaH2Lp_coeFn k) hφ_ae]
    have h_d2_eq : ⟪etaH2D2Lp k, sobolevH2Deriv2L2 v⟫_ℝ =
        ∫ x in (0 : ℝ)..1, etaH2D2 k x * (sobolevH2Deriv2L2 v : ℝ → ℝ) x := by
      rw [l2_inner_eq_intervalIntegral,
        intervalIntegral_mul_congr_unit01 (etaH2D2Lp_coeFn k) Filter.EventuallyEq.rfl]
    have hd2_ac : AbsolutelyContinuousOnInterval (etaH2D2 k) 0 1 := by
      have hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩
          (etaH2D2 k) (etaH2D3 k) 1 :=
        TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
          ((continuous_etaH2D2 k).locallyIntegrable.locallyIntegrableOn _)
          ((continuous_etaH2D3 k).locallyIntegrable.locallyIntegrableOn _)
          fun x _ ↦ by simpa using (hasDerivAt_etaH2D2 k x).hasFDerivAt.hasLineDerivAt 1
      exact hw.absolutelyContinuousOnInterval
        (((continuous_etaH2D3 k).intervalIntegrable 0 1).1.mono_set Set.Ioo_subset_Ioc_self)
        (continuous_etaH2D2 k).continuousOn Filter.EventuallyEq.rfl zero_le_one
    have hibp1 := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hd2_ac hφ'_ac (Filter.Eventually.of_forall fun x _ ↦ hasDerivAt_etaH2D2 k x) hφ'_ae_deriv
    have hd4_ii : IntervalIntegrable (etaH2D4 k) volume 0 1 := by
      rw [show etaH2D4 k = fun x ↦ tH2 k ^ 4 * etaH2 k x from funext (etaH2D4_apply k)]
      exact ((continuous_etaH2 k).const_mul (tH2 k ^ 4)).intervalIntegrable 0 1
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hasDerivAt_etaH2D3 k x) (fun x _ ↦ hφ_deriv x) hd4_ii
      (hφ'_cont.intervalIntegrable 0 1)
    simp only [etaH2D2_one_eq_zero, etaH2D2_zero_eq_zero, etaH2D3_one_eq_zero,
      etaH2D3_zero_eq_zero, zero_mul, sub_zero, zero_sub] at hibp1 hibp2
    have h4 : (∫ x in (0 : ℝ)..1, etaH2D4 k x * φ x) =
        tH2 k ^ 4 * ∫ x in (0 : ℝ)..1, etaH2 k x * φ x := by
      simp_rw [etaH2D4_apply, mul_assoc, intervalIntegral.integral_const_mul]
    have hd2_mul :
        (∫ x in (0 : ℝ)..1, etaH2D2 k x * (sobolevH2Deriv2L2 v : ℝ → ℝ) x) =
          tH2 k ^ 4 * ∫ x in (0 : ℝ)..1, etaH2 k x * φ x := by linarith
    rw [h_l2_eq, h_d2_eq, hd2_mul, σH2Sq_of_two_le hk2]
    have hpos : 1 + tH2 k ^ 4 ≠ 0 := by positivity
    field_simp [hpos]

/-- Complete eigenpair classification for `W = Id* ∘ Id : H²(0, 1) → H²(0, 1)`:
a non-zero `u ∈ H²(0, 1)` satisfies `sobolevH2GramOp u = μ • u` if and only if either
`μ = 1` and `u ∈ span {etaH2Sobolev 0, etaH2Sobolev 1}`, or `μ = σH2Sq k` and `u` is a
non-zero scalar multiple of `etaH2Sobolev k` for some `k ≥ 2`. -/
theorem sobolevH2GramOp_eigenpair_iff {u : SobolevH2Unit} (hu : u ≠ 0) (μ : ℝ) :
    sobolevH2GramOp u = μ • u ↔
      (μ = 1 ∧ ∃ c₀ c₁ : ℝ, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
        u = c₀ • etaH2Sobolev 0 + c₁ • etaH2Sobolev 1) ∨
      (∃ k : ℕ, 2 ≤ k ∧ μ = σH2Sq k ∧ ∃ c : ℝ, c ≠ 0 ∧ u = c • etaH2Sobolev k) := by
  constructor
  · intro heig
    have hμ_pos : 0 < μ := by
      have h1 : ‖sobolevH2ToL2 u‖ ^ 2 = μ * ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← sobolevH2GramOp_inner, heig,
          inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
      have h2 : 0 < ‖sobolevH2ToL2 u‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr fun hz ↦ hu (sobolevH2ToL2_injective
          (hz.trans sobolevH2ToL2.map_zero.symm)))
      have h3 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
      nlinarith
    rcases lt_trichotomy μ 1 with hμ_lt | rfl | hμ_gt
    · obtain ⟨η₀, η₁, η₂, η₃, hη₀c, hη₁c, hη₂c, hη₃c, hη₀d, hη₁d, hη₂d, hη₃d,
        h20, h21, h30, h31, hη₀ae⟩ := duBoisReymond_eigenpair_regularity hμ_pos.ne' heig
      let α : ℝ := (1 - μ) / μ
      have hα_pos : 0 < α := div_pos (by linarith) hμ_pos
      let t : ℝ := α ^ (1 / 4 : ℝ)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hα_pos _
      have ht4 : t ^ 4 = α := by
        dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]; norm_num
      let A : ℝ := η₀ 0
      let B : ℝ := η₁ 0
      let v : ℝ → ℝ := fun x ↦ (A / 2) * (Real.cosh (t * x) + Real.cos (t * x)) +
        (B / (2 * t)) * (Real.sinh (t * x) + Real.sin (t * x))
      let v1 : ℝ → ℝ := fun x ↦ (A / 2) * t * (Real.sinh (t * x) - Real.sin (t * x)) +
        (B / 2) * (Real.cosh (t * x) + Real.cos (t * x))
      let v2 : ℝ → ℝ := fun x ↦ (A / 2) * t ^ 2 * (Real.cosh (t * x) - Real.cos (t * x)) +
        (B / 2) * t * (Real.sinh (t * x) - Real.sin (t * x))
      let v3 : ℝ → ℝ := fun x ↦ (A / 2) * t ^ 3 * (Real.sinh (t * x) + Real.sin (t * x)) +
        (B / 2) * t ^ 2 * (Real.cosh (t * x) - Real.cos (t * x))
      have hv_d : ∀ x : ℝ, HasDerivAt v (v1 x) x := fun x ↦ by
        convert hasDerivAt_hypTrig4 t (A / 2) (B / (2 * t)) (A / 2) (B / (2 * t)) x using 1
        · funext y; dsimp only [v]; ring
        · dsimp only [v1]; field_simp [ht_pos.ne']; ring
      have hv1_d : ∀ x : ℝ, HasDerivAt v1 (v2 x) x := fun x ↦ by
        convert hasDerivAt_hypTrig4 t (B / 2) (A / 2 * t) (B / 2) (-A / 2 * t) x using 1
        · funext y; dsimp only [v1]; ring
        · dsimp only [v2]; ring
      have hv2_d : ∀ x : ℝ, HasDerivAt v2 (v3 x) x := fun x ↦ by
        convert hasDerivAt_hypTrig4 t (A / 2 * t ^ 2) (B / 2 * t) (-A / 2 * t ^ 2)
          (-B / 2 * t) x using 1
        · funext y; dsimp only [v2]; ring
        · dsimp only [v3]; ring
      have hv3_d : ∀ x : ℝ, HasDerivAt v3 (α * v x) x := fun x ↦ by
        convert hasDerivAt_hypTrig4 t (B / 2 * t ^ 2) (A / 2 * t ^ 3) (-B / 2 * t ^ 2)
          (A / 2 * t ^ 3) x using 1
        · funext y; dsimp only [v3]; ring
        · rw [← ht4]; dsimp only [v]; field_simp [ht_pos.ne']; ring
      have hode := ode4_uniqueness (α := α) (hη₀c.continuousOn.sub (by fun_prop))
        (hη₁c.continuousOn.sub (by fun_prop)) (hη₂c.continuousOn.sub (by fun_prop))
        (hη₃c.continuousOn.sub (by fun_prop))
        (fun x _ ↦ ((hη₀d x).sub (hv_d x)).hasDerivWithinAt)
        (fun x _ ↦ ((hη₁d x).sub (hv1_d x)).hasDerivWithinAt)
        (fun x _ ↦ ((hη₂d x).sub (hv2_d x)).hasDerivWithinAt)
        (fun x hx ↦ by
          have h := (hη₃d x hx).sub (hv3_d x).hasDerivWithinAt
          convert h using 1; simp [α, mul_sub])
        (by simp only [Pi.sub_apply, v, mul_zero, Real.cosh_zero, Real.cos_zero,
          Real.sinh_zero, Real.sin_zero]; dsimp only [A]; ring)
        (by simp only [Pi.sub_apply, v1, mul_zero, Real.sinh_zero, Real.sin_zero,
          Real.cosh_zero, Real.cos_zero]; dsimp only [B]; ring)
        (by simp [v2, h20]) (by simp [v3, h30])
      have hv2_1 : v2 1 = 0 := by
        have h := (hode 1 ⟨zero_le_one, le_rfl⟩).2.2.1
        change η₂ 1 - v2 1 = 0 at h
        linarith [h21]
      have hv3_1 : v3 1 = 0 := by
        have h := (hode 1 ⟨zero_le_one, le_rfl⟩).2.2.2
        change η₃ 1 - v3 1 = 0 at h
        linarith [h31]
      have e1 : A * (Real.cosh t - Real.cos t) + (B / t) * (Real.sinh t - Real.sin t) = 0 := by
        have h : (t ^ 2 / 2) * (A * (Real.cosh t - Real.cos t) +
            (B / t) * (Real.sinh t - Real.sin t)) = 0 := by
          have := hv2_1; simp only [v2, mul_one] at this
          field_simp [ht_pos.ne']; linarith
        exact (mul_eq_zero.mp h).resolve_left (by positivity)
      have e2 : A * (Real.sinh t + Real.sin t) + (B / t) * (Real.cosh t - Real.cos t) = 0 := by
        have h : (t ^ 3 / 2) * (A * (Real.sinh t + Real.sin t) +
            (B / t) * (Real.cosh t - Real.cos t)) = 0 := by
          have := hv3_1; simp only [v3, mul_one] at this
          field_simp [ht_pos.ne']; linarith
        exact (mul_eq_zero.mp h).resolve_left (by positivity)
      have hroot : Real.cosh t * Real.cos t = 1 := by
        by_contra hne
        have hdet : 2 * (1 - Real.cosh t * Real.cos t) ≠ 0 := fun hz ↦ hne (by linarith)
        have hA0 : A = 0 := by
          have h : A * (2 * (1 - Real.cosh t * Real.cos t)) = 0 := by
            linear_combination (Real.cosh t - Real.cos t) * e1 - (Real.sinh t - Real.sin t) * e2 -
              A * Real.cosh_sq_sub_sinh_sq t - A * Real.sin_sq_add_cos_sq t
          exact (mul_eq_zero.mp h).resolve_right hdet
        have hB0 : B = 0 := by
          have h : (B / t) * (2 * (1 - Real.cosh t * Real.cos t)) = 0 := by
            linear_combination (Real.cosh t - Real.cos t) * e2 - (Real.sinh t + Real.sin t) * e1 -
              (B / t) * Real.cosh_sq_sub_sinh_sq t - (B / t) * Real.sin_sq_add_cos_sq t
          have hBt : B / t = 0 := (mul_eq_zero.mp h).resolve_right hdet
          exact (div_eq_zero_iff.mp hBt).resolve_right ht_pos.ne'
        have hu0 : sobolevH2ToL2 u = 0 := lp_L2_eq_of_ae_eq (by
          filter_upwards [hη₀ae, Lp.coeFn_zero ℝ 2 unitIntervalMeasure, ae_mem_Ioo_unit]
            with x hx hz hx01
          have hsub := (hode x (Set.Ioo_subset_Icc_self hx01)).1
          have hvx : v x = 0 := by simp [v, hA0, hB0]
          rw [hx, sub_eq_zero.mp hsub, hvx, hz]; rfl)
        exact hu (sobolevH2ToL2_injective (hu0.trans sobolevH2ToL2.map_zero.symm))
      obtain ⟨k, hk2, ht_eq⟩ := (tH2_pos_root_iff ht_pos).mp hroot
      have hμ_eq : μ = σH2Sq k := by
        rw [σH2Sq_of_two_le hk2]
        have h1 : (1 - μ) / μ = tH2 k ^ 4 := by rw [← ht_eq, ht4]
        field_simp [hμ_pos.ne'] at h1 ⊢; linarith
      have hsh_pos : 0 < Real.sinh (tH2 k) - Real.sin (tH2 k) := by
        have hsin_le : Real.sin (tH2 k) ≤ tH2 k := by
          have hftc : Real.sin (tH2 k) = ∫ x in (0 : ℝ)..(tH2 k), Real.cos x := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
              (Real.continuous_cos.intervalIntegrable 0 (tH2 k)), Real.sin_zero, sub_zero]
          rw [hftc]
          refine (intervalIntegral.abs_integral_le_integral_abs (ht_eq ▸ ht_pos.le)).trans'
            (le_abs_self _) |>.trans ?_
          calc (∫ x in (0 : ℝ)..(tH2 k), |Real.cos x|)
              ≤ ∫ _ in (0 : ℝ)..(tH2 k), (1 : ℝ) :=
                intervalIntegral.integral_mono_on (ht_eq ▸ ht_pos.le)
                  (Real.continuous_cos.abs.intervalIntegrable 0 (tH2 k)) intervalIntegrable_const
                  fun x _ ↦ Real.abs_cos_le_one x
            _ = tH2 k := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
        linarith [hsin_le, Real.self_lt_sinh_iff.mpr (ht_eq ▸ ht_pos)]
      have hB_rel : B / (2 * tH2 k) = -(A / 2) * etaH2CoeffB (tH2 k) := by
        rw [etaH2CoeffB_apply]
        have e1' : A * (Real.cosh (tH2 k) - Real.cos (tH2 k)) +
            (B / tH2 k) * (Real.sinh (tH2 k) - Real.sin (tH2 k)) = 0 := by rwa [← ht_eq]
        field_simp [(ht_eq ▸ ht_pos).ne', hsh_pos.ne'] at e1' ⊢; linarith
      have hv_eq : ∀ x, v x = (A / 2) * etaH2 k x := fun x ↦ by
        rw [etaH2_of_two_le hk2, etaH2I_apply, etaH2II_apply]
        dsimp only [v]; rw [ht_eq, hB_rel]; ring
      have hA_ne : A / 2 ≠ 0 := by
        intro hA0
        have hu0 : sobolevH2ToL2 u = 0 := lp_L2_eq_of_ae_eq (by
          filter_upwards [hη₀ae, Lp.coeFn_zero ℝ 2 unitIntervalMeasure, ae_mem_Ioo_unit]
            with x hx hz hx01
          have hsub := (hode x (Set.Ioo_subset_Icc_self hx01)).1
          rw [hx, sub_eq_zero.mp hsub, hv_eq x, hA0, zero_mul, hz]; rfl)
        exact hu (sobolevH2ToL2_injective (hu0.trans sobolevH2ToL2.map_zero.symm))
      right
      refine ⟨k, hk2, hμ_eq, A / 2, hA_ne, sobolevH2ToL2_injective ?_⟩
      apply lp_L2_eq_of_ae_eq
      filter_upwards [hη₀ae, Lp.coeFn_smul (A / 2) (etaH2Lp k), etaH2Lp_coeFn k, ae_mem_Ioo_unit]
        with x hx hsm hη hx01
      have hsub := (hode x (Set.Ioo_subset_Icc_self hx01)).1
      change (sobolevH2ToL2 u : ℝ → ℝ) x = (sobolevH2ToL2 ((A / 2) • etaH2Sobolev k) : ℝ → ℝ) x
      rw [map_smul, sobolevH2ToL2_etaH2Sobolev, hsm, Pi.smul_apply, smul_eq_mul, hη, hx,
        sub_eq_zero.mp hsub, hv_eq x]
    · obtain ⟨η₀, η₁, η₂, η₃, hη₀c, hη₁c, hη₂c, hη₃c, hη₀d, hη₁d, hη₂d, hη₃d,
        h20, _, h30, _, hη₀ae⟩ := duBoisReymond_eigenpair_regularity one_ne_zero heig
      let A : ℝ := η₀ 0
      let B : ℝ := η₁ 0
      let v : ℝ → ℝ := fun x ↦ A + B * x
      have hv_d : ∀ x : ℝ, HasDerivAt v B x := fun x ↦ by
        simpa [v] using ((hasDerivAt_id x).const_mul B).const_add A
      have hode := ode4_uniqueness (α := 0) (hη₀c.continuousOn.sub (by fun_prop))
        (hη₁c.continuousOn.sub continuousOn_const) hη₂c.continuousOn hη₃c.continuousOn
        (fun x _ ↦ ((hη₀d x).sub (hv_d x)).hasDerivWithinAt)
        (fun x _ ↦ by
          have hd := (hη₁d x).sub (hasDerivAt_const x B)
          exact hd.hasDerivWithinAt.congr_deriv (sub_zero _))
        (fun x _ ↦ (hη₂d x).hasDerivWithinAt)
        (fun x hx ↦ by
          have h := hη₃d x hx
          simp only [sub_self, zero_div, zero_mul] at h ⊢
          exact h)
        (by simp [v, A]) (by simp) h20 h30
      let c₀ : ℝ := A + B / 2
      let c₁ : ℝ := B / (2 * Real.sqrt 3)
      have hv_eq : ∀ x, v x = c₀ * etaH2 0 x + c₁ * etaH2 1 x := fun x ↦ by
        rw [etaH2_zero, etaH2_one]; dsimp only [v, c₀, c₁]
        have hsq : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
        field_simp [hsq]; ring
      have hu_eq : u = c₀ • etaH2Sobolev 0 + c₁ • etaH2Sobolev 1 := by
        apply sobolevH2ToL2_injective
        apply lp_L2_eq_of_ae_eq
        filter_upwards [hη₀ae, Lp.coeFn_add (c₀ • etaH2Lp 0) (c₁ • etaH2Lp 1),
          Lp.coeFn_smul c₀ (etaH2Lp 0), Lp.coeFn_smul c₁ (etaH2Lp 1),
          etaH2Lp_coeFn 0, etaH2Lp_coeFn 1, ae_mem_Ioo_unit]
          with x hx hadd hsm0 hsm1 hη0 hη1 hx01
        have hsub := (hode x (Set.Ioo_subset_Icc_self hx01)).1
        rw [map_add, map_smul, map_smul, sobolevH2ToL2_etaH2Sobolev, sobolevH2ToL2_etaH2Sobolev,
          hadd, Pi.add_apply, hsm0, hsm1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          hη0, hη1, hx, sub_eq_zero.mp hsub, hv_eq x]
      have hne : c₀ ≠ 0 ∨ c₁ ≠ 0 := by
        by_contra hboth; rw [not_or, not_ne_iff, not_ne_iff] at hboth
        exact hu (by rw [hu_eq, hboth.1, hboth.2, zero_smul, zero_smul, add_zero])
      exact Or.inl ⟨rfl, c₀, c₁, hne, hu_eq⟩
    · exact False.elim (no_eigenvalue_gt_one_case3 hu hμ_gt heig)
  · rintro (⟨rfl, c₀, c₁, _, rfl⟩ | ⟨k, _, rfl, c, _, rfl⟩)
    · rw [map_add, map_smul, map_smul, sobolevH2GramOp_etaH2Sobolev,
        sobolevH2GramOp_etaH2Sobolev, σH2Sq_zero, σH2Sq_one, one_smul, one_smul, one_smul]
    · rw [map_smul, sobolevH2GramOp_etaH2Sobolev, smul_comm]

private lemma etaH2HilbertBasisSobolev_aux :
    ∃ b : HilbertBasis ℕ ℝ SobolevH2Unit,
      ∀ k : ℕ, b k = Real.sqrt (σH2Sq k) • etaH2Sobolev k := by
  let b : HilbertBasis ℕ ℝ SobolevH2Unit :=
    HilbertBasis.mkOfOrthogonalEqBot (v := fun k ↦ Real.sqrt (σH2Sq k) • etaH2Sobolev k)
      (by
        rw [orthonormal_iff_ite]; intro k l
        rw [inner_smul_left, inner_smul_right]
        have h1 := congrArg (⟪·, etaH2Sobolev l⟫_ℝ) (sobolevH2GramOp_etaH2Sobolev k)
        rw [sobolevH2GramOp_inner, inner_smul_left, sobolevH2ToL2_etaH2Sobolev,
          sobolevH2ToL2_etaH2Sobolev, orthonormal_iff_ite.mp orthonormal_etaH2Lp k l] at h1
        have hk_pos : σH2Sq k ≠ 0 := (σH2Sq_pos k).ne'
        have h1' : (if k = l then (1 : ℝ) else 0) =
            σH2Sq k * ⟪etaH2Sobolev k, etaH2Sobolev l⟫_ℝ := h1
        have h_inner : ⟪etaH2Sobolev k, etaH2Sobolev l⟫_ℝ = if k = l then (σH2Sq k)⁻¹ else 0 := by
          by_cases hkl : k = l
          · subst hkl; simp only [↓reduceIte] at h1' ⊢; exact eq_inv_of_mul_eq_one_right h1'.symm
          · simp only [hkl, ↓reduceIte] at h1' ⊢
            exact (mul_eq_zero.mp h1'.symm).resolve_left hk_pos
        change Real.sqrt (σH2Sq k) * (Real.sqrt (σH2Sq l) *
          ⟪etaH2Sobolev k, etaH2Sobolev l⟫_ℝ) = _
        rw [h_inner]
        by_cases hkl : k = l
        · subst hkl; simp only [↓reduceIte]
          have hsq : Real.sqrt (σH2Sq k) * Real.sqrt (σH2Sq k) = σH2Sq k :=
            Real.mul_self_sqrt (σH2Sq_pos k).le
          calc Real.sqrt (σH2Sq k) * (Real.sqrt (σH2Sq k) * (σH2Sq k)⁻¹)
              = (Real.sqrt (σH2Sq k) * Real.sqrt (σH2Sq k)) * (σH2Sq k)⁻¹ := by ring
            _ = σH2Sq k * (σH2Sq k)⁻¹ := by rw [hsq]
            _ = 1 := mul_inv_cancel₀ hk_pos
        · simp [hkl])
      (by
        let S := Submodule.span ℝ (Set.range fun k : ℕ ↦ Real.sqrt (σH2Sq k) • etaH2Sobolev k)
        have heig_le : (⨆ μ : ℝ, Module.End.eigenspace
            (sobolevH2GramOp : Module.End ℝ SobolevH2Unit) μ) ≤ S := by
          refine iSup_le fun μ u hu ↦ ?_
          by_cases hu0 : u = 0
          · subst hu0; exact S.zero_mem
          · have heig : sobolevH2GramOp u = μ • u := Module.End.mem_eigenspace_iff.mp hu
            have hmem : ∀ k : ℕ, etaH2Sobolev k ∈ S := fun k ↦ by
              have hne : Real.sqrt (σH2Sq k) ≠ 0 := Real.sqrt_ne_zero'.mpr (σH2Sq_pos k)
              have h := S.smul_mem (Real.sqrt (σH2Sq k))⁻¹ (Submodule.subset_span ⟨k, rfl⟩)
              rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
            rcases (sobolevH2GramOp_eigenpair_iff hu0 μ).mp heig with
              ⟨_, c₀, c₁, _, rfl⟩ | ⟨k, _, _, c, _, rfl⟩
            · exact S.add_mem (S.smul_mem c₀ (hmem 0)) (S.smul_mem c₁ (hmem 1))
            · exact S.smul_mem c (hmem k)
        have hspec := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
          isCompactOperator_sobolevH2GramOp sobolevH2GramOp_isSymmetric
        exact eq_bot_iff.mpr (hspec ▸ Submodule.orthogonal_le heig_le))
  exact ⟨b, congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (v := fun k ↦
    Real.sqrt (σH2Sq k) • etaH2Sobolev k) _ _)⟩

/-- Complete orthonormal eigenbasis `{√(σ_k²) η_k}_{k ∈ ℕ}` of `H²(0, 1)`. -/
noncomputable def etaH2HilbertBasisSobolev : HilbertBasis ℕ ℝ SobolevH2Unit :=
  Classical.choose etaH2HilbertBasisSobolev_aux

@[simp]
theorem etaH2HilbertBasisSobolev_apply (k : ℕ) :
    etaH2HilbertBasisSobolev k = Real.sqrt (σH2Sq k) • etaH2Sobolev k :=
  Classical.choose_spec etaH2HilbertBasisSobolev_aux k

private lemma monomialInH2_0_deriv1 (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 0) 0 x := by
  simpa only [pow_zero] using hasDerivAt_const x (1 : ℝ)

private lemma monomialInH2_1_deriv1 (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 1) 1 x := by
  convert hasDerivAt_pow 1 x using 1
  simp

private lemma monomialInH2_succ2_deriv2 (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ((n + 2 : ℕ) : ℝ) * y ^ (n + 1))
      (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * x ^ n) x := by
  convert (hasDerivAt_pow (n + 1) x).const_mul ((n + 2 : ℕ) : ℝ) using 1
  simp [mul_assoc]

private noncomputable def monomialInH2 : ℕ → SobolevH2Unit
  | 0 => sobolevH2OfC2 (f := fun x : ℝ ↦ x ^ 0) (f' := fun _ ↦ 0) (f'' := fun _ ↦ 0)
      (by fun_prop) continuous_const continuous_const
      monomialInH2_0_deriv1 (fun x ↦ hasDerivAt_const x 0)
  | 1 => sobolevH2OfC2 (f := fun x : ℝ ↦ x ^ 1) (f' := fun _ ↦ (1 : ℝ)) (f'' := fun _ ↦ 0)
      (by fun_prop) continuous_const continuous_const
      monomialInH2_1_deriv1 (fun x ↦ hasDerivAt_const x 1)
  | n + 2 => sobolevH2OfC2
      (f := fun x : ℝ ↦ x ^ (n + 2))
      (f' := fun x : ℝ ↦ ((n + 2 : ℕ) : ℝ) * x ^ (n + 1))
      (f'' := fun x : ℝ ↦ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * x ^ n)
      (by fun_prop) (by fun_prop) (by fun_prop)
      (fun x ↦ hasDerivAt_pow (n + 2) x)
      (monomialInH2_succ2_deriv2 n)

private lemma monomialInH2_coeFn (n : ℕ) :
    (sobolevH2ToL2 (monomialInH2 n) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun x : ℝ ↦ x ^ n := by
  rcases n with _ | _ | n
  · exact sobolevH2ToL2_ofC2_ae (by fun_prop) continuous_const continuous_const
      monomialInH2_0_deriv1 (fun x ↦ hasDerivAt_const x 0)
  · exact sobolevH2ToL2_ofC2_ae (by fun_prop) continuous_const continuous_const
      monomialInH2_1_deriv1 (fun x ↦ hasDerivAt_const x 1)
  · exact sobolevH2ToL2_ofC2_ae (by fun_prop) (by fun_prop) (by fun_prop)
      (fun x ↦ hasDerivAt_pow (n + 2) x) (monomialInH2_succ2_deriv2 n)

private lemma etaH2HilbertBasisL2_aux :
    ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIntervalMeasure), ∀ k : ℕ, b k = etaH2Lp k := by
  let b : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIntervalMeasure) :=
    HilbertBasis.mkOfOrthogonalEqBot orthonormal_etaH2Lp <| by
      rw [Submodule.eq_bot_iff]; intro g hg
      have hadj_zero : sobolevH2ToL2.adjoint g = 0 := by
        apply etaH2HilbertBasisSobolev.repr.injective; ext k
        simp only [etaH2HilbertBasisSobolev.repr_apply_apply, map_zero, lp.coeFn_zero,
          Pi.zero_apply, etaH2HilbertBasisSobolev_apply, ContinuousLinearMap.adjoint_inner_right,
          map_smul, sobolevH2ToL2_etaH2Sobolev, real_inner_smul_left]
        have h0 : ⟪etaH2Lp k, g⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨k, rfl⟩)
        rw [h0, mul_zero]
      let extBCF : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] BoundedContinuousFunction ℝ ℝ :=
        LinearMap.mkContinuous
          { toFun := fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroup
              (⇑f ∘ Set.projIcc 0 1 zero_le_one) (f.continuous.comp continuous_projIcc) ‖f‖
              (fun _ ↦ f.norm_coe_le_norm _)
            map_add' := fun _ _ ↦ by apply BoundedContinuousFunction.ext; intro _; rfl
            map_smul' := fun _ _ ↦ by apply BoundedContinuousFunction.ext; intro _; rfl }
          1 (fun f ↦ by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            simpa only [one_mul] using BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
              (f.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
              (norm_nonneg f) (fun x ↦ f.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one x)))
      let toL2 : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] Lp ℝ 2 unitIntervalMeasure :=
        (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ).comp extBCF
      let xMap : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
      let kerSub : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
        LinearMap.ker ((innerSL ℝ g).toLinearMap.comp toL2.toLinearMap)
      have h_pow_orth : ∀ n : ℕ, xMap ^ n ∈ kerSub := fun n ↦ by
        simp only [kerSub, LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply]
        have heq : toL2 (xMap ^ n) = sobolevH2ToL2 (monomialInH2 n) := lp_L2_eq_of_ae_eq (by
          filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ
            (extBCF (xMap ^ n)), monomialInH2_coeFn n, ae_mem_Ioo_unit] with x hx1 hx2 hx01
          dsimp only [toL2]; rw [ContinuousLinearMap.comp_apply, hx1, hx2]
          change (xMap ^ n) (Set.projIcc 0 1 zero_le_one x) = x ^ n
          rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hx01)]
          simp [xMap])
        rw [heq, real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hadj_zero,
          inner_zero_right]
      let A : Subalgebra ℝ C(Set.Icc (0 : ℝ) 1, ℝ) := Algebra.adjoin ℝ {xMap}
      have hA_le : (A : Set C(Set.Icc (0 : ℝ) 1, ℝ)) ⊆ (kerSub : Set _) := by
        intro f hf
        have hf' : f ∈ (Algebra.adjoin ℝ {xMap} : Subalgebra ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) := hf
        clear hf
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hf'
        rcases hf' with ⟨P, rfl⟩
        induction P using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add]; exact kerSub.add_mem hp hq
        | monomial n a =>
            change Polynomial.aeval xMap (Polynomial.monomial n a) ∈ kerSub
            simpa only [Polynomial.aeval_monomial, Algebra.smul_def] using
              kerSub.smul_mem a (h_pow_orth n)
      have hA_top := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A
        fun x y hxy ↦ ⟨xMap, ⟨xMap, Algebra.subset_adjoin (Set.mem_singleton xMap), rfl⟩,
          fun h ↦ hxy (Subtype.ext h)⟩
      have h_orth_cont : ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ), ⟪toL2 f, g⟫_ℝ = 0 := fun f ↦ by
        have hker_closed : IsClosed (kerSub : Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
          isClosed_eq ((innerSL ℝ g).continuous.comp toL2.continuous) continuous_const
        have hcl : closure (A : Set C(Set.Icc (0 : ℝ) 1, ℝ)) ⊆ (kerSub : Set _) :=
          hker_closed.closure_subset_iff.mpr hA_le
        have hf_cl : f ∈ closure (A : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := by
          have : f ∈ (A.topologicalClosure : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := by
            rw [hA_top]; trivial
          exact this
        rw [real_inner_comm]; exact hcl hf_cl
      apply ext_inner_left ℝ; intro h; rw [inner_zero_right]
      have hdense := BoundedContinuousFunction.toLp_denseRange ℝ unitIntervalMeasure ℝ
        (by norm_num : (2 : ENNReal) ≠ ⊤)
      refine hdense.induction_on h (isClosed_eq (continuous_id.inner continuous_const)
        continuous_const) fun bf ↦ ?_
      let fb : C(Set.Icc (0 : ℝ) 1, ℝ) :=
        ⟨fun x ↦ bf x.1, bf.continuous.comp continuous_subtype_val⟩
      have hbf_eq : BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ bf = toL2 fb :=
        lp_L2_eq_of_ae_eq (by
          filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ bf,
            BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ (extBCF fb),
            ae_mem_Ioo_unit] with x hx1 hx2 hx01
          dsimp only [toL2]; rw [ContinuousLinearMap.comp_apply, hx1, hx2]
          change bf x = fb (Set.projIcc 0 1 zero_le_one x)
          rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hx01)]; rfl)
      rw [hbf_eq]; exact h_orth_cont fb
  exact ⟨b, congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _)⟩

/-- Complete `L₂((0, 1), dx)`-orthonormal `HilbertBasis` formed by `{etaH2Lp k}_{k ∈ ℕ}`. -/
noncomputable def etaH2HilbertBasisL2 : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIntervalMeasure) :=
  Classical.choose etaH2HilbertBasisL2_aux

@[simp]
theorem etaH2HilbertBasisL2_apply (k : ℕ) : etaH2HilbertBasisL2 k = etaH2Lp k :=
  Classical.choose_spec etaH2HilbertBasisL2_aux k

/-- Full Theorem 4.2: `L₂`-orthonormality, singular values and operator
eigenvalue identities, complete eigenpair classification across all three cases, and uniform
`L_∞` bounds (`1`, `√3`, `√6`) for `H²(0, 1)`. -/
theorem h2_embedding_singular_values_and_basis :
    (∀ k l : ℕ, (∫ x in (0 : ℝ)..1, etaH2 k x * etaH2 l x) = if k = l then 1 else 0) ∧
    (∀ k : ℕ, sobolevH2GramOp (etaH2Sobolev k) = σH2Sq k • etaH2Sobolev k) ∧
    (∀ {u : SobolevH2Unit}, u ≠ 0 → ∀ μ : ℝ,
      sobolevH2GramOp u = μ • u ↔
        (μ = 1 ∧ ∃ c₀ c₁ : ℝ, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
          u = c₀ • etaH2Sobolev 0 + c₁ • etaH2Sobolev 1) ∨
        (∃ k : ℕ, 2 ≤ k ∧ μ = σH2Sq k ∧ ∃ c : ℝ, c ≠ 0 ∧ u = c • etaH2Sobolev k)) ∧
    ((∀ x : ℝ, |etaH2 0 x| ≤ 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |etaH2 1 x| ≤ Real.sqrt 3) ∧
      (∀ k : ℕ, 2 ≤ k → ∀ x ∈ Set.Icc (0 : ℝ) 1, |etaH2 k x| ≤ Real.sqrt 6)) :=
  ⟨etaH2_orthonormal_L2, sobolevH2GramOp_etaH2Sobolev,
    fun hu μ ↦ sobolevH2GramOp_eigenpair_iff hu μ,
    ⟨abs_etaH2_zero_le, fun _ hx ↦ abs_etaH2_one_le hx,
      fun _ hk _ hx ↦ abs_etaH2_le_sqrt_six hk hx⟩⟩

/-- Spectral truncation error bound `\eqref{eq:R}` for the `H²(0, 1)` eigenbasis. -/
theorem h2_spectral_truncation_bound (f : SobolevH2Unit) (m : ℕ) :
    let Vm : Submodule ℝ (Lp ℝ 2 unitIntervalMeasure) :=
      Submodule.span ℝ (etaH2Lp '' (Finset.range m : Set ℕ))
    ‖sobolevH2ToL2 f - ∑ k ∈ Finset.range m, ⟪etaH2Lp k, sobolevH2ToL2 f⟫_ℝ • etaH2Lp k‖ ^ 2 =
        (∑' k : ℕ, (‖⟪etaH2HilbertBasisSobolev (k + m), f⟫_ℝ‖ *
          Real.sqrt (σH2Sq (k + m))) ^ 2) ∧
      ‖sobolevH2ToL2 f - ∑ k ∈ Finset.range m, ⟪etaH2Lp k, sobolevH2ToL2 f⟫_ℝ • etaH2Lp k‖ ^ 2 ≤
        ‖f‖ ^ 2 * σH2Sq m ∧
      (⨅ v : Vm, ‖sobolevH2ToL2 f - (v : Lp ℝ 2 unitIntervalMeasure)‖ ^ 2) ≤
        ‖f‖ ^ 2 * σH2Sq m := by
  let σ : ℕ → ℝ := fun k ↦ Real.sqrt (σH2Sq k)
  have hσ_pos : ∀ k, 0 < σ k := fun k ↦ Real.sqrt_pos.mpr (σH2Sq_pos k)
  have hσ_anti : Antitone σ := fun j k hjk ↦ Real.sqrt_le_sqrt (σH2Sq_antitone hjk)
  have h_η : ∀ k : ℕ,
      (σ k)⁻¹ • sobolevH2ToL2 (etaH2HilbertBasisSobolev k) = etaH2Lp k := by
    intro k
    rw [etaH2HilbertBasisSobolev_apply, map_smul, sobolevH2ToL2_etaH2Sobolev, smul_smul]
    change ((σ k)⁻¹ * σ k) • etaH2Lp k = etaH2Lp k
    rw [inv_mul_cancel₀ (hσ_pos k).ne', one_smul]
  have h_η_fun :
      (fun k : ℕ ↦ (σ k)⁻¹ • sobolevH2ToL2 (etaH2HilbertBasisSobolev k)) =
        etaH2Lp := funext h_η
  have h_orth : ∀ k l : ℕ,
      ⟪sobolevH2ToL2 (etaH2HilbertBasisSobolev k),
        sobolevH2ToL2 (etaH2HilbertBasisSobolev l)⟫_ℝ =
        if k = l then σ k ^ 2 else 0 := by
    intro k l
    rw [etaH2HilbertBasisSobolev_apply, etaH2HilbertBasisSobolev_apply, map_smul, map_smul,
      sobolevH2ToL2_etaH2Sobolev, sobolevH2ToL2_etaH2Sobolev,
      real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp orthonormal_etaH2Lp k l]
    by_cases hkl : k = l
    · subst hkl; simp [σ, sq]
    · simp [hkl]
  have hspec := sobolev_spectral_truncation_bound sobolevH2ToL2 etaH2HilbertBasisSobolev σ
    hσ_pos hσ_anti h_orth f m
  have hbest := sobolev_bestApprox_truncation_bound sobolevH2ToL2 etaH2HilbertBasisSobolev σ
    hσ_pos hσ_anti h_orth f m
  dsimp only at hspec hbest
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hspec hbest
  rw [h_η_fun] at hbest
  simp_rw [h_η] at hspec
  rw [show σ m ^ 2 = σH2Sq m from Real.sq_sqrt (σH2Sq_pos m).le] at hspec hbest
  exact ⟨hspec.1, hspec.2, hbest⟩

end Papers.arxiv_2204_04436
