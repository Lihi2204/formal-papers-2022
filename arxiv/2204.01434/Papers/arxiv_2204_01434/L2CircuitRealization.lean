module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaffey, Alberto Padoan, "Circuit
   Model Reduction with Scaled Relative Graphs", arXiv:2204.01434 (v2),
   https://arxiv.org/abs/2204.01434. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.HalfLineLaplace
public import Papers.arxiv_2204_01434.LatticeCircuitSRG
public import Papers.arxiv_2204_01434.AsymptoticsAndComparison

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete $L_2$ Lattice Circuit Realization, Dynamic RC Filter, and Nemytskii Resistors

Concrete realization on `L2Signal = MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ici 0))` of the
$n$-unit nonlinear RC lattice circuit and capacitor-removed truncation from Sections II, III, and V
of Thomas Chaffey and Alberto Padoan, *"Circuit Model Reduction with Scaled Relative Graphs"*
(`arXiv:2204.01434v2`), proved under standard Lean axioms: half-line integration by parts
(`integral_mul_deriv_halfLineMeasure`), dynamic LTI RC filter $G_{RC}(v) = v + v'$ on
$H^1_0([0, \infty)) \subset L_2$ (`rcFilterAdmittanceL2`) with capacitor `capacitorAdmittanceL2`
and Laplace law $(s + 1)\mathcal{L}[v](s)$, Nemytskii nonlinear resistors (`l2NemytskiiOp`,
`tanhPlusIdResistorL2`), linear elements (`unitConductanceL2`, `sectorResistorL2`), and joint
intended-domain non-vacuity (`intended_domain_nonvacuity_l2Signal`,
`intended_domain_nonvacuity_dynamic_rc_tanh_l2Signal`).

## Source correspondence
- Sections II, III-A, III-B (lines 318–322), and V (lines 514–580) of `arXiv:2204.01434v2`.
-/

@[expose] public section

namespace Papers.arxiv_2204_01434

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Half-Line Integration by Parts for $H^1([0, \infty))$ Signals -/

private lemma halfLineFTC_of_hasDerivAt_Ici {f f' : ℝ → ℝ} (hf' : MemLp f' 2 halfLineMeasure)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' t) t) :
    ∀ t ≥ 0, f t - f 0 = ∫ x in (0 : ℝ)..t, f' x := fun t ht ↦
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hderiv x (by rw [Set.uIcc_of_le ht] at hx; exact hx.1))
    (SobolevSpace.intervalIntegrable_of_memLp_Ioi
      (SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici ▸ hf') le_rfl ht)).symm

/-- Integration-by-parts identity on $[0, \infty)$: $\int_0^\infty f(t) f'(t)\, dt = -f(0)^2 / 2$
for $f, f' \in L_2([0, \infty), \mathbb{R})$ with $f'(t)$ the derivative of $f$ for $t \ge 0$. -/
theorem integral_mul_deriv_halfLineMeasure {f f' : ℝ → ℝ}
    (hf : MemLp f 2 halfLineMeasure) (hf' : MemLp f' 2 halfLineMeasure)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' t) t) :
    ∫ t, f t * f' t ∂halfLineMeasure = -(f 0) ^ 2 / 2 := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun t ↦ mul_comm (f t) (f' t))]
  exact SobolevSpace.integral_deriv_mul_self_Ici hf hf' (halfLineFTC_of_hasDerivAt_Ici hf' hderiv)

/-! ### Dynamic LTI Parallel RC Filter $G_{RC}(v) = v + v'$ and Capacitor $G_C(v) = v'$ -/

/-- Dynamic LTI parallel RC admittance $G_{RC}(v) = v + v'$ on $H^1_0([0, \infty)) \subset
`L2Signal`. -/
noncomputable def rcFilterAdmittanceL2 : L2Signal → Set L2Signal :=
  SobolevSpace.halfLineIdAddDerivZeroOp
/-- Definitional expansion of `rcFilterAdmittanceL2`. -/
theorem rcFilterAdmittanceL2_def (v : L2Signal) : rcFilterAdmittanceL2 v =
    {i : L2Signal | ∃ (f f' : ℝ → ℝ) (hf : MemLp f 2 halfLineMeasure)
      (hf' : MemLp f' 2 halfLineMeasure), f 0 = 0 ∧
        (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧
          v = hf.toLp f ∧ i = hf.toLp f + hf'.toLp f'} :=
  SobolevSpace.halfLineIdAddDerivZeroOp_def v
/-- Membership characterization for `rcFilterAdmittanceL2`. -/
@[simp, grind =] theorem mem_rcFilterAdmittanceL2_iff {v i : L2Signal} :
    i ∈ rcFilterAdmittanceL2 v ↔
      ∃ (f f' : ℝ → ℝ) (hf : MemLp f 2 halfLineMeasure) (hf' : MemLp f' 2 halfLineMeasure),
        f 0 = 0 ∧ (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧
          v = hf.toLp f ∧ i = hf.toLp f + hf'.toLp f' :=
  SobolevSpace.mem_halfLineIdAddDerivZeroOp_iff
/-- Zero input belongs to the zero-output graph of `rcFilterAdmittanceL2`. -/
theorem zero_mem_rcFilterAdmittanceL2_zero : (0 : L2Signal) ∈ rcFilterAdmittanceL2 0 :=
  mem_rcFilterAdmittanceL2_iff.mpr ⟨0, 0, MemLp.zero, MemLp.zero, rfl, fun t _ ↦ by simp,
    (MemLp.toLp_zero _).symm, by rw [MemLp.toLp_zero, add_zero]⟩
/-- `rcFilterAdmittanceL2` is at most single-valued on `L2Signal`. -/
theorem isAtMostSingleValued_rcFilterAdmittanceL2 :
    MonotoneOperator.IsAtMostSingleValued rcFilterAdmittanceL2 :=
  SobolevSpace.isAtMostSingleValued_halfLineIdAddDerivZeroOp
/-- The point at infinity does not belong to `srg rcFilterAdmittanceL2`. -/
theorem infty_notMem_srg_rcFilterAdmittanceL2 :
    OnePoint.infty ∉ MonotoneOperator.srg rcFilterAdmittanceL2 :=
  (MonotoneOperator.infty_mem_srg_iff).not.mpr
    (not_not.mpr isAtMostSingleValued_rcFilterAdmittanceL2)
/-- Exact energy identity $\langle v_1 - v_2, i_1 - i_2 \rangle = \|v_1 - v_2\|^2$ for
`rcFilterAdmittanceL2`. -/
theorem inner_rcFilterAdmittanceL2_eq_norm_sq {v₁ v₂ i₁ i₂ : L2Signal}
    (hi₁ : i₁ ∈ rcFilterAdmittanceL2 v₁) (hi₂ : i₂ ∈ rcFilterAdmittanceL2 v₂) :
    ⟪v₁ - v₂, i₁ - i₂⟫_ℝ = ‖v₁ - v₂‖ ^ 2 := by
  obtain ⟨f₁, f₁', hf₁, hf₁', hf₁0, hftc₁, rfl, rfl⟩ := mem_rcFilterAdmittanceL2_iff.mp hi₁
  obtain ⟨f₂, f₂', hf₂, hf₂', hf₂0, hftc₂, rfl, rfl⟩ := mem_rcFilterAdmittanceL2_iff.mp hi₂
  have hftc : ∀ t ≥ 0, (f₁ - f₂) t - (f₁ - f₂) 0 = ∫ x in (0)..t, (f₁' - f₂') x := fun t ht ↦ by
    dsimp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub
      (SobolevSpace.intervalIntegrable_of_memLp_Ioi
        (SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici ▸ hf₁') le_rfl ht)
      (SobolevSpace.intervalIntegrable_of_memLp_Ioi
        (SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici ▸ hf₂') le_rfl ht)]
    linarith [hftc₁ t ht, hftc₂ t ht]
  have hi_sub : (hf₁.toLp f₁ + hf₁'.toLp f₁') - (hf₂.toLp f₂ + hf₂'.toLp f₂') =
      (hf₁.sub hf₂).toLp (f₁ - f₂) + (hf₁'.sub hf₂').toLp (f₁' - f₂') := by
    rw [show (hf₁.toLp f₁ + hf₁'.toLp f₁') - (hf₂.toLp f₂ + hf₂'.toLp f₂') =
        (hf₁.toLp f₁ - hf₂.toLp f₂) + (hf₁'.toLp f₁' - hf₂'.toLp f₂') by abel,
      ← hf₁.toLp_sub hf₂, ← hf₁'.toLp_sub hf₂']
  rw [← hf₁.toLp_sub hf₂, hi_sub, real_inner_comm]
  exact SobolevSpace.inner_toLp_add_deriv_self_of_zero (hf₁.sub hf₂) (hf₁'.sub hf₂')
    (by simp [hf₁0, hf₂0]) hftc
/-- `rcFilterAdmittanceL2` is $1$-input strictly incrementally positive on `L2Signal`. -/
theorem isInputStrictlyIncrementallyPositive_rcFilterAdmittanceL2 :
    IsInputStrictlyIncrementallyPositive 1 rcFilterAdmittanceL2 :=
  SobolevSpace.isSetStronglyMonotone_halfLineIdAddDerivZeroOp
/-- The finite SRG of `rcFilterAdmittanceL2` lies on the vertical line $\mathrm{Re}(z) = 1$. -/
theorem finiteSRG_rcFilterAdmittanceL2_subset :
    MonotoneOperator.finiteSRG rcFilterAdmittanceL2 ⊆ {z : ℂ | z.re = 1} :=
  SobolevSpace.finiteSRG_halfLineIdAddDerivZeroOp_subset
/-- The extended SRG of `rcFilterAdmittanceL2` lies in `coerciveHalfPlaneRegion 1`. -/
theorem srg_rcFilterAdmittanceL2_subset :
    MonotoneOperator.srg rcFilterAdmittanceL2 ⊆ coerciveHalfPlaneRegion 1 :=
  (srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive 1).mpr
    isInputStrictlyIncrementallyPositive_rcFilterAdmittanceL2
/-- The inverse $G_{RC}^{-1}$ of `rcFilterAdmittanceL2` has full effective domain `Set.univ`. -/
theorem effectiveDomain_opInv_rcFilterAdmittanceL2_eq_univ :
    MonotoneOperator.effectiveDomain (MonotoneOperator.opInv rcFilterAdmittanceL2) = Set.univ :=
  SobolevSpace.effectiveDomain_opInv_halfLineIdAddDerivZeroOp
/-- `rcFilterAdmittanceL2` is maximally monotone on `L2Signal`. -/
theorem isMaximalMonotone_rcFilterAdmittanceL2 :
    MonotoneOperator.IsMaximalMonotone rcFilterAdmittanceL2 :=
  SobolevSpace.isMaximalMonotone_halfLineIdAddDerivZeroOp

/-- Dynamic LTI unit capacitor admittance $G_C(v) = v'$ on $H^1_0([0, \infty)) \subset L_2$. -/
noncomputable def capacitorAdmittanceL2 : L2Signal → Set L2Signal :=
  SobolevSpace.halfLineDerivZeroOp
/-- Definitional expansion of `capacitorAdmittanceL2`. -/
theorem capacitorAdmittanceL2_def (v : L2Signal) : capacitorAdmittanceL2 v =
    {i : L2Signal | ∃ (f f' : ℝ → ℝ) (hf : MemLp f 2 halfLineMeasure)
      (hf' : MemLp f' 2 halfLineMeasure), f 0 = 0 ∧
        (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧
          v = hf.toLp f ∧ i = hf'.toLp f'} :=
  SobolevSpace.halfLineDerivZeroOp_def v
/-- Membership characterization for `capacitorAdmittanceL2`. -/
@[simp, grind =] theorem mem_capacitorAdmittanceL2_iff {v i : L2Signal} :
    i ∈ capacitorAdmittanceL2 v ↔
      ∃ (f f' : ℝ → ℝ) (hf : MemLp f 2 halfLineMeasure) (hf' : MemLp f' 2 halfLineMeasure),
        f 0 = 0 ∧ (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧
          v = hf.toLp f ∧ i = hf'.toLp f' :=
  SobolevSpace.mem_halfLineDerivZeroOp_iff
/-- Zero input belongs to `capacitorAdmittanceL2 0`. -/
theorem zero_mem_capacitorAdmittanceL2_zero : (0 : L2Signal) ∈ capacitorAdmittanceL2 0 :=
  mem_capacitorAdmittanceL2_iff.mpr ⟨0, 0, MemLp.zero, MemLp.zero, rfl, fun t _ ↦ by simp,
    (MemLp.toLp_zero _).symm, (MemLp.toLp_zero _).symm⟩
/-- `capacitorAdmittanceL2` is at most single-valued on `L2Signal`. -/
theorem isAtMostSingleValued_capacitorAdmittanceL2 :
    MonotoneOperator.IsAtMostSingleValued capacitorAdmittanceL2 :=
  SobolevSpace.isAtMostSingleValued_halfLineDerivZeroOp
/-- `capacitorAdmittanceL2` is incrementally positive on `L2Signal`. -/
theorem isIncrementallyPositive_capacitorAdmittanceL2 :
    IsIncrementallyPositive capacitorAdmittanceL2 :=
  SobolevSpace.isSetMonotone_halfLineDerivZeroOp
/-- `capacitorAdmittanceL2` is maximally monotone on `L2Signal`. -/
theorem isMaximalMonotone_capacitorAdmittanceL2 :
    MonotoneOperator.IsMaximalMonotone capacitorAdmittanceL2 :=
  SobolevSpace.isMaximalMonotone_halfLineDerivZeroOp
/-- The finite SRG of `capacitorAdmittanceL2` lies on the imaginary axis $\mathrm{Re}(z) = 0$. -/
theorem finiteSRG_capacitorAdmittanceL2_subset :
    MonotoneOperator.finiteSRG capacitorAdmittanceL2 ⊆ {z : ℂ | z.re = 0} :=
  SobolevSpace.finiteSRG_halfLineDerivZeroOp_subset

/-- Complex Laplace transform transfer law for `rcFilterAdmittanceL2`: for $i \in G_{RC}(v)$ and
$\mathrm{Re}(s) > 0$, $\mathcal{L}[i](s) = (s + 1) \mathcal{L}[v](s)$. -/
theorem complexLaplace_rcFilterAdmittanceL2_eq {v i : L2Signal}
    (hi : i ∈ rcFilterAdmittanceL2 v) {s : ℂ} (hs : 0 < s.re) :
    LaplaceTransform.complexLaplace (fun t ↦ (i t : ℂ)) s =
      (s + 1) * LaplaceTransform.complexLaplace (fun t ↦ (v t : ℂ)) s := by
  obtain ⟨f, f', hf, hf', hf0, hftc, rfl, rfl⟩ := mem_rcFilterAdmittanceL2_iff.mp hi
  have hcongr : ∀ (g₁ g₂ : ℝ → ℝ), g₁ =ᵐ[volume.restrict (Set.Ioi 0)] g₂ →
      LaplaceTransform.complexLaplace (fun t ↦ (g₁ t : ℂ)) s =
        LaplaceTransform.complexLaplace (fun t ↦ (g₂ t : ℂ)) s := fun g₁ g₂ h ↦ by
    simp only [LaplaceTransform.complexLaplace_def]
    exact MeasureTheory.integral_congr_ae (h.mono fun t ht ↦ by dsimp only; rw [ht])
  have hi_ae : ((hf.toLp f + hf'.toLp f' : L2Signal) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun t ↦ f t + f' t := SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici ▸ by
    filter_upwards [Lp.coeFn_add (hf.toLp f) (hf'.toLp f'), hf.coeFn_toLp,
      hf'.coeFn_toLp] with t hadd ht₁ ht₂
    rw [hadd, Pi.add_apply, ht₁, ht₂]
  conv_lhs => rw [hcongr _ (fun t ↦ f t + f' t) hi_ae]
  conv_rhs =>
    rw [hcongr _ f (by rw [SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici]; exact hf.coeFn_toLp)]
  exact LaplaceTransform.complexLaplace_add_deriv_eq_of_ftc_zero
    (SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici ▸ hf)
    (SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici ▸ hf') hf0 hftc hs

/-- Complex Laplace transform transfer law for `capacitorAdmittanceL2`: for
$i \in G_C(v)$ and $\mathrm{Re}(s) > 0$, $\mathcal{L}[i](s) = s \mathcal{L}[v](s)$. -/
theorem complexLaplace_capacitorAdmittanceL2_eq {v i : L2Signal}
    (hi : i ∈ capacitorAdmittanceL2 v) {s : ℂ} (hs : 0 < s.re) :
    LaplaceTransform.complexLaplace (fun t ↦ (i t : ℂ)) s =
      s * LaplaceTransform.complexLaplace (fun t ↦ (v t : ℂ)) s := by
  obtain ⟨f, f', hf, hf', hf0, hftc, rfl, rfl⟩ := mem_capacitorAdmittanceL2_iff.mp hi
  have hcongr : ∀ (g₁ g₂ : ℝ → ℝ), g₁ =ᵐ[volume.restrict (Set.Ioi 0)] g₂ →
      LaplaceTransform.complexLaplace (fun t ↦ (g₁ t : ℂ)) s =
        LaplaceTransform.complexLaplace (fun t ↦ (g₂ t : ℂ)) s := fun g₁ g₂ h ↦ by
    simp only [LaplaceTransform.complexLaplace_def]
    exact MeasureTheory.integral_congr_ae (h.mono fun t ht ↦ by dsimp only; rw [ht])
  conv_lhs =>
    rw [hcongr _ f' (by rw [SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici]; exact hf'.coeFn_toLp)]
  conv_rhs =>
    rw [hcongr _ f (by rw [SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici]; exact hf.coeFn_toLp)]
  have hid := LaplaceTransform.complexLaplace_deriv_eq_of_ftc
    (SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici ▸ hf)
    (SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici ▸ hf') hftc hs
  simpa [hf0] using hid

/-- Concrete $H^1_0([0, \infty))$ Laplace transfer identity for an $L_2$ FTC pair $(f, f')$ with
$f(0) = 0$. -/
theorem complexLaplace_rcFilterAdmittanceL2_of_ftc {f f' : ℝ → ℝ}
    (hf : MemLp f 2 halfLineMeasure) (hf' : MemLp f' 2 halfLineMeasure)
    (hf0 : f 0 = 0) (hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x)
    {s : ℂ} (hs : 0 < s.re) :
    hf.toLp f + hf'.toLp f' ∈ rcFilterAdmittanceL2 (hf.toLp f) ∧
      LaplaceTransform.complexLaplace (fun t ↦ ((f t + f' t : ℝ) : ℂ)) s =
        (s + 1) * LaplaceTransform.complexLaplace (fun t ↦ (f t : ℂ)) s :=
  ⟨mem_rcFilterAdmittanceL2_iff.mpr ⟨f, f', hf, hf', hf0, hftc, rfl, rfl⟩,
    LaplaceTransform.complexLaplace_add_deriv_eq_of_ftc_zero
      (SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici ▸ hf)
      (SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici ▸ hf') hf0 hftc hs⟩

private lemma toLp_ne_zero_of_pos_on_Ioo {f : ℝ → ℝ} (hf : MemLp f 2 halfLineMeasure)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hpos : ∀ t ∈ Set.Ioo a b, f t ≠ 0) :
    hf.toLp f ≠ 0 := fun h0 ↦ by
  have hnull : halfLineMeasure {t | f t ≠ 0} = 0 := by
    simpa only [Pi.zero_apply] using
      ae_iff.mp (hf.coeFn_toLp.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 halfLineMeasure))
  have hinter : Set.Ioo a b ∩ Set.Ici 0 = Set.Ioo a b :=
    Set.inter_eq_left.mpr fun _ ht ↦ le_trans ha ht.1.le
  have hmeas_pos : halfLineMeasure (Set.Ioo a b) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, hinter, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  exact hmeas_pos (measure_mono_null (fun t ht ↦ hpos t ht) hnull)

/-- Smooth exponentially damped $H^1_0([0, \infty))$ test voltage $v_0(t) = t e^{-t}$. -/
noncomputable def expDecayLinearFun (t : ℝ) : ℝ := t * Real.exp (-t)
/-- Definitional expansion of `expDecayLinearFun`. -/
theorem expDecayLinearFun_def (t : ℝ) : expDecayLinearFun t = t * Real.exp (-t) := rfl
/-- At $t = 0$, `expDecayLinearFun 0 = 0`. -/
@[simp] theorem expDecayLinearFun_zero : expDecayLinearFun 0 = 0 := by simp [expDecayLinearFun_def]
/-- Derivative $v_0'(t) = (1 - t) e^{-t}$ of `expDecayLinearFun`. -/
noncomputable def expDecayDerivFun (t : ℝ) : ℝ := (1 - t) * Real.exp (-t)
/-- Definitional expansion of `expDecayDerivFun`. -/
theorem expDecayDerivFun_def (t : ℝ) : expDecayDerivFun t = (1 - t) * Real.exp (-t) := rfl
/-- Everywhere differentiability of `expDecayLinearFun` with derivative `expDecayDerivFun`. -/
theorem hasDerivAt_expDecayLinearFun (t : ℝ) :
    HasDerivAt expDecayLinearFun (expDecayDerivFun t) t :=
  ((hasDerivAt_id t).mul (hasDerivAt_neg t).exp).congr_deriv (by
    rw [expDecayDerivFun_def]; simp; ring)

private lemma memLp_poly_mul_exp_neg {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_bound : ∀ t ≥ (0 : ℝ), |p t| ≤ 2 * Real.exp (t / 2)) :
    MemLp (fun t ↦ p t * Real.exp (-t)) 2 halfLineMeasure := by
  have hfour : Integrable (fun t : ℝ ↦ 4 * Real.exp (-t)) halfLineMeasure :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_neg_Ioi 0)).const_mul 4
  have hcont : Continuous (fun t ↦ p t * Real.exp (-t)) :=
    hp_cont.mul (Real.continuous_exp.comp continuous_neg)
  refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr
    (hfour.mono' (hcont.pow 2).aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (p t)]
  have hexp : (Real.exp (t / 2)) ^ 2 * (Real.exp (-t)) ^ 2 = Real.exp (-t) := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc |p t| ^ 2 * Real.exp (-t) ^ 2
      ≤ (2 * Real.exp (t / 2)) ^ 2 * Real.exp (-t) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hp_bound t ht) 2) (sq_nonneg _)
    _ = 4 * Real.exp (-t) := by rw [mul_pow, mul_assoc, hexp]; norm_num
/-- `expDecayLinearFun` belongs to $L_2([0, \infty), \mathbb{R})$. -/
theorem memLp_expDecayLinearFun : MemLp expDecayLinearFun 2 halfLineMeasure :=
  memLp_poly_mul_exp_neg continuous_id fun t ht ↦ by
    rw [abs_of_nonneg ht]; linarith [Real.add_one_le_exp (t / 2)]
/-- `expDecayDerivFun` belongs to $L_2([0, \infty), \mathbb{R})$. -/
theorem memLp_expDecayDerivFun : MemLp expDecayDerivFun 2 halfLineMeasure :=
  memLp_poly_mul_exp_neg (continuous_const.sub continuous_id) fun t ht ↦ by
    have h1 : |1 - t| ≤ t + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [Real.add_one_le_exp (t / 2)]

private lemma expDecay_witness_ne_zero :
    memLp_expDecayLinearFun.toLp expDecayLinearFun ≠ 0 ∧
      memLp_expDecayDerivFun.toLp expDecayDerivFun ≠ 0 :=
  ⟨toLp_ne_zero_of_pos_on_Ioo memLp_expDecayLinearFun zero_le_one (by norm_num : (1 : ℝ) < 2)
      fun _ ht ↦ mul_ne_zero (by linarith [ht.1]) (Real.exp_ne_zero _),
    toLp_ne_zero_of_pos_on_Ioo memLp_expDecayDerivFun (by norm_num) (by norm_num : (2 : ℝ) < 3)
      fun _ ht ↦ mul_ne_zero (by linarith [ht.1]) (Real.exp_ne_zero _)⟩

private lemma expDecayLinearFun_mem_rcFilterAdmittanceL2 :
    memLp_expDecayLinearFun.toLp expDecayLinearFun +
      memLp_expDecayDerivFun.toLp expDecayDerivFun ∈
        rcFilterAdmittanceL2 (memLp_expDecayLinearFun.toLp expDecayLinearFun) :=
  mem_rcFilterAdmittanceL2_iff.mpr
    ⟨expDecayLinearFun, expDecayDerivFun, memLp_expDecayLinearFun, memLp_expDecayDerivFun,
      expDecayLinearFun_zero, halfLineFTC_of_hasDerivAt_Ici memLp_expDecayDerivFun
        (fun t _ ↦ hasDerivAt_expDecayLinearFun t), rfl, rfl⟩

/-- Dynamic signal witness: `rcFilterAdmittanceL2` admits nonzero $v_0$ with $i_0 \in G_{RC}(v_0)$
and $i_0 \ne v_0$. -/
theorem exists_dynamic_rcFilterAdmittanceL2_witness :
    ∃ v₀ i₀ : L2Signal, v₀ ≠ 0 ∧ i₀ ∈ rcFilterAdmittanceL2 v₀ ∧ i₀ ≠ v₀ :=
  ⟨_, _, expDecay_witness_ne_zero.1, expDecayLinearFun_mem_rcFilterAdmittanceL2,
    fun h ↦ expDecay_witness_ne_zero.2 (add_eq_left.mp h)⟩

/-- Dynamic frequency-response witness: `finiteSRG rcFilterAdmittanceL2` contains a non-real
point. -/
theorem exists_nonReal_mem_finiteSRG_rcFilterAdmittanceL2 :
    ∃ z ∈ MonotoneOperator.finiteSRG rcFilterAdmittanceL2, z.im ≠ 0 := by
  let v₀ := memLp_expDecayLinearFun.toLp expDecayLinearFun
  let d₀ := memLp_expDecayDerivFun.toLp expDecayDerivFun; let i₀ := v₀ + d₀
  obtain ⟨hv₀, hd₀⟩ := expDecay_witness_ne_zero; have hi₀ :=
    expDecayLinearFun_mem_rcFilterAdmittanceL2
  have hip : ⟪v₀, i₀⟫_ℝ = ‖v₀‖ ^ 2 := by
    simpa only [sub_zero] using
      inner_rcFilterAdmittanceL2_eq_norm_sq hi₀ zero_mem_rcFilterAdmittanceL2_zero
  have horth : ⟪v₀, d₀⟫_ℝ = 0 := by
    have hadd : ⟪v₀, v₀ + d₀⟫_ℝ = ‖v₀‖ ^ 2 + ⟪v₀, d₀⟫_ℝ := by
      rw [inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  have hi_sq : ‖i₀‖ ^ 2 = ‖v₀‖ ^ 2 + ‖d₀‖ ^ 2 := by
    change ‖v₀ + d₀‖ ^ 2 = _; rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hv_pos := norm_pos_iff.mpr hv₀; have hd_pos := norm_pos_iff.mpr hd₀
  have hi_pos : 0 < ‖i₀‖ := norm_pos_iff.mpr fun h0 ↦ by
    have : 0 < ‖i₀‖ ^ 2 := by nlinarith [sq_pos_of_pos hv_pos, sq_pos_of_pos hd_pos]
    simp [h0] at this
  have hsin_sq : ‖i₀‖ ^ 2 * ‖v₀‖ ^ 2 * Real.sin (MonotoneOperator.zeroedAngle i₀ v₀) ^ 2 =
      ‖d₀‖ ^ 2 * ‖v₀‖ ^ 2 := by
    rw [MonotoneOperator.sq_sin_zeroedAngle, real_inner_comm, hip, hi_sq]; ring
  refine ⟨MonotoneOperator.srgPoint i₀ 0 v₀ 0 true, MonotoneOperator.mem_finiteSRG_iff.mpr
    ⟨v₀, 0, i₀, 0, true, hi₀, zero_mem_rcFilterAdmittanceL2_zero, hv₀, rfl⟩, ?_⟩
  rw [MonotoneOperator.srgPoint_im_true, sub_zero, sub_zero]
  refine mul_ne_zero (div_ne_zero hi_pos.ne' hv_pos.ne') fun h0 ↦ ?_
  rw [h0, zero_pow two_ne_zero, mul_zero] at hsin_sq
  exact (mul_pos (sq_pos_of_pos hd_pos) (sq_pos_of_pos hv_pos)).ne hsin_sq

/-! ### Nemytskii Nonlinear Resistor Lifting on `L2Signal` -/

/-- Pointwise Nemytskii operator lifting `r : ℝ → ℝ` to a relation on `L2Signal`. -/
noncomputable def l2NemytskiiOp (r : ℝ → ℝ) (u : L2Signal) : Set L2Signal :=
  {y : L2Signal | (fun t ↦ r (u t)) =ᵐ[halfLineMeasure] y}
/-- Definitional expansion of `l2NemytskiiOp`. -/
theorem l2NemytskiiOp_def (r : ℝ → ℝ) (u : L2Signal) :
    l2NemytskiiOp r u = {y : L2Signal | (fun t ↦ r (u t)) =ᵐ[halfLineMeasure] y} := rfl
/-- Membership characterization for `l2NemytskiiOp`. -/
@[simp, grind =] theorem mem_l2NemytskiiOp_iff {r : ℝ → ℝ} {u y : L2Signal} :
    y ∈ l2NemytskiiOp r u ↔ (fun t ↦ r (u t)) =ᵐ[halfLineMeasure] y := Iff.rfl
/-- Every scalar characteristic satisfying `SatisfiesScalarSectorBound μ lam r` with
$0 \le \mu \le \lambda$ is globally $\lambda$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitz_of_satisfiesScalarSectorBound {μ lam : ℝ} (hμ : 0 ≤ μ) (hμlam : μ ≤ lam)
    {r : ℝ → ℝ} (hr : SatisfiesScalarSectorBound μ lam r) (u₁ u₂ : ℝ) :
    |r u₁ - r u₂| ≤ lam * |u₁ - u₂| := by
  have hR := (satisfiesScalarSectorBound_iff_hilbertSectorBound hμlam).mp hr
  simpa only [Real.norm_eq_abs] using
    (hR.hasIncrementalGainBound hμ hμlam) (u₁ := u₁) (u₂ := u₂) rfl rfl
/-- When $r(0) = 0$ and $r$ is globally Lipschitz on $\mathbb{R}$, `l2NemytskiiOp r` has full
effective domain `Set.univ` on `L2Signal`. -/
theorem effectiveDomain_l2NemytskiiOp_eq_univ {r : ℝ → ℝ} {L : ℝ} (hr0 : r 0 = 0)
    (hlip : ∀ x y : ℝ, |r x - r y| ≤ L * |x - y|) :
    MonotoneOperator.effectiveDomain (l2NemytskiiOp r) = Set.univ := by
  have hcont : Continuous r := Metric.continuous_iff.mpr fun x ε hε ↦ by
    let M := max L 1; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
    refine ⟨ε / M, div_pos hε hM, fun y hy ↦ ?_⟩; rw [Real.dist_eq] at hy ⊢
    calc |r y - r x| ≤ L * |y - x| := hlip y x
      _ ≤ M * |y - x| := mul_le_mul_of_nonneg_right (le_max_left L 1) (abs_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hy hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  rw [Set.eq_univ_iff_forall]; intro u
  have hu_sq := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hmeas := hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have hmem : MemLp (fun t ↦ r (u t)) 2 halfLineMeasure :=
    (memLp_two_iff_integrable_sq hmeas).mpr ((hu_sq.const_mul (L ^ 2)).mono' (hmeas.pow 2)
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (r (u t))]
        have h0 : |r (u t)| ≤ L * |u t| := by simpa [hr0] using hlip (u t) 0
        calc |r (u t)| ^ 2 ≤ (L * |u t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
          _ = L ^ 2 * u t ^ 2 := by rw [mul_pow, sq_abs]))
  exact MonotoneOperator.mem_effectiveDomain_iff.mpr ⟨hmem.toLp _, hmem.coeFn_toLp.symm⟩
/-- If $r(0) = 0$, then `(0 : L2Signal) ∈ l2NemytskiiOp r 0`. -/
theorem zero_mem_l2NemytskiiOp_zero {r : ℝ → ℝ} (hr0 : r 0 = 0) :
    (0 : L2Signal) ∈ l2NemytskiiOp r 0 := by
  rw [mem_l2NemytskiiOp_iff]
  filter_upwards [Lp.coeFn_zero ℝ 2 halfLineMeasure] with t ht
  rw [ht, Pi.zero_apply, hr0]
/-- Pointwise lifting of a scalar incremental sector bound $[\mu, \lambda]$ ($\mu \le \lambda$) to
`l2NemytskiiOp r` on `L2Signal`. -/
theorem satisfiesHilbertSectorBound_l2NemytskiiOp {μ lam : ℝ} (hμlam : μ ≤ lam) {r : ℝ → ℝ}
    (hr : SatisfiesScalarSectorBound μ lam r) :
    SatisfiesHilbertSectorBound μ lam (l2NemytskiiOp r) := by
  have hpt := (satisfiesScalarSectorBound_iff_hilbertSectorBound hμlam).mp hr
  intro u₁ u₂ y₁ y₂ hy₁ hy₂; rw [mem_l2NemytskiiOp_iff] at hy₁ hy₂; rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_nonneg_of_ae ?_
  filter_upwards [Lp.coeFn_sub y₁ y₂, Lp.coeFn_sub u₁ u₂,
    Lp.coeFn_sub (y₁ - y₂) (μ • (u₁ - u₂)), Lp.coeFn_sub (lam • (u₁ - u₂)) (y₁ - y₂),
    Lp.coeFn_smul μ (u₁ - u₂), Lp.coeFn_smul lam (u₁ - u₂), hy₁, hy₂] with
    t hdy hdu hleft hright hsm1 hsm2 hr1 hr2
  rw [hleft, hright, Pi.sub_apply, Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
    hdy, hdu, Pi.sub_apply, Pi.sub_apply, ← hr1, ← hr2]
  exact hpt (u₁ := u₁ t) (u₂ := u₂ t) rfl rfl

/-- Nonlinear resistor admittance $R^{-1}(v) = \tanh(v) + v$ lifted to `L2Signal`. -/
noncomputable def tanhPlusIdAdmittanceL2 : L2Signal → Set L2Signal :=
  l2NemytskiiOp tanhPlusIdAdmittance
/-- Definitional expansion of `tanhPlusIdAdmittanceL2`. -/
theorem tanhPlusIdAdmittanceL2_def :
    tanhPlusIdAdmittanceL2 = l2NemytskiiOp tanhPlusIdAdmittance := rfl
/-- Nonlinear resistor $R = (R^{-1})^{-1}$ for $R^{-1}(v) = \tanh(v) + v$ on `L2Signal`. -/
noncomputable def tanhPlusIdResistorL2 : L2Signal → Set L2Signal :=
  l2NemytskiiOp tanhPlusIdResistorFun
/-- Definitional expansion of `tanhPlusIdResistorL2`. -/
theorem tanhPlusIdResistorL2_def :
    tanhPlusIdResistorL2 = l2NemytskiiOp tanhPlusIdResistorFun := rfl
/-- Relational inverse of `tanhPlusIdAdmittanceL2` on `L2Signal` equals `tanhPlusIdResistorL2`. -/
theorem opInv_tanhPlusIdAdmittanceL2_eq :
    MonotoneOperator.opInv tanhPlusIdAdmittanceL2 = tanhPlusIdResistorL2 := by
  funext i; ext v
  simp only [MonotoneOperator.mem_opInv_iff, tanhPlusIdAdmittanceL2_def, tanhPlusIdResistorL2_def,
    mem_l2NemytskiiOp_iff]
  exact ⟨fun h ↦ h.mono fun t ht ↦ by dsimp only at ht ⊢; rw [← ht,
    tanhPlusIdResistorFun_admittance],
    fun h ↦ h.mono fun t ht ↦ by dsimp only at ht ⊢; rw [← ht, tanhPlusIdAdmittance_resistorFun]⟩
/-- `tanhPlusIdResistorL2` satisfies `SatisfiesHilbertSectorBound (1 / 2) 1` on `L2Signal`. -/
theorem satisfiesHilbertSectorBound_tanhPlusIdResistorL2 :
    SatisfiesHilbertSectorBound (1 / 2) 1 tanhPlusIdResistorL2 :=
  satisfiesHilbertSectorBound_l2NemytskiiOp (by norm_num : (1 / 2 : ℝ) ≤ 1)
    satisfiesScalarSectorBound_tanhPlusIdResistorFun
/-- `tanhPlusIdResistorL2` has full effective domain `Set.univ` on `L2Signal`. -/
theorem effectiveDomain_tanhPlusIdResistorL2_eq_univ :
    MonotoneOperator.effectiveDomain tanhPlusIdResistorL2 = Set.univ :=
  effectiveDomain_l2NemytskiiOp_eq_univ (L := 1) tanhPlusIdResistorFun_zero
    (fun x y ↦ by simpa only [one_mul] using abs_tanhPlusIdResistorFun_sub_le x y)
/-- At zero current, `(0 : L2Signal) ∈ tanhPlusIdResistorL2 0`. -/
theorem zero_mem_tanhPlusIdResistorL2_zero : (0 : L2Signal) ∈ tanhPlusIdResistorL2 0 :=
  zero_mem_l2NemytskiiOp_zero tanhPlusIdResistorFun_zero
/-- On `unitPulseL2Signal`, `tanhPlusIdResistorL2` produces a nonzero output. -/
theorem exists_nonzero_mem_tanhPlusIdResistorL2 :
    ∃ v ∈ tanhPlusIdResistorL2 unitPulseL2Signal, v ≠ 0 := by
  obtain ⟨v, hv⟩ := MonotoneOperator.mem_effectiveDomain_iff.mp
    (effectiveDomain_tanhPlusIdResistorL2_eq_univ ▸ Set.mem_univ unitPulseL2Signal)
  refine ⟨v, hv, fun hv0 ↦ ?_⟩
  have hpos := satisfiesHilbertSectorBound_tanhPlusIdResistorL2.isInputStrictlyIncrementallyPositive
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hv zero_mem_tanhPlusIdResistorL2_zero
  rw [hv0, sub_zero, sub_zero, inner_zero_right, norm_unitPulseL2Signal, one_pow, mul_one] at hpos
  linarith

/-! ### Linear Elements, Lattice Evaluation, and Joint Intended-Domain Non-Vacuity on `L2Signal`
-/

/-- Unit linear conductance $G_{\mathrm{lin}}(v) = v$ on `L2Signal`. -/
noncomputable def unitConductanceL2 : L2Signal → Set L2Signal := linearImpedance 1
/-- Definitional expansion of `unitConductanceL2`. -/
theorem unitConductanceL2_def : unitConductanceL2 = linearImpedance (H := L2Signal) 1 := rfl
/-- Membership characterization for `unitConductanceL2`. -/
@[simp, grind =] theorem mem_unitConductanceL2_iff {u y : L2Signal} :
    y ∈ unitConductanceL2 u ↔ y = u := by
  rw [unitConductanceL2_def, mem_linearImpedance_iff, one_smul]
/-- Zero input belongs to `unitConductanceL2 0`. -/
theorem zero_mem_unitConductanceL2_zero : (0 : L2Signal) ∈ unitConductanceL2 0 := by simp
/-- `unitConductanceL2` is $1$-input strictly incrementally positive. -/
theorem isInputStrictlyIncrementallyPositive_unitConductanceL2 :
    IsInputStrictlyIncrementallyPositive 1 unitConductanceL2 :=
  isInputStrictlyIncrementallyPositive_linearImpedance 1
/-- The point at infinity does not belong to `srg unitConductanceL2`. -/
theorem infty_notMem_srg_unitConductanceL2 :
    OnePoint.infty ∉ MonotoneOperator.srg unitConductanceL2 := by
  rw [MonotoneOperator.infty_mem_srg_iff, not_not, MonotoneOperator.isAtMostSingleValued_iff]
  intro u y₁ hy₁ y₂ hy₂; rw [mem_unitConductanceL2_iff] at hy₁ hy₂; exact hy₁.trans hy₂.symm
/-- The finite SRG of `unitConductanceL2` lies on the vertical line $\mathrm{Re}(z) = 1$. -/
theorem finiteSRG_unitConductanceL2_subset :
    MonotoneOperator.finiteSRG unitConductanceL2 ⊆ {z : ℂ | z.re = 1} := by
  rintro w hw
  obtain ⟨u₁, u₂, y₁, y₂, sgn, hy₁, hy₂, hne, rfl⟩ := MonotoneOperator.mem_finiteSRG_iff.mp hw
  rw [mem_unitConductanceL2_iff] at hy₁ hy₂; rw [hy₁, hy₂]
  change (MonotoneOperator.srgPoint u₁ u₂ u₁ u₂ sgn).re = 1
  rw [MonotoneOperator.srgPoint_re u₁ u₂ hne sgn, real_inner_self_eq_norm_sq]
  exact div_self (pow_ne_zero 2 (norm_sub_pos_iff.mpr hne).ne')
/-- `unitConductanceL2` coincides with `MonotoneOperator.ofFun id`. -/
theorem unitConductanceL2_eq_ofFun_id :
    unitConductanceL2 = MonotoneOperator.ofFun (id : L2Signal → L2Signal) := by
  funext u; ext y; simp
/-- Parallel decomposition $G_{RC} = G_{\mathrm{lin}} + G_C$ on $H^1_0([0, \infty))$. -/
theorem rcFilterAdmittanceL2_eq_opAdd_unitConductance_capacitor :
    rcFilterAdmittanceL2 = MonotoneOperator.opAdd unitConductanceL2 capacitorAdmittanceL2 := by
  rw [unitConductanceL2_eq_ofFun_id]; exact SobolevSpace.halfLineIdAddDerivZeroOp_eq_opAdd

/-- Linear sector-bounded resistor $R(i) = r \cdot i$ on `L2Signal`. -/
noncomputable def sectorResistorL2 (r : ℝ) : L2Signal → Set L2Signal := linearImpedance r
/-- Definitional expansion of `sectorResistorL2`. -/
theorem sectorResistorL2_def (r : ℝ) :
    sectorResistorL2 r = linearImpedance (H := L2Signal) r := rfl
/-- Membership characterization for `sectorResistorL2 r`. -/
@[simp, grind =] theorem mem_sectorResistorL2_iff {r : ℝ} {u y : L2Signal} :
    y ∈ sectorResistorL2 r u ↔ y = r • u := Iff.rfl
/-- `sectorResistorL2 r` satisfies `SatisfiesHilbertSectorBound μ lam` for $\mu \le r \le \lambda$.
-/
theorem satisfiesHilbertSectorBound_sectorResistorL2 {μ lam r : ℝ} (hμ : μ ≤ r) (hlam : r ≤ lam) :
    SatisfiesHilbertSectorBound μ lam (sectorResistorL2 r) := by
  intro u₁ u₂ y₁ y₂ hy₁ hy₂; rw [mem_sectorResistorL2_iff] at hy₁ hy₂; subst hy₁; subst hy₂
  rw [← smul_sub, ← sub_smul, ← sub_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact mul_nonneg (sub_nonneg.mpr hμ) (mul_nonneg (sub_nonneg.mpr hlam) (sq_nonneg _))

/-- Exact evaluation of `latticeStep` on positive linear impedances. -/
theorem latticeStep_linearImpedance {H : Type*} [AddCommGroup H] [Module ℝ H]
    {g r z : ℝ} (hrz : r + z ≠ 0) (hden : g + (r + z)⁻¹ ≠ 0) :
    latticeStep (linearImpedance (H := H) g) (linearImpedance r) (linearImpedance z) =
      linearImpedance (g + (r + z)⁻¹)⁻¹ := by
  rw [latticeStep_def, opAdd_linearImpedance, opInv_linearImpedance hrz, opAdd_linearImpedance,
    opInv_linearImpedance hden]
/-- Exact evaluation of `generalLatticeImpedance` with unit linear conductances and linear
resistor $\lambda \ge 0$. -/
theorem generalLatticeImpedance_linearImpedance_one {H : Type*} [AddCommGroup H]
    [Module ℝ H] {lam : ℝ} (hlam : 0 ≤ lam) {G_stage : ℕ → H → Set H} :
    ∀ {n : ℕ}, (∀ k ≤ n, G_stage k = linearImpedance 1) →
      generalLatticeImpedance G_stage (linearImpedance lam) n =
        linearImpedance (latticeSecantGain lam n)
  | 0, hG => by
    rw [generalLatticeImpedance_zero, hG 0 le_rfl, opInv_linearImpedance one_ne_zero, inv_one,
      latticeSecantGain_zero]
  | n + 1, hG => by
    have hpos := add_pos_of_nonneg_of_pos hlam (latticeSecantGain_pos hlam n)
    have hden := add_pos zero_lt_one (inv_pos.mpr hpos)
    rw [generalLatticeImpedance_succ, hG (n + 1) le_rfl,
      generalLatticeImpedance_linearImpedance_one hlam (fun k hk ↦ hG k (Nat.le_succ_of_le hk)),
      latticeStep_linearImpedance hpos.ne' hden.ne', latticeSecantGain_succ]
/-- Exact evaluation of `latticeImpedance unitConductanceL2 (sectorResistorL2 lam) n`. -/
theorem latticeImpedance_unitConductanceL2_sectorResistorL2 {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    latticeImpedance unitConductanceL2 (sectorResistorL2 lam) n =
      linearImpedance (latticeSecantGain lam n) :=
  generalLatticeImpedance_linearImpedance_one hlam (fun _ _ ↦ rfl)
/-- Exact evaluation of `capacitorTruncatedLatticeImpedance` with `unitConductanceL2` and
`sectorResistorL2 lam`. -/
theorem capacitorTruncatedLatticeImpedance_unitConductanceL2_sectorResistorL2 {lam : ℝ}
    (hlam : 0 ≤ lam) (n r : ℕ) :
    capacitorTruncatedLatticeImpedance unitConductanceL2 unitConductanceL2
        (sectorResistorL2 lam) n r =
      linearImpedance (latticeSecantGain lam n) := by
  rw [capacitorTruncatedLatticeImpedance_def]
  exact generalLatticeImpedance_linearImpedance_one hlam (fun k _ ↦ by split_ifs <;> rfl)

/-- Joint intended-domain non-vacuity on `L2Signal` with linear components `unitConductanceL2` and
`sectorResistorL2 lam`. -/
theorem intended_domain_nonvacuity_l2Signal {μ lam : ℝ} (hμ : 0 < μ) (hμlam : μ ≤ lam)
    {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    let G_RC := unitConductanceL2; let G_lin := unitConductanceL2; let R := sectorResistorL2 lam
    let C_n := latticeImpedance G_RC R n
    let C_hat := capacitorTruncatedLatticeImpedance G_RC G_lin R n r
    OnePoint.infty ∉ MonotoneOperator.srg G_RC ∧
      MonotoneOperator.finiteSRG G_RC ⊆ {z : ℂ | z.re = 1} ∧
      OnePoint.infty ∉ MonotoneOperator.srg G_lin ∧
      MonotoneOperator.finiteSRG G_lin ⊆ {z : ℂ | z.re = 1} ∧
      MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam ∧
      IsInputStrictlyIncrementallyPositive 1 G_RC ∧
      IsInputStrictlyIncrementallyPositive 1 G_lin ∧ SatisfiesHilbertSectorBound μ lam R ∧
      (0 : L2Signal) ∈ G_RC 0 ∧ (0 : L2Signal) ∈ G_lin 0 ∧ (0 : L2Signal) ∈ R 0 ∧
      MonotoneOperator.finiteSRG C_n ⊆ srgCrescent (1 + μ⁻¹)⁻¹ (latticeSecantGain lam n) ∧
      MonotoneOperator.finiteSRG C_hat ⊆ srgCrescent (1 + μ⁻¹)⁻¹ (latticeSecantGain lam n) ∧
      IsOutputStrictlyIncrementallyPositive (latticeSecantGain lam n) C_n ∧
      IsOutputStrictlyIncrementallyPositive (latticeSecantGain lam n) C_hat ∧
      zeroInputErrorGain C_n C_hat ≤ incrementalErrorGain C_n C_hat ∧
      incrementalErrorGain C_n C_hat ≤ latticeSecantGain lam n ∧
      MonotoneOperator.effectiveDomain C_n = Set.univ ∧
      MonotoneOperator.effectiveDomain C_hat = Set.univ ∧
      (0 : L2Signal) ∈ C_n 0 ∧ (0 : L2Signal) ∈ C_hat 0 ∧
      (∃ v ∈ C_n unitPulseL2Signal, v ≠ 0) ∧ (∃ v_hat ∈ C_hat unitPulseL2Signal, v_hat ≠ 0) ∧
      0 < latticeSecantGain lam n ∧ latticeSecantGain lam n < 1 := by
  intro G_RC G_lin R C_n C_hat; have hlam : 0 ≤ lam := (hμ.trans_le hμlam).le
  have hR_sec := satisfiesHilbertSectorBound_sectorResistorL2 hμlam le_rfl
  have hR_srg := (srg_subset_realDiamDisk_iff_satisfiesHilbertSectorBound hμ.le hμlam).mpr hR_sec
  have hR0 : (0 : L2Signal) ∈ R 0 := by simp [R]
  have hCn_eq : C_n = linearImpedance (latticeSecantGain lam n) :=
    latticeImpedance_unitConductanceL2_sectorResistorL2 hlam n
  have hChat_eq : C_hat = linearImpedance (latticeSecantGain lam n) :=
    capacitorTruncatedLatticeImpedance_unitConductanceL2_sectorResistorL2 hlam n r
  have hgain_pos := latticeSecantGain_pos hlam n
  have hb := lattice_truncation_error_gain_bounds_of_sectorBound hμ.le hμlam
    isInputStrictlyIncrementallyPositive_unitConductanceL2
    isInputStrictlyIncrementallyPositive_unitConductanceL2 hR_sec
    zero_mem_unitConductanceL2_zero zero_mem_unitConductanceL2_zero hR0 n r
  refine ⟨infty_notMem_srg_unitConductanceL2, finiteSRG_unitConductanceL2_subset,
    infty_notMem_srg_unitConductanceL2, finiteSRG_unitConductanceL2_subset, hR_srg,
    isInputStrictlyIncrementallyPositive_unitConductanceL2,
    isInputStrictlyIncrementallyPositive_unitConductanceL2, hR_sec,
    zero_mem_unitConductanceL2_zero, zero_mem_unitConductanceL2_zero, hR0,
    finiteSRG_latticeImpedance_subset_srgCrescent hμ hμlam infty_notMem_srg_unitConductanceL2
      finiteSRG_unitConductanceL2_subset hR_srg hn,
    finiteSRG_capacitorTruncatedLatticeImpedance_subset_srgCrescent hμ hμlam
      infty_notMem_srg_unitConductanceL2 finiteSRG_unitConductanceL2_subset
      infty_notMem_srg_unitConductanceL2 finiteSRG_unitConductanceL2_subset hR_srg hn r,
    hb.1, hb.2.1, hb.2.2.1.1, hb.2.2.1.2,
    by rw [hCn_eq, linearImpedance_def, MonotoneOperator.effectiveDomain_ofFun],
    by rw [hChat_eq, linearImpedance_def, MonotoneOperator.effectiveDomain_ofFun],
    by rw [hCn_eq, mem_linearImpedance_iff, smul_zero],
    by rw [hChat_eq, mem_linearImpedance_iff, smul_zero],
    ⟨latticeSecantGain lam n • unitPulseL2Signal, by rw [hCn_eq, mem_linearImpedance_iff],
      smul_ne_zero hgain_pos.ne' unitPulseL2Signal_ne_zero⟩,
    ⟨latticeSecantGain lam n • unitPulseL2Signal, by rw [hChat_eq, mem_linearImpedance_iff],
      smul_ne_zero hgain_pos.ne' unitPulseL2Signal_ne_zero⟩,
    hgain_pos, latticeSecantGain_lt_one hlam hn⟩

private lemma contDiff_tanhPlusIdResistorFun : ContDiff ℝ (⊤ : ℕ∞) tanhPlusIdResistorFun := by
  have hadm : ContDiff ℝ (⊤ : ℕ∞) tanhPlusIdAdmittance := by
    rw [show tanhPlusIdAdmittance = fun v : ℝ ↦ Real.sinh v / Real.cosh v + v from
      funext fun v ↦ by rw [tanhPlusIdAdmittance_def, Real.tanh_eq_sinh_div_cosh]]
    exact (Real.contDiff_sinh.div Real.contDiff_cosh fun v ↦ (Real.cosh_pos v).ne').add contDiff_id
  rw [contDiff_iff_contDiffAt]; intro i
  let v := tanhPlusIdResistorFun i; let c : ℝ := ((Real.cosh v) ^ 2)⁻¹ + 1
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c (by positivity))
  have hd : HasDerivAt tanhPlusIdAdmittance c v := by
    have hnum : Real.cosh v * Real.cosh v - Real.sinh v * Real.sinh v = 1 := by
      linear_combination Real.cosh_sq_sub_sinh_sq v
    have htanh : HasDerivAt Real.tanh ((Real.cosh v) ^ 2)⁻¹ v := by
      rw [show Real.tanh = Real.sinh / Real.cosh from funext Real.tanh_eq_sinh_div_cosh,
        ← one_div, ← hnum]
      exact (Real.hasDerivAt_sinh v).div (Real.hasDerivAt_cosh v) (Real.cosh_pos v).ne'
    exact htanh.add (hasDerivAt_id v)
  have hf' : HasFDerivAt tanhPlusIdAdmittance (e : ℝ →L[ℝ] ℝ) v := by
    rw [show (e : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c by ext; simp [e]]
    exact hd.hasFDerivAt
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have heq : tanhPlusIdResistorFun =ᶠ[𝓝 (tanhPlusIdAdmittance v)]
      hadm.contDiffAt.localInverse hf' hn := by
    filter_upwards [(hadm.contDiffAt.hasStrictFDerivAt hf' hn).eventually_right_inverse] with y hy
    exact strictMono_tanhPlusIdAdmittance.injective
      ((tanhPlusIdAdmittance_resistorFun y).trans hy.symm)
  rw [← tanhPlusIdAdmittance_resistorFun i]
  exact (hadm.contDiffAt.to_localInverse hf' hn).congr_of_eventuallyEq heq

private def IsTestSignal (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ t : ℝ, t ∉ Set.Icc (5 / 4 : ℝ) (7 / 4) → f t = 0
private lemma isTestSignal_memLp {f : ℝ → ℝ} (hf : IsTestSignal f) : MemLp f 2 halfLineMeasure :=
  (memLp_two_iff_integrable_sq hf.1.continuous.aestronglyMeasurable).mpr
    ((hf.1.continuous.pow 2).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact (f := f) isCompact_Icc fun t ht ↦ by
        by_contra hn; exact ht (hf.2 t hn)).comp_left (zero_pow two_ne_zero)))
private lemma isTestSignal_add {f g : ℝ → ℝ} (hf : IsTestSignal f) (hg : IsTestSignal g) :
    IsTestSignal (f + g) :=
  ⟨hf.1.add hg.1, fun t ht ↦ by rw [Pi.add_apply, hf.2 t ht, hg.2 t ht, add_zero]⟩
private lemma isTestSignal_deriv {f : ℝ → ℝ} (hf : IsTestSignal f) : IsTestSignal (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp hf.1).2, fun t ht ↦ by
    have hev : f =ᶠ[𝓝 t] 0 :=
      Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht) fun x hx ↦ hf.2 x hx
    rw [hev.deriv_eq]; simp⟩
private lemma isTestSignal_toLp_mem_rcFilterAdmittanceL2 {f : ℝ → ℝ} (hf : IsTestSignal f) :
    (isTestSignal_memLp (isTestSignal_add hf (isTestSignal_deriv hf))).toLp (f + deriv f) ∈
      rcFilterAdmittanceL2 ((isTestSignal_memLp hf).toLp f) :=
  mem_rcFilterAdmittanceL2_iff.mpr
    ⟨f, deriv f, isTestSignal_memLp hf, isTestSignal_memLp (isTestSignal_deriv hf),
      hf.2 0 (by norm_num),
        halfLineFTC_of_hasDerivAt_Ici (isTestSignal_memLp (isTestSignal_deriv hf))
        (fun t _ ↦ ((contDiff_infty_iff_deriv.mp hf.1).1 t).hasDerivAt), rfl,
      (isTestSignal_memLp hf).toLp_add (isTestSignal_memLp (isTestSignal_deriv hf))⟩

private lemma stage_output_strict_inner_pos (G_stage : ℕ → L2Signal → Set L2Signal)
    (hG : ∀ k, G_stage k = rcFilterAdmittanceL2 ∨ G_stage k = unitConductanceL2)
    {R : L2Signal → Set L2Signal} (hR_sec : SatisfiesHilbertSectorBound 0 1 R)
    (hR0 : (0 : L2Signal) ∈ R 0) {n : ℕ} {i v : L2Signal} (hv_ne : v ≠ 0)
    (hv : v ∈ generalLatticeImpedance G_stage R n i) : 0 < ⟪i, v⟫_ℝ := by
  have hS : ∀ k, MonotoneOperator.srg (G_stage k) ⊆ coerciveHalfPlaneRegion 1 := fun k ↦ by
    rcases hG k with hk | hk <;> rw [hk]
    · exact srg_rcFilterAdmittanceL2_subset
    · exact (srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive 1).mpr
        isInputStrictlyIncrementallyPositive_unitConductanceL2
  have h0 : ∀ k, (0 : L2Signal) ∈ G_stage k 0 := fun k ↦ by
    rcases hG k with hk | hk <;> rw [hk]
    · exact zero_mem_rcFilterAdmittanceL2_zero
    · exact zero_mem_unitConductanceL2_zero
  have hout := ((srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive
    (latticeSecantGain_pos zero_le_one n).le).mp
    (srg_generalLatticeImpedance_subset_secantDiskRegion zero_le_one
      ((srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive zero_le_one).mpr
        (hR_sec.isOutputStrictlyIncrementallyPositive le_rfl zero_le_one)) fun k _ ↦ hS k))
    hv (zero_mem_generalLatticeImpedance_zero hR0 fun k _ ↦ h0 k)
  rw [sub_zero, sub_zero] at hout
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv_ne), latticeSecantGain_pos zero_le_one n]

private lemma smul_mem_stage (G_stage : ℕ → L2Signal → Set L2Signal)
    (hG : ∀ k, G_stage k = rcFilterAdmittanceL2 ∨ G_stage k = unitConductanceL2)
    (k : ℕ) (c : ℝ) {v i : L2Signal} (hi : i ∈ G_stage k v) :
    c • i ∈ G_stage k (c • v) := by
  rcases hG k with hk | hk <;> rw [hk] at hi ⊢
  · rw [mem_rcFilterAdmittanceL2_iff] at hi ⊢
    obtain ⟨f, f', hf, hf', hf0, hftc, rfl, rfl⟩ := hi
    refine ⟨c • f, c • f', hf.const_smul c, hf'.const_smul c, by simp [hf0], fun t ht ↦ ?_,
      (hf.toLp_const_smul c).symm, by rw [smul_add, hf.toLp_const_smul c, hf'.toLp_const_smul c]⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, hftc t ht,
      intervalIntegral.integral_const_mul]
  · rw [mem_unitConductanceL2_iff] at hi ⊢; rw [hi]

private lemma exists_nonzero_dynamic_generalLattice_core
    (G_stage : ℕ → L2Signal → Set L2Signal)
    (hG : ∀ k, G_stage k = rcFilterAdmittanceL2 ∨ G_stage k = unitConductanceL2)
    {R : L2Signal → Set L2Signal} (hR_sec : SatisfiesHilbertSectorBound 0 1 R)
    (hR0 : (0 : L2Signal) ∈ R 0) (sh : Bool)
    (hR_step : ∀ (fi : ℝ → ℝ) (hfi : IsTestSignal fi),
      ∃ (fR : ℝ → ℝ) (hfR : IsTestSignal fR) (δ₁ : ℝ), 0 < δ₁ ∧
        ∀ c : ℝ, (if sh then 0 < c ∧ c ≤ δ₁ else c = 1) →
          c • (isTestSignal_memLp hfR).toLp fR ∈ R (c • (isTestSignal_memLp hfi).toLp fi)) :
    ∀ n : ℕ, ∃ (fi fv : ℝ → ℝ) (hfi : IsTestSignal fi) (hfv : IsTestSignal fv) (δ : ℝ),
      0 < δ ∧ (isTestSignal_memLp hfi).toLp fi ≠ 0 ∧ (isTestSignal_memLp hfv).toLp fv ≠ 0 ∧
      ∀ c : ℝ, (if sh then 0 < c ∧ c ≤ δ else c = 1) →
        c • (isTestSignal_memLp hfv).toLp fv ∈
          generalLatticeImpedance G_stage R n (c • (isTestSignal_memLp hfi).toLp fi)
  | 0 => by
    let b : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
    have hfv : IsTestSignal b := ⟨b.contDiff, fun t ht ↦ by
      by_contra hne
      have hm : t ∈ Metric.ball (3 / 2 : ℝ) (1 / 4) := by rw [← b.support_eq]; exact hne
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm; exact ht ⟨by linarith, by linarith⟩⟩
    have hv_ne : (isTestSignal_memLp hfv).toLp b ≠ 0 := toLp_ne_zero_of_pos_on_Ioo
      (isTestSignal_memLp hfv) (by norm_num : (0 : ℝ) ≤ 11 / 8)
      (by norm_num : (11 / 8 : ℝ) < 13 / 8) fun t ht ↦ by
        have hcb : t ∈ Metric.closedBall (3 / 2 : ℝ) (1 / 8) := by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          constructor <;> linarith [ht.1, ht.2]
        rw [b.one_of_mem_closedBall hcb]
        exact one_ne_zero
    rcases hG 0 with h0 | h0
    · refine ⟨b + deriv b, b, isTestSignal_add hfv (isTestSignal_deriv hfv), hfv, 1,
        one_pos, ?_, hv_ne, fun c _ ↦ ?_⟩
      · intro hi0
        have hpos := isInputStrictlyIncrementallyPositive_rcFilterAdmittanceL2
          (isTestSignal_toLp_mem_rcFilterAdmittanceL2 hfv) zero_mem_rcFilterAdmittanceL2_zero
        rw [hi0, sub_zero, sub_zero, inner_zero_right, one_mul] at hpos
        exact hv_ne (norm_le_zero_iff.mp
          (by nlinarith [norm_nonneg ((isTestSignal_memLp hfv).toLp b)]))
      · rw [generalLatticeImpedance_zero, MonotoneOperator.mem_opInv_iff, h0,
          (isTestSignal_memLp hfv).toLp_add (isTestSignal_memLp (isTestSignal_deriv hfv))]
        exact h0 ▸ smul_mem_stage G_stage hG 0 c
          (h0.symm ▸ isTestSignal_toLp_mem_rcFilterAdmittanceL2 hfv)
    · exact ⟨b, b, hfv, hfv, 1, one_pos, hv_ne, hv_ne, fun c _ ↦ by
        rw [generalLatticeImpedance_zero, MonotoneOperator.mem_opInv_iff, h0,
          mem_unitConductanceL2_iff]⟩
  | n + 1 => by
    obtain ⟨fi, fv, hfi, hfv, δ, hδ, _, hv_ne, hmem_n⟩ :=
      exists_nonzero_dynamic_generalLattice_core G_stage hG hR_sec hR0 sh hR_step n
    obtain ⟨fR, hfR, δ₁, hδ₁, hR_c⟩ := hR_step fi hfi
    let δ' := min δ δ₁; have hδ' : 0 < δ' := lt_min hδ hδ₁
    let c₀ : ℝ := if sh then δ' else 1
    have hc₀_pos : 0 < c₀ := by cases sh <;> [exact one_pos; exact hδ']
    have hc₀_l : if sh then 0 < c₀ ∧ c₀ ≤ δ else c₀ = 1 := by
      cases sh <;> [exact rfl; exact ⟨hδ', min_le_left _ _⟩]
    have hc₀_r : if sh then 0 < c₀ ∧ c₀ ≤ δ₁ else c₀ = 1 := by
      cases sh <;> [exact rfl; exact ⟨hδ', min_le_right _ _⟩]
    let i_n := (isTestSignal_memLp hfi).toLp fi
    let v_n := (isTestSignal_memLp hfv).toLp fv; let vR := (isTestSignal_memLp hfR).toLp fR
    have hip_R : 0 ≤ ⟪i_n, vR⟫_ℝ := by
      have h := hR_sec.isInputStrictlyIncrementallyPositive zero_le_one (hR_c c₀ hc₀_r) hR0
      rw [sub_zero, sub_zero, zero_mul, real_inner_smul_left, real_inner_smul_right,
        ← mul_assoc] at h
      exact nonneg_of_mul_nonneg_right h (mul_pos hc₀_pos hc₀_pos)
    have hip_Z : 0 < ⟪i_n, v_n⟫_ℝ := by
      have h := stage_output_strict_inner_pos G_stage hG hR_sec hR0
        (smul_ne_zero hc₀_pos.ne' hv_ne) (hmem_n c₀ hc₀_l)
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at h
      exact pos_of_mul_pos_right h (mul_nonneg hc₀_pos.le hc₀_pos.le)
    let fv1 := fR + fv; have hfv1 : IsTestSignal fv1 := isTestSignal_add hfR hfv
    let v1 := (isTestSignal_memLp hfv1).toLp fv1
    have hv1_eq : v1 = vR + v_n := (isTestSignal_memLp hfR).toLp_add (isTestSignal_memLp hfv)
    have hv1_ne : v1 ≠ 0 := fun hv10 ↦ by
      have htot : ⟪i_n, v1⟫_ℝ = ⟪i_n, vR⟫_ℝ + ⟪i_n, v_n⟫_ℝ := by rw [hv1_eq, inner_add_right]
      rw [hv10, inner_zero_right] at htot; linarith
    obtain ⟨fi1, hfi1, hi1_ne, i_shunt, hshunt_mem, hi1_eq⟩ :
        ∃ (fi1 : ℝ → ℝ) (hfi1 : IsTestSignal fi1), (isTestSignal_memLp hfi1).toLp fi1 ≠ 0 ∧
          ∃ i_shunt ∈ G_stage (n + 1) v1, (isTestSignal_memLp hfi1).toLp fi1 = i_shunt + i_n := by
      have hip_v1 : 0 ≤ ⟪v1, i_n⟫_ℝ := by rw [real_inner_comm, hv1_eq, inner_add_right]; linarith
      have hv_pos : 0 < ‖v1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv1_ne)
      rcases hG (n + 1) with hS | hS
      · let fg := fv1 + deriv fv1; have hfg := isTestSignal_add hfv1 (isTestSignal_deriv hfv1)
        let i_shunt := (isTestSignal_memLp hfg).toLp fg
        have hm : i_shunt ∈ G_stage (n + 1) v1 :=
          hS ▸ isTestSignal_toLp_mem_rcFilterAdmittanceL2 hfv1
        refine ⟨fg + fi, isTestSignal_add hfg hfi, fun h0 ↦ ?_, i_shunt, hm,
          (isTestSignal_memLp hfg).toLp_add (isTestSignal_memLp hfi)⟩
        have hpos_g : 1 * ‖v1‖ ^ 2 ≤ ⟪v1, i_shunt⟫_ℝ := by
          simpa using isInputStrictlyIncrementallyPositive_rcFilterAdmittanceL2
            (hS ▸ hm) zero_mem_rcFilterAdmittanceL2_zero
        have htot : ⟪v1, i_shunt + i_n⟫_ℝ = ⟪v1, i_shunt⟫_ℝ + ⟪v1, i_n⟫_ℝ := inner_add_right _ _ _
        rw [← (isTestSignal_memLp hfg).toLp_add (isTestSignal_memLp hfi), h0,
          inner_zero_right] at htot; linarith
      · refine ⟨fv1 + fi, isTestSignal_add hfv1 hfi, fun h0 ↦ ?_, v1,
          by rw [hS, mem_unitConductanceL2_iff], (isTestSignal_memLp hfv1).toLp_add _⟩
        have htot : ⟪v1, v1 + i_n⟫_ℝ = ‖v1‖ ^ 2 + ⟪v1, i_n⟫_ℝ := by
          rw [inner_add_right, real_inner_self_eq_norm_sq]
        rw [← (isTestSignal_memLp hfv1).toLp_add (isTestSignal_memLp hfi), h0,
          inner_zero_right] at htot; linarith
    refine ⟨fi1, fv1, hfi1, hfv1, δ', hδ', hi1_ne, hv1_ne, fun c hc ↦ ?_⟩
    have hcl : if sh then 0 < c ∧ c ≤ δ else c = 1 := by
      cases sh <;> [exact hc; exact ⟨hc.1, hc.2.trans (min_le_left _ _)⟩]
    have hcr : if sh then 0 < c ∧ c ≤ δ₁ else c = 1 := by
      cases sh <;> [exact hc; exact ⟨hc.1, hc.2.trans (min_le_right _ _)⟩]
    have hcv1_sum : c • v1 ∈ MonotoneOperator.opAdd R
        (generalLatticeImpedance G_stage R n) (c • i_n) :=
      MonotoneOperator.mem_opAdd_iff.mpr
        ⟨c • vR, hR_c c hcr, c • v_n, hmem_n c hcl, by rw [hv1_eq, smul_add]⟩
    rw [generalLatticeImpedance_succ, latticeStep_def, MonotoneOperator.mem_opInv_iff,
      MonotoneOperator.mem_opAdd_iff]
    exact ⟨c • i_shunt, smul_mem_stage G_stage hG (n + 1) c hshunt_mem,
      c • i_n, MonotoneOperator.mem_opInv_iff.mpr hcv1_sum, by rw [hi1_eq, smul_add]⟩

/-- General dynamic nonzero I/O pair theorem for `generalLatticeImpedance G_stage R n` when `R`
satisfies the `[0, 1]` sector bound, `0 ∈ R 0`, and `R` preserves smooth compactly supported
test signals. -/
theorem exists_nonzero_dynamic_generalLatticeImpedance_of_smooth
    (G_stage : ℕ → L2Signal → Set L2Signal)
    (hG : ∀ k, G_stage k = rcFilterAdmittanceL2 ∨ G_stage k = unitConductanceL2)
    {R : L2Signal → Set L2Signal} (hR_sec : SatisfiesHilbertSectorBound 0 1 R)
    (hR0 : (0 : L2Signal) ∈ R 0)
    (hR_smooth : ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ t : ℝ, t ∉ Set.Icc (5 / 4 : ℝ) (7 / 4) → f t = 0) →
      ∃ (fR : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) fR ∧
        (∀ t : ℝ, t ∉ Set.Icc (5 / 4 : ℝ) (7 / 4) → fR t = 0) ∧
        ∀ (hf : MemLp f 2 halfLineMeasure) (hfR : MemLp fR 2 halfLineMeasure),
          hfR.toLp fR ∈ R (hf.toLp f))
    (n : ℕ) :
    ∃ i v : L2Signal, i ≠ 0 ∧ v ∈ generalLatticeImpedance G_stage R n i ∧ v ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, hi_ne, hv_ne, hmem⟩ :=
    exists_nonzero_dynamic_generalLattice_core G_stage hG hR_sec hR0 false (fun f hf ↦ by
      obtain ⟨fR, hfc, hfs, hm⟩ := hR_smooth f hf.1 hf.2
      exact ⟨fR, ⟨hfc, hfs⟩, 1, one_pos, fun c (hc : c = 1) ↦ by
        subst hc; simpa using hm (isTestSignal_memLp hf) (isTestSignal_memLp ⟨hfc, hfs⟩)⟩) n
  exact ⟨_, _, hi_ne, by simpa using hmem 1 rfl, hv_ne⟩

/-- General dynamic nonzero I/O pair theorem for `generalLatticeImpedance G_stage R n` when `R`
satisfies the `[0, 1]` sector bound, `0 ∈ R 0`, and `R` acts as the identity on signals bounded
pointwise by `1`. -/
theorem exists_nonzero_dynamic_generalLatticeImpedance_of_smallId
    (G_stage : ℕ → L2Signal → Set L2Signal)
    (hG : ∀ k, G_stage k = rcFilterAdmittanceL2 ∨ G_stage k = unitConductanceL2)
    {R : L2Signal → Set L2Signal} (hR_sec : SatisfiesHilbertSectorBound 0 1 R)
    (hR0 : (0 : L2Signal) ∈ R 0)
    (hR_id : ∀ (f : ℝ → ℝ) (hf : MemLp f 2 halfLineMeasure),
      (∀ t : ℝ, |f t| ≤ 1) → hf.toLp f ∈ R (hf.toLp f))
    (n : ℕ) :
    ∃ i v : L2Signal, i ≠ 0 ∧ v ∈ generalLatticeImpedance G_stage R n i ∧ v ≠ 0 := by
  obtain ⟨_, _, _, _, δ, hδ, hi_ne, hv_ne, hmem⟩ :=
    exists_nonzero_dynamic_generalLattice_core G_stage hG hR_sec hR0 true (fun f hf ↦ by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.1.continuous.continuousOn
      let M := max C 1; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      refine ⟨f, hf, 1 / M, div_pos one_pos hM, fun c (hc : 0 < c ∧ c ≤ 1 / M) ↦ ?_⟩
      rw [← (isTestSignal_memLp hf).toLp_const_smul c]
      refine hR_id (c • f) ((isTestSignal_memLp hf).const_smul c) fun t ↦ ?_
      have hbd : |f t| ≤ M := by
        by_cases ht : t ∈ Set.Icc (5 / 4 : ℝ) (7 / 4)
        · exact (hC t ht).trans (le_max_left C 1)
        · rw [hf.2 t ht, abs_zero]; exact le_trans zero_le_one (le_max_right C 1)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc.1]
      calc c * |f t| ≤ (1 / M) * M :=
        mul_le_mul hc.2 hbd (abs_nonneg _) (div_nonneg zero_le_one hM.le)
        _ = 1 := div_mul_cancel₀ 1 hM.ne') n
  exact ⟨_, _, smul_ne_zero hδ.ne' hi_ne, hmem δ ⟨hδ, le_rfl⟩, smul_ne_zero hδ.ne' hv_ne⟩

/-- Dynamic nonzero I/O pair witness for `generalLatticeImpedance G_stage tanhPlusIdResistorL2 n`
for arbitrary RC/linear stage schedules `G_stage`. -/
theorem exists_nonzero_dynamic_generalLatticeImpedance_l2Signal
    (G_stage : ℕ → L2Signal → Set L2Signal)
    (hG : ∀ k, G_stage k = rcFilterAdmittanceL2 ∨ G_stage k = unitConductanceL2) (n : ℕ) :
    ∃ i v : L2Signal, i ≠ 0 ∧
      v ∈ generalLatticeImpedance G_stage tanhPlusIdResistorL2 n i ∧ v ≠ 0 := by
  have hR_sec : SatisfiesHilbertSectorBound 0 1 tanhPlusIdResistorL2 :=
    satisfiesHilbertSectorBound_l2NemytskiiOp zero_le_one fun i₁ i₂ ↦ by
      obtain ⟨h1, h2⟩ := satisfiesScalarSectorBound_tanhPlusIdResistorFun i₁ i₂
      exact ⟨by linarith [sq_nonneg (i₁ - i₂)], h2⟩
  refine exists_nonzero_dynamic_generalLatticeImpedance_of_smooth G_stage hG hR_sec
    zero_mem_tanhPlusIdResistorL2_zero (fun f hfc hfs ↦ ⟨tanhPlusIdResistorFun ∘ f,
      contDiff_tanhPlusIdResistorFun.comp hfc,
      fun t ht ↦ by simp [hfs t ht, tanhPlusIdResistorFun_zero], fun hf hfR ↦ by
        rw [tanhPlusIdResistorL2_def, mem_l2NemytskiiOp_iff]
        filter_upwards [hf.coeFn_toLp, hfR.coeFn_toLp] with t h₁ h₂
        rw [h₁, h₂, Function.comp_apply]⟩) n

/-- Joint intended-domain non-vacuity on `L2Signal` simultaneously realizing `rcFilterAdmittanceL2`,
`unitConductanceL2`, and `tanhPlusIdResistorL2` for all $1 \le r < n$ with nonzero dynamic I/O
pairs. -/
theorem intended_domain_nonvacuity_dynamic_rc_tanh_l2Signal {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    let G_RC := rcFilterAdmittanceL2; let G_lin := unitConductanceL2
    let R := tanhPlusIdResistorL2
    let C_n := latticeImpedance G_RC R n
    let C_hat := capacitorTruncatedLatticeImpedance G_RC G_lin R n r
    OnePoint.infty ∉ MonotoneOperator.srg G_RC ∧
      MonotoneOperator.finiteSRG G_RC ⊆ {z : ℂ | z.re = 1} ∧
      OnePoint.infty ∉ MonotoneOperator.srg G_lin ∧
      MonotoneOperator.finiteSRG G_lin ⊆ {z : ℂ | z.re = 1} ∧
      MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk (1 / 2) 1 ∧
      IsInputStrictlyIncrementallyPositive 1 G_RC ∧
      IsInputStrictlyIncrementallyPositive 1 G_lin ∧ SatisfiesHilbertSectorBound (1 / 2) 1 R ∧
      (0 : L2Signal) ∈ G_RC 0 ∧ (0 : L2Signal) ∈ G_lin 0 ∧ (0 : L2Signal) ∈ R 0 ∧
      MonotoneOperator.finiteSRG C_n ⊆
        srgCrescent (1 + (1 / 2 : ℝ)⁻¹)⁻¹ (latticeSecantGain 1 n) ∧
      MonotoneOperator.finiteSRG C_hat ⊆
        srgCrescent (1 + (1 / 2 : ℝ)⁻¹)⁻¹ (latticeSecantGain 1 n) ∧
      IsOutputStrictlyIncrementallyPositive (latticeSecantGain 1 n) C_n ∧
      IsOutputStrictlyIncrementallyPositive (latticeSecantGain 1 n) C_hat ∧
      zeroInputErrorGain C_n C_hat ≤ incrementalErrorGain C_n C_hat ∧
      incrementalErrorGain C_n C_hat ≤ latticeSecantGain 1 n ∧
      (∀ ⦃i v₀ v_hat₀ : L2Signal⦄, v₀ ∈ C_n i → v_hat₀ ∈ C_hat i →
        ‖v₀ - v_hat₀‖ ≤ latticeSecantGain 1 n * ‖i‖) ∧
      (∃ z ∈ MonotoneOperator.finiteSRG G_RC, z.im ≠ 0) ∧
      (∃ v ∈ R unitPulseL2Signal, v ≠ 0) ∧
      (∃ i v : L2Signal, i ≠ 0 ∧ v ∈ C_n i ∧ v ≠ 0) ∧
      (∃ i v_hat : L2Signal, i ≠ 0 ∧ v_hat ∈ C_hat i ∧ v_hat ≠ 0) ∧
      (0 : L2Signal) ∈ C_n 0 ∧ (0 : L2Signal) ∈ C_hat 0 ∧
      0 < latticeSecantGain 1 n ∧ latticeSecantGain 1 n < 1 := by
  intro G_RC G_lin R C_n C_hat
  have hμ : (0 : ℝ) < 1 / 2 := by norm_num
  have hμlam : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hn : 1 ≤ n := (lt_of_le_of_lt hr hrn).le
  have hR_srg := (srg_subset_realDiamDisk_iff_satisfiesHilbertSectorBound hμ.le hμlam).mpr
    satisfiesHilbertSectorBound_tanhPlusIdResistorL2
  have hb := lattice_truncation_error_gain_bounds_of_sectorBound hμ.le hμlam
    isInputStrictlyIncrementallyPositive_rcFilterAdmittanceL2
    isInputStrictlyIncrementallyPositive_unitConductanceL2
    satisfiesHilbertSectorBound_tanhPlusIdResistorL2
    zero_mem_rcFilterAdmittanceL2_zero zero_mem_unitConductanceL2_zero
    zero_mem_tanhPlusIdResistorL2_zero n r
  refine ⟨infty_notMem_srg_rcFilterAdmittanceL2, finiteSRG_rcFilterAdmittanceL2_subset,
    infty_notMem_srg_unitConductanceL2, finiteSRG_unitConductanceL2_subset, hR_srg,
    isInputStrictlyIncrementallyPositive_rcFilterAdmittanceL2,
    isInputStrictlyIncrementallyPositive_unitConductanceL2,
    satisfiesHilbertSectorBound_tanhPlusIdResistorL2,
    zero_mem_rcFilterAdmittanceL2_zero, zero_mem_unitConductanceL2_zero,
    zero_mem_tanhPlusIdResistorL2_zero,
    finiteSRG_latticeImpedance_subset_srgCrescent hμ hμlam infty_notMem_srg_rcFilterAdmittanceL2
      finiteSRG_rcFilterAdmittanceL2_subset hR_srg hn,
    finiteSRG_capacitorTruncatedLatticeImpedance_subset_srgCrescent hμ hμlam
      infty_notMem_srg_rcFilterAdmittanceL2 finiteSRG_rcFilterAdmittanceL2_subset
      infty_notMem_srg_unitConductanceL2 finiteSRG_unitConductanceL2_subset hR_srg hn r,
    hb.1, hb.2.1, hb.2.2.1.1, hb.2.2.1.2, hb.2.2.2,
    exists_nonReal_mem_finiteSRG_rcFilterAdmittanceL2, exists_nonzero_mem_tanhPlusIdResistorL2,
    exists_nonzero_dynamic_generalLatticeImpedance_l2Signal (fun _ ↦ G_RC) (fun _ ↦ Or.inl rfl) n,
    exists_nonzero_dynamic_generalLatticeImpedance_l2Signal
      (fun k ↦ if k < n - r then G_lin else G_RC)
      (fun k ↦ by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]) n,
    zero_mem_latticeImpedance_zero zero_mem_rcFilterAdmittanceL2_zero
      zero_mem_tanhPlusIdResistorL2_zero n,
    zero_mem_capacitorTruncatedLatticeImpedance_zero zero_mem_rcFilterAdmittanceL2_zero
      zero_mem_unitConductanceL2_zero zero_mem_tanhPlusIdResistorL2_zero n r,
    latticeSecantGain_pos zero_le_one n, latticeSecantGain_lt_one zero_le_one hn⟩

end Papers.arxiv_2204_01434
