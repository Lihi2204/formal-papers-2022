module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaffey, Alberto Padoan, "Circuit
   Model Reduction with Scaled Relative Graphs", arXiv:2204.01434 (v1),
   https://arxiv.org/abs/2204.01434. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01434.L2CircuitRealization

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Section VI Examples: Saturation, Ideal Diode, Time-Varying Resistor, Port Element, and Admittance

Formalization on `L2Signal = MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ici 0))` of all Section VI
examples (`paper.tex:344-346, 734-738`) of Thomas Chaffey and Alberto Padoan, *"Circuit Model
Reduction with Scaled Relative Graphs"* (`arXiv:2204.01434v1`), under standard Lean axioms:

1. **Unit ideal saturation (`paper.tex:735`)**: non-differentiable, non-invertible characteristic
   `unitSatFun`, Nemytskii relation `unitSatResistorL2`, functional lifting `unitSatFunL2`
   (`unitSatResistorL2_eq_ofFun`, `not_injective_unitSatResistorL2`,
   `infty_mem_srg_opInv_unitSatResistorL2`, `not_differentiableAt_unitSatFunL2`), `[0, 1]` sector
   bound, lattice truncation bounds (`lattice_truncation_error_gain_bounds_unitSat_l2Signal`), and
   nonzero dynamic I/O pairs (`exists_nonzero_dynamic_unitSat_l2Signal`).
2. **Ideal diode (`paper.tex:736`)**: multi-valued relation `idealDiodeL2` with `infty ∈ srg`
   (`not_isAtMostSingleValued_idealDiodeL2`), Proposition 1 regularity preservation
   (`isIncrementallyPositive_latticeImpedance_idealDiode_l2Signal`), nonzero dynamic I/O pairs
   (`exists_nonzero_dynamic_idealDiode_l2Signal`), and parallel-regularized
   `diodeParallelResistorL2` with full effective domain
   (`effectiveDomain_diodeParallelResistorL2_eq_univ`) and truncation bounds
   (`lattice_truncation_error_gain_bounds_diodeParallel_l2Signal`).
3. **Time-varying sector-bounded resistor (`paper.tex:736`)**: `timeVaryingResistorL2` via
   `l2TimeVaryingOp` in sector `[1/2, 1]`, causal time-delay non-invariance
   (`not_timeInvariant_timeVaryingResistorL2`), lattice truncation bounds, and nonzero dynamic I/O
   (`exists_nonzero_dynamic_timeVarying_l2Signal`).
4. **Linear or nonlinear port-closest element (`paper.tex:736`)**: coercive `[1, 2]` admittance
   `tanhPlusIdAdmittanceL2`, lattice truncation bounds
   (`nonlinearPort_lattice_truncation_error_gain_bounds_l2Signal`), nonzero dynamic I/O
   (`exists_nonzero_dynamic_nonlinearPort_l2Signal`), and Figure 3 series/parallel strict positivity
   and dynamic non-vacuity (`port_closest_linear_and_nonlinear_series_l2Signal`).
5. **$v$-$i$ admittance realization (`paper.tex:344-346, 737-738`)**: full and capacitor-truncated
   RC+tanh lattice admittances (`admittance_nonvacuity_dynamic_rc_tanh_l2Signal`,
   `truncated_admittance_nonvacuity_dynamic_rc_tanh_l2Signal`).

## Source correspondence
- Section VI (`paper.tex:734-738`) and Section III-C (`paper.tex:344-346`) of `arXiv:2204.01434v1`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2204_01434

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

private lemma zero_ae_halfLine : ∀ᵐ t ∂halfLineMeasure, ((0 : L2Signal) t) = 0 := by
  filter_upwards [Lp.coeFn_zero ℝ 2 halfLineMeasure] with t ht
  rw [ht, Pi.zero_apply]

private lemma unitPulseL2Signal_ae :
    (unitPulseL2Signal : ℝ → ℝ) =ᵐ[halfLineMeasure]
      (Set.Ico (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ) := by
  rw [unitPulseL2Signal_def]; exact indicatorConstLp_coeFn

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

/-! ### 1. Non-Differentiable, Non-Invertible Unit Ideal Saturation (`paper.tex:735`) -/

/-- Unit ideal saturation characteristic $\mathrm{sat}(i) = \max(-1, \min(1, i))$. -/
def unitSatFun (x : ℝ) : ℝ := max (-1) (min 1 x)
/-- Definitional expansion of `unitSatFun`. -/
theorem unitSatFun_def (x : ℝ) : unitSatFun x = max (-1) (min 1 x) := rfl
/-- At $x = 0$, `unitSatFun 0 = 0`. -/
@[simp] theorem unitSatFun_zero : unitSatFun 0 = 0 := by norm_num [unitSatFun_def]
/-- On $[-1, 1]$, `unitSatFun x = x`. -/
theorem unitSatFun_eq_self_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : unitSatFun x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [unitSatFun_def, min_eq_right h2, max_eq_right h1]
/-- `unitSatFun` is not injective (non-invertible), since $\mathrm{sat}(1) = \mathrm{sat}(2) = 1$.
-/
theorem not_injective_unitSatFun : ¬ Function.Injective unitSatFun := fun hinj ↦ by
  have h12 : (1 : ℝ) = 2 := hinj (by norm_num [unitSatFun_def])
  norm_num at h12
/-- `unitSatFun` is not differentiable at $x = 1$. -/
theorem not_differentiableAt_unitSatFun_one : ¬ DifferentiableAt ℝ unitSatFun 1 := by
  intro hd
  have hda := hd.hasDerivAt
  have hright : HasDerivWithinAt unitSatFun 0 (Set.Ici (1 : ℝ)) 1 :=
    (hasDerivWithinAt_const 1 _ 1).congr
      (fun x hx ↦ by rw [unitSatFun_def, min_eq_left hx, max_eq_right (by norm_num)])
      (by norm_num [unitSatFun_def])
  have hleft : HasDerivWithinAt unitSatFun 1 (Set.Icc (0 : ℝ) 1) 1 :=
    (hasDerivWithinAt_id 1 _).congr
      (fun x hx ↦ by
        rw [unitSatFun_def, min_eq_right hx.2, max_eq_right (by linarith [hx.1]), id_eq])
      (by norm_num [unitSatFun_def])
  have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 1 :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩
  have hd0 : deriv unitSatFun 1 = 0 := by
    rw [← (hda.hasDerivWithinAt (s := Set.Ici 1)).derivWithin (uniqueDiffWithinAt_Ici 1),
      hright.derivWithin (uniqueDiffWithinAt_Ici 1)]
  have hd1 : deriv unitSatFun 1 = 1 := by
    rw [← (hda.hasDerivWithinAt (s := Set.Icc 0 1)).derivWithin hu, hleft.derivWithin hu]
  linarith
/-- `unitSatFun` satisfies the scalar incremental sector bound $[0, 1]$ (with $\mu = 0$). -/
theorem satisfiesScalarSectorBound_unitSatFun : SatisfiesScalarSectorBound 0 1 unitSatFun := by
  intro x y
  wlog hxy : y ≤ x generalizing x y
  · have h := this y x (le_of_not_ge hxy)
    have hmul : (x - y) * (unitSatFun x - unitSatFun y) =
        (y - x) * (unitSatFun y - unitSatFun x) := by ring
    constructor <;> linarith [show (x - y) ^ 2 = (y - x) ^ 2 by ring, hmul]
  have hmono : unitSatFun y ≤ unitSatFun x := max_le_max_left (-1) (min_le_min_left 1 hxy)
  have hlip : unitSatFun x - unitSatFun y ≤ x - y := by
    dsimp only [unitSatFun]
    have hmin : min 1 x - min 1 y ≤ x - y := by
      rcases le_total 1 y with hy | hy <;> rcases le_total 1 x with hx | hx <;>
        [rw [min_eq_left hx, min_eq_left hy]; rw [min_eq_right hx, min_eq_left hy];
          rw [min_eq_left hx, min_eq_right hy]; rw [min_eq_right hx, min_eq_right hy]] <;>
        linarith
    rcases le_total (-1) (min 1 y) with hy | hy <;> rcases le_total (-1) (min 1 x) with hx | hx
    · rw [max_eq_right hx, max_eq_right hy]; exact hmin
    · rw [max_eq_left hx, max_eq_right hy]; linarith
    · have hy_le : y ≤ -1 := by
        rcases le_total 1 y with h | h <;>
          [rw [min_eq_left h] at hy; rw [min_eq_right h] at hy] <;> linarith
      rw [max_eq_right hx, max_eq_left hy]; linarith [min_le_right 1 x]
    · rw [max_eq_left hx, max_eq_left hy]; linarith
  have hdx : 0 ≤ x - y := sub_nonneg.mpr hxy
  exact ⟨by rw [zero_mul]; exact mul_nonneg hdx (sub_nonneg.mpr hmono),
    by nlinarith [mul_le_mul_of_nonneg_left hlip hdx]⟩
/-- Nemytskii lifting of `unitSatFun` to `L2Signal`. -/
noncomputable def unitSatResistorL2 : L2Signal → Set L2Signal := l2NemytskiiOp unitSatFun
/-- Definitional expansion of `unitSatResistorL2`. -/
theorem unitSatResistorL2_def : unitSatResistorL2 = l2NemytskiiOp unitSatFun := rfl
/-- `unitSatResistorL2` satisfies `SatisfiesHilbertSectorBound 0 1` on `L2Signal`. -/
theorem satisfiesHilbertSectorBound_unitSatResistorL2 :
    SatisfiesHilbertSectorBound 0 1 unitSatResistorL2 :=
  satisfiesHilbertSectorBound_l2NemytskiiOp zero_le_one satisfiesScalarSectorBound_unitSatFun
/-- `unitSatResistorL2` has full effective domain `Set.univ` on `L2Signal`. -/
theorem effectiveDomain_unitSatResistorL2_eq_univ :
    MonotoneOperator.effectiveDomain unitSatResistorL2 = Set.univ :=
  effectiveDomain_l2NemytskiiOp_eq_univ (L := 1) unitSatFun_zero fun x y ↦ by
    simpa only [one_mul] using
      lipschitz_of_satisfiesScalarSectorBound le_rfl zero_le_one
        satisfiesScalarSectorBound_unitSatFun x y
/-- At zero current, `(0 : L2Signal) ∈ unitSatResistorL2 0`. -/
theorem zero_mem_unitSatResistorL2_zero : (0 : L2Signal) ∈ unitSatResistorL2 0 :=
  zero_mem_l2NemytskiiOp_zero unitSatFun_zero
/-- Dynamic nonzero I/O pair witness for `generalLatticeImpedance G_stage unitSatResistorL2 n`
for arbitrary RC/linear stage schedules `G_stage`. -/
theorem exists_nonzero_dynamic_unitSat_l2Signal
    (G_stage : ℕ → L2Signal → Set L2Signal)
    (hG : ∀ k, G_stage k = rcFilterAdmittanceL2 ∨ G_stage k = unitConductanceL2) (n : ℕ) :
    ∃ i v : L2Signal, i ≠ 0 ∧ v ∈ generalLatticeImpedance G_stage unitSatResistorL2 n i ∧ v ≠ 0 :=
  exists_nonzero_dynamic_generalLatticeImpedance_of_smallId G_stage hG
    satisfiesHilbertSectorBound_unitSatResistorL2 zero_mem_unitSatResistorL2_zero
    (fun f hf hbd ↦ by
      rw [unitSatResistorL2_def, mem_l2NemytskiiOp_iff]
      filter_upwards [hf.coeFn_toLp] with t ht
      rw [ht, unitSatFun_eq_self_of_abs_le_one (hbd t)]) n

/-- Shorthand predicate capturing the lattice truncation error-gain and output-strict incremental
positivity bounds for resistor `R` with dynamic RC filter `rcFilterAdmittanceL2`. -/
abbrev UnitLatticeTruncationBounds (R : L2Signal → Set L2Signal) (n r : ℕ) : Prop :=
  let C_n := latticeImpedance rcFilterAdmittanceL2 R n
  let C_hat := capacitorTruncatedLatticeImpedance rcFilterAdmittanceL2 unitConductanceL2 R n r
  IsOutputStrictlyIncrementallyPositive (latticeSecantGain 1 n) C_n ∧
    IsOutputStrictlyIncrementallyPositive (latticeSecantGain 1 n) C_hat ∧
    (zeroInputErrorGain C_n C_hat ≤ incrementalErrorGain C_n C_hat ∧
      incrementalErrorGain C_n C_hat ≤ latticeSecantGain 1 n) ∧
    ∀ ⦃i v₀ v_hat₀ : L2Signal⦄, v₀ ∈ C_n i → v_hat₀ ∈ C_hat i →
      ‖v₀ - v_hat₀‖ ≤ latticeSecantGain 1 n * ‖i‖

/-- The lattice truncation error bounds apply to the non-differentiable, non-invertible resistor
`unitSatResistorL2` ($\mu = 0, \lambda = 1$) with dynamic RC filter `rcFilterAdmittanceL2`. -/
theorem lattice_truncation_error_gain_bounds_unitSat_l2Signal (n r : ℕ) :
    UnitLatticeTruncationBounds unitSatResistorL2 n r :=
  lattice_truncation_error_gain_bounds_of_sectorBound le_rfl zero_le_one
    isInputStrictlyIncrementallyPositive_rcFilterAdmittanceL2
    isInputStrictlyIncrementallyPositive_unitConductanceL2
    satisfiesHilbertSectorBound_unitSatResistorL2
    zero_mem_rcFilterAdmittanceL2_zero zero_mem_unitConductanceL2_zero
    zero_mem_unitSatResistorL2_zero n r

private lemma unitSatFun_abs_le (x : ℝ) : |unitSatFun x| ≤ |x| := by
  rw [unitSatFun_def]
  rcases le_total x 0 with hx | hx
  · rw [min_eq_right (hx.trans zero_le_one), abs_of_nonpos hx,
      abs_of_nonpos (max_le (by norm_num) hx)]
    exact neg_le_neg (le_max_right (-1) x)
  · have hmin : 0 ≤ min 1 x := le_min zero_le_one hx
    rw [max_eq_right (le_trans (by norm_num) hmin), abs_of_nonneg hmin, abs_of_nonneg hx]
    exact min_le_right 1 x

/-- For any `u : L2Signal`, the saturated signal `t ↦ unitSatFun (u t)` lies in `L2Signal`. -/
theorem unitSatFun_memLp (u : L2Signal) :
    MemLp (fun t ↦ unitSatFun (u t)) 2 halfLineMeasure :=
  (Lp.memLp u).mono
    ((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u))
    (Filter.Eventually.of_forall fun t ↦ by
      simpa only [Real.norm_eq_abs] using unitSatFun_abs_le (u t))

/-- Functional `L2Signal` lifting of the unit ideal saturation characteristic `unitSatFun`. -/
noncomputable def unitSatFunL2 (u : L2Signal) : L2Signal :=
  (unitSatFun_memLp u).toLp (fun t ↦ unitSatFun (u t))
/-- Definitional expansion of `unitSatFunL2`. -/
theorem unitSatFunL2_def (u : L2Signal) :
    unitSatFunL2 u = (unitSatFun_memLp u).toLp (fun t ↦ unitSatFun (u t)) := rfl
/-- Almost-everywhere pointwise characterization of `unitSatFunL2 u`. -/
theorem unitSatFunL2_ae (u : L2Signal) :
    (unitSatFunL2 u : ℝ → ℝ) =ᵐ[halfLineMeasure] fun t ↦ unitSatFun (u t) :=
  (unitSatFun_memLp u).coeFn_toLp
/-- At zero signal, `unitSatFunL2 0 = 0`. -/
@[simp] theorem unitSatFunL2_zero : unitSatFunL2 0 = 0 := by
  refine Lp.ext ?_
  filter_upwards [unitSatFunL2_ae 0, zero_ae_halfLine] with t ht h0
  rw [ht, h0, unitSatFun_zero]
/-- The relation `unitSatResistorL2` coincides with `MonotoneOperator.ofFun unitSatFunL2`. -/
theorem unitSatResistorL2_eq_ofFun :
    unitSatResistorL2 = MonotoneOperator.ofFun unitSatFunL2 := by
  funext u; ext v
  rw [unitSatResistorL2_def, mem_l2NemytskiiOp_iff, MonotoneOperator.mem_ofFun_iff]
  exact ⟨fun h ↦ Lp.ext (h.symm.trans (unitSatFunL2_ae u).symm),
    fun h ↦ (unitSatFunL2_ae u).symm.trans (by rw [h])⟩

private lemma unitSatFunL2_smul_unitPulse (c : ℝ) :
    unitSatFunL2 (c • unitPulseL2Signal) = unitSatFun c • unitPulseL2Signal := by
  refine Lp.ext ?_
  filter_upwards [unitSatFunL2_ae (c • unitPulseL2Signal), Lp.coeFn_smul c unitPulseL2Signal,
    Lp.coeFn_smul (unitSatFun c) unitPulseL2Signal, unitPulseL2Signal_ae] with
    t hsat hsm1 hsm2 hind
  rw [hsat, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hind]
  by_cases ht : t ∈ Set.Ico (0 : ℝ) 1 <;> simp [ht]

/-- `unitSatResistorL2` is not injective (non-invertible) on `L2Signal`: both
`unitPulseL2Signal` and `(2 : ℝ) • unitPulseL2Signal` produce voltage `unitPulseL2Signal`. -/
theorem not_injective_unitSatResistorL2 :
    ∃ i₁ i₂ v : L2Signal, i₁ ≠ i₂ ∧ v ∈ unitSatResistorL2 i₁ ∧ v ∈ unitSatResistorL2 i₂ := by
  refine ⟨unitPulseL2Signal, (2 : ℝ) • unitPulseL2Signal, unitPulseL2Signal, fun h ↦ ?_, ?_, ?_⟩
  · have hn := congr_arg norm h
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitPulseL2Signal] at hn; norm_num at hn
  · rw [unitSatResistorL2_eq_ofFun, MonotoneOperator.mem_ofFun_iff]
    have h1 := unitSatFunL2_smul_unitPulse 1
    rw [one_smul, show unitSatFun 1 = 1 by norm_num [unitSatFun_def], one_smul] at h1
    exact h1.symm
  · rw [unitSatResistorL2_eq_ofFun, MonotoneOperator.mem_ofFun_iff, unitSatFunL2_smul_unitPulse,
      show unitSatFun 2 = 1 by norm_num [unitSatFun_def], one_smul]

/-- Because `unitSatResistorL2` is non-injective, its relational inverse is multi-valued at
`unitPulseL2Signal`, placing `OnePoint.infty` in `MonotoneOperator.srg (opInv unitSatResistorL2)`.
-/
theorem infty_mem_srg_opInv_unitSatResistorL2 :
    OnePoint.infty ∈ MonotoneOperator.srg (MonotoneOperator.opInv unitSatResistorL2) := by
  rw [MonotoneOperator.infty_mem_srg_iff, MonotoneOperator.isAtMostSingleValued_iff]
  push Not
  obtain ⟨i₁, i₂, v, hne, hv₁, hv₂⟩ := not_injective_unitSatResistorL2
  exact ⟨v, i₁, MonotoneOperator.mem_opInv_iff.mpr hv₁,
    i₂, MonotoneOperator.mem_opInv_iff.mpr hv₂, hne⟩

/-- `unitSatFunL2` is not Fréchet differentiable at `unitPulseL2Signal`: along the ray
`s ↦ (1 + s) • unitPulseL2Signal`, the right directional derivative is `0` whereas the left
directional derivative is `unitPulseL2Signal ≠ 0`. -/
theorem not_differentiableAt_unitSatFunL2 :
    ¬ DifferentiableAt ℝ unitSatFunL2 unitPulseL2Signal := fun hd ↦ by
  let γ : ℝ → L2Signal := fun s ↦ unitPulseL2Signal + s • unitPulseL2Signal
  have hγ_eq : ∀ s : ℝ, γ s = (1 + s) • unitPulseL2Signal := fun s ↦ by
    dsimp only [γ]; rw [add_smul, one_smul]
  have hγ0 : γ 0 = unitPulseL2Signal := by simp [γ]
  have hγ_deriv : HasDerivAt γ unitPulseL2Signal 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const unitPulseL2Signal).const_add unitPulseL2Signal
    rwa [one_smul] at h
  have hcomp : HasDerivAt (unitSatFunL2 ∘ γ)
      ((fderiv ℝ unitSatFunL2 unitPulseL2Signal) unitPulseL2Signal) 0 := by
    have h := (hγ0.symm ▸ hd).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv; rwa [hγ0] at h
  have hsat1 : unitSatFunL2 (γ 0) = unitPulseL2Signal := by
    rw [hγ0]; have h1 := unitSatFunL2_smul_unitPulse 1
    rwa [one_smul, show unitSatFun 1 = 1 by norm_num [unitSatFun_def], one_smul] at h1
  have hright : HasDerivWithinAt (unitSatFunL2 ∘ γ) 0 (Set.Ici (0 : ℝ)) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) unitPulseL2Signal).congr
      (fun s hs ↦ by
        rw [Function.comp_apply, hγ_eq s, unitSatFunL2_smul_unitPulse, unitSatFun_def,
          min_eq_left (by linarith [Set.mem_Ici.mp hs]), max_eq_right (by norm_num), one_smul])
      (by rw [Function.comp_apply, hsat1])
  have hleft : HasDerivWithinAt (unitSatFunL2 ∘ γ) unitPulseL2Signal (Set.Icc (-1 : ℝ) 0) 0 :=
    hγ_deriv.hasDerivWithinAt.congr
      (fun s hs ↦ by
        rw [Function.comp_apply, hγ_eq s, unitSatFunL2_smul_unitPulse,
          unitSatFun_eq_self_of_abs_le_one (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩),
          ← hγ_eq s])
      (by rw [Function.comp_apply, hsat1, hγ0])
  have hu := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) 0 ⟨by norm_num, le_rfl⟩
  have hd0 : (fderiv ℝ unitSatFunL2 unitPulseL2Signal) unitPulseL2Signal = 0 := by
    rw [← (hcomp.hasDerivWithinAt (s := Set.Ici 0)).derivWithin (uniqueDiffWithinAt_Ici 0),
      hright.derivWithin (uniqueDiffWithinAt_Ici 0)]
  have hd1 : (fderiv ℝ unitSatFunL2 unitPulseL2Signal) unitPulseL2Signal = unitPulseL2Signal := by
    rw [← (hcomp.hasDerivWithinAt (s := Set.Icc (-1) 0)).derivWithin hu, hleft.derivWithin hu]
  exact unitPulseL2Signal_ne_zero (hd1.symm.trans hd0)

/-! ### 2. Multi-Valued Ideal Diode Relation (`paper.tex:736`) -/

/-- Ideal diode current-to-voltage relation on `L2Signal`: $v \in D(i)$ iff $i(t) \ge 0$,
$v(t) \le 0$, and $i(t) v(t) = 0$ almost everywhere on $[0, \infty)$. -/
def idealDiodeL2 (i : L2Signal) : Set L2Signal :=
  {v : L2Signal | (∀ᵐ t ∂halfLineMeasure, 0 ≤ i t) ∧
    (∀ᵐ t ∂halfLineMeasure, v t ≤ 0) ∧ (∀ᵐ t ∂halfLineMeasure, i t * v t = 0)}
/-- Definitional expansion of `idealDiodeL2`. -/
theorem idealDiodeL2_def (i : L2Signal) : idealDiodeL2 i =
    {v : L2Signal | (∀ᵐ t ∂halfLineMeasure, 0 ≤ i t) ∧
      (∀ᵐ t ∂halfLineMeasure, v t ≤ 0) ∧ (∀ᵐ t ∂halfLineMeasure, i t * v t = 0)} := rfl
/-- Membership characterization for `idealDiodeL2`. -/
@[simp, grind =] theorem mem_idealDiodeL2_iff {i v : L2Signal} :
    v ∈ idealDiodeL2 i ↔ (∀ᵐ t ∂halfLineMeasure, 0 ≤ i t) ∧
      (∀ᵐ t ∂halfLineMeasure, v t ≤ 0) ∧ (∀ᵐ t ∂halfLineMeasure, i t * v t = 0) := Iff.rfl

/-- Zero voltage belongs to `idealDiodeL2 0`. -/
theorem zero_mem_idealDiodeL2_zero : (0 : L2Signal) ∈ idealDiodeL2 0 :=
  ⟨zero_ae_halfLine.mono fun _ h ↦ h.ge, zero_ae_halfLine.mono fun _ h ↦ h.le,
    zero_ae_halfLine.mono fun _ h ↦ by rw [h, zero_mul]⟩

private lemma neg_unitPulse_mem_idealDiodeL2_zero : -unitPulseL2Signal ∈ idealDiodeL2 0 := by
  refine ⟨zero_ae_halfLine.mono fun _ h ↦ h.ge, ?_, zero_ae_halfLine.mono fun _ h ↦ by
      rw [h, zero_mul]⟩
  filter_upwards [Lp.coeFn_neg unitPulseL2Signal, unitPulseL2Signal_ae] with t htneg htind
  rw [htneg, Pi.neg_apply, htind]
  by_cases ht : t ∈ Set.Ico (0 : ℝ) 1 <;> [rw [Set.indicator_of_mem ht];
    rw [Set.indicator_of_notMem ht]] <;> norm_num

private lemma zero_mem_idealDiodeL2_unitPulse :
    (0 : L2Signal) ∈ idealDiodeL2 unitPulseL2Signal := by
  refine ⟨unitPulseL2Signal_ae.mono fun t ht ↦ ?_, zero_ae_halfLine.mono fun _ h ↦ h.le,
    zero_ae_halfLine.mono fun _ h ↦ by rw [h, mul_zero]⟩
  rw [ht]; by_cases h : t ∈ Set.Ico (0 : ℝ) 1
  · rw [Set.indicator_of_mem h]; exact zero_le_one
  · rw [Set.indicator_of_notMem h]

/-- `idealDiodeL2` is multi-valued (not a function), since both `0` and `-unitPulseL2Signal` belong
to `idealDiodeL2 0`. -/
theorem not_isAtMostSingleValued_idealDiodeL2 :
    ¬ MonotoneOperator.IsAtMostSingleValued idealDiodeL2 := fun h ↦ by
  have heq : (0 : L2Signal) = -unitPulseL2Signal :=
    (MonotoneOperator.isAtMostSingleValued_iff.mp h) 0
      zero_mem_idealDiodeL2_zero neg_unitPulse_mem_idealDiodeL2_zero
  exact unitPulseL2Signal_ne_zero (neg_eq_zero.mp heq.symm)

/-- Because `idealDiodeL2` is multi-valued at `0`, `OnePoint.infty ∈ MonotoneOperator.srg
idealDiodeL2`. -/
theorem infty_mem_srg_idealDiodeL2 : OnePoint.infty ∈ MonotoneOperator.srg idealDiodeL2 := by
  rw [MonotoneOperator.infty_mem_srg_iff]
  exact not_isAtMostSingleValued_idealDiodeL2

/-- `idealDiodeL2` is incrementally positive (monotone) on `L2Signal`. -/
theorem isIncrementallyPositive_idealDiodeL2 : IsIncrementallyPositive idealDiodeL2 := by
  rintro i₁ i₂ v₁ v₂ ⟨hi₁, hv₁, hiv₁⟩ ⟨hi₂, hv₂, hiv₂⟩
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_nonneg_of_ae ?_
  filter_upwards [Lp.coeFn_sub i₁ i₂, Lp.coeFn_sub v₁ v₂, hi₁, hv₁, hiv₁, hi₂, hv₂, hiv₂] with
    t hdi hdv h1i h1v h1iv h2i h2v h2iv
  rw [hdi, hdv, Pi.sub_apply, Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have h1 : 0 ≤ -(i₁ t * v₂ t) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h1i h2v)
  have h2 : 0 ≤ -(i₂ t * v₁ t) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h2i h1v)
  rw [Pi.zero_apply]
  linarith [show (i₁ t - i₂ t) * (v₁ t - v₂ t) = -(i₁ t * v₂ t) - i₂ t * v₁ t by
    calc (i₁ t - i₂ t) * (v₁ t - v₂ t)
        = i₁ t * v₁ t - i₁ t * v₂ t - i₂ t * v₁ t + i₂ t * v₂ t := by ring
      _ = -(i₁ t * v₂ t) - i₂ t * v₁ t := by rw [h1iv, h2iv]; ring]

/-- By Proposition 1 regularity preservation, the $n$-unit RC lattice impedance with an ideal
diode `latticeImpedance rcFilterAdmittanceL2 idealDiodeL2 n` is incrementally positive for every
`n`. -/
theorem isIncrementallyPositive_latticeImpedance_idealDiode_l2Signal (n : ℕ) :
    IsIncrementallyPositive (latticeImpedance rcFilterAdmittanceL2 idealDiodeL2 n) := by
  have hG : IsIncrementallyPositive rcFilterAdmittanceL2 :=
    isInputStrictlyIncrementallyPositive_rcFilterAdmittanceL2.isIncrementallyPositive zero_le_one
  induction n with
  | zero => rw [latticeImpedance_zero]; exact hG.opInv
  | succ n ih =>
    rw [latticeImpedance_succ, latticeStep_def]
    exact (hG.opAdd (isIncrementallyPositive_idealDiodeL2.opAdd ih).opInv).opInv

/-- Parallel-regularized diode resistor `(D⁻¹ + G_lin)⁻¹` placing unit conductance in parallel
with the ideal diode. -/
noncomputable def diodeParallelResistorL2 : L2Signal → Set L2Signal :=
  MonotoneOperator.opInv
    (MonotoneOperator.opAdd (MonotoneOperator.opInv idealDiodeL2) unitConductanceL2)
/-- Definitional expansion of `diodeParallelResistorL2`. -/
theorem diodeParallelResistorL2_def : diodeParallelResistorL2 =
    MonotoneOperator.opInv
      (MonotoneOperator.opAdd (MonotoneOperator.opInv idealDiodeL2) unitConductanceL2) := rfl
/-- At zero current, `(0 : L2Signal) ∈ diodeParallelResistorL2 0`. -/
theorem zero_mem_diodeParallelResistorL2_zero : (0 : L2Signal) ∈ diodeParallelResistorL2 0 := by
  rw [diodeParallelResistorL2_def, MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_opAdd_iff]
  exact ⟨0, zero_mem_idealDiodeL2_zero, 0, zero_mem_unitConductanceL2_zero, add_zero 0⟩
/-- The parallel-regularized diode resistor `diodeParallelResistorL2` satisfies
`SatisfiesHilbertSectorBound 0 1` on `L2Signal`. -/
theorem satisfiesHilbertSectorBound_diodeParallelResistorL2 :
    SatisfiesHilbertSectorBound 0 1 diodeParallelResistorL2 := by
  rw [satisfiesHilbertSectorBound_iff_norm_sq_le]
  intro i₁ i₂ v₁ v₂ hv₁ hv₂
  rw [diodeParallelResistorL2_def, MonotoneOperator.mem_opInv_iff,
    MonotoneOperator.mem_opAdd_iff] at hv₁ hv₂
  obtain ⟨j₁, hj₁, k₁, hk₁, hsum₁⟩ := hv₁
  obtain ⟨j₂, hj₂, k₂, hk₂, hsum₂⟩ := hv₂
  rw [mem_unitConductanceL2_iff] at hk₁ hk₂; rw [hk₁] at hsum₁; rw [hk₂] at hsum₂
  have hj_mono : 0 ≤ ⟪v₁ - v₂, j₁ - j₂⟫_ℝ := isIncrementallyPositive_idealDiodeL2.opInv hj₁ hj₂
  have hsum_diff : i₁ - i₂ = (j₁ - j₂) + (v₁ - v₂) := by rw [← hsum₁, ← hsum₂]; abel
  have hid : ⟪i₁ - i₂, v₁ - v₂⟫_ℝ = ⟪j₁ - j₂, v₁ - v₂⟫_ℝ + ‖v₁ - v₂‖ ^ 2 := by
    rw [hsum_diff, inner_add_left, real_inner_self_eq_norm_sq]
  rw [real_inner_comm] at hj_mono
  linarith [zero_mul (1 : ℝ)]

/-- Nonzero I/O pair witness for `diodeParallelResistorL2`: on reverse bias
$v = -\mathrm{pulse}$, `diodeParallelResistorL2` maps `-unitPulseL2Signal` to `-unitPulseL2Signal`
(open diode) and on forward bias $v = 0$ with $i_D = \mathrm{pulse}$ maps `unitPulseL2Signal` to
`0` (conducting diode). -/
theorem exists_nonzero_mem_diodeParallelResistorL2 :
    (-unitPulseL2Signal ∈ diodeParallelResistorL2 (-unitPulseL2Signal) ∧
      -unitPulseL2Signal ≠ 0) ∧
    ((0 : L2Signal) ∈ diodeParallelResistorL2 unitPulseL2Signal) := by
  refine ⟨⟨?_, neg_ne_zero.mpr unitPulseL2Signal_ne_zero⟩, ?_⟩
  · rw [diodeParallelResistorL2_def, MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_opAdd_iff]
    exact ⟨0, MonotoneOperator.mem_opInv_iff.mpr neg_unitPulse_mem_idealDiodeL2_zero,
      -unitPulseL2Signal, by simp, zero_add _⟩
  · rw [diodeParallelResistorL2_def, MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_opAdd_iff]
    exact ⟨unitPulseL2Signal, MonotoneOperator.mem_opInv_iff.mpr zero_mem_idealDiodeL2_unitPulse,
      0, zero_mem_unitConductanceL2_zero, add_zero _⟩

/-- The lattice truncation error bounds apply to the parallel-regularized ideal diode
`diodeParallelResistorL2` ($\mu = 0, \lambda = 1$) with dynamic RC filter `rcFilterAdmittanceL2`.
-/
theorem lattice_truncation_error_gain_bounds_diodeParallel_l2Signal (n r : ℕ) :
    UnitLatticeTruncationBounds diodeParallelResistorL2 n r :=
  lattice_truncation_error_gain_bounds_of_sectorBound le_rfl zero_le_one
    isInputStrictlyIncrementallyPositive_rcFilterAdmittanceL2
    isInputStrictlyIncrementallyPositive_unitConductanceL2
    satisfiesHilbertSectorBound_diodeParallelResistorL2
    zero_mem_rcFilterAdmittanceL2_zero zero_mem_unitConductanceL2_zero
    zero_mem_diodeParallelResistorL2_zero n r

/-- Full effective domain `Set.univ` for the parallel-regularized diode resistor
`diodeParallelResistorL2`, realized via the positive/negative decomposition $j = \max(i, 0)$,
$v = \min(i, 0)$. -/
theorem effectiveDomain_diodeParallelResistorL2_eq_univ :
    MonotoneOperator.effectiveDomain diodeParallelResistorL2 = Set.univ := by
  rw [Set.eq_univ_iff_forall]; intro i
  have hj_mem : MemLp (fun t ↦ max (i t) 0) 2 halfLineMeasure :=
    (Lp.memLp i).mono
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable (Lp.aestronglyMeasurable i))
      (Filter.Eventually.of_forall fun t ↦ by
        simp only [Real.norm_eq_abs]; rcases le_total (i t) 0 with h | h <;> simp [h])
  have hv_mem : MemLp (fun t ↦ min (i t) 0) 2 halfLineMeasure :=
    (Lp.memLp i).mono
      ((continuous_id.min continuous_const).comp_aestronglyMeasurable (Lp.aestronglyMeasurable i))
      (Filter.Eventually.of_forall fun t ↦ by
        simp only [Real.norm_eq_abs]; rcases le_total (i t) 0 with h | h <;> simp [h])
  let j := hj_mem.toLp (fun t ↦ max (i t) 0); let v := hv_mem.toLp (fun t ↦ min (i t) 0)
  refine MonotoneOperator.mem_effectiveDomain_iff.mpr ⟨v, ?_⟩
  rw [diodeParallelResistorL2_def, MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_opAdd_iff]
  refine ⟨j, MonotoneOperator.mem_opInv_iff.mpr ⟨hj_mem.coeFn_toLp.mono fun t ht ↦
      ht ▸ le_max_right (i t) 0, hv_mem.coeFn_toLp.mono fun t ht ↦ ht ▸ min_le_right (i t) 0,
      ?_⟩, v, by simp, ?_⟩
  · filter_upwards [hj_mem.coeFn_toLp, hv_mem.coeFn_toLp] with t hjt hvt
    rw [hjt, hvt]; rcases le_total (i t) 0 with ht | ht <;> simp [ht]
  · refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add j v, hj_mem.coeFn_toLp, hv_mem.coeFn_toLp] with t hadd hjt hvt
    rw [hadd, Pi.add_apply, hjt, hvt, max_add_min, add_zero]

/-- Dynamic nonzero I/O pair witness for `latticeImpedance rcFilterAdmittanceL2 idealDiodeL2 n`
for every `n`: taking $v_0(t) = t e^{-t}$ yields $i_k(t) = (k + 1) e^{-t} \ge 0$ so
$0 \in D(i_k)$ at every diode stage. -/
theorem exists_nonzero_dynamic_idealDiode_l2Signal (n : ℕ) :
    ∃ i v : L2Signal, i ≠ 0 ∧ v ∈ latticeImpedance rcFilterAdmittanceL2 idealDiodeL2 n i ∧
      v ≠ 0 := by
  let v₀ := memLp_expDecayLinearFun.toLp expDecayLinearFun
  let d₀ := memLp_expDecayDerivFun.toLp expDecayDerivFun
  let g₀ := v₀ + d₀
  have hv₀_ne : v₀ ≠ 0 := toLp_ne_zero_of_pos_on_Ioo memLp_expDecayLinearFun zero_le_one
    (by norm_num : (1 : ℝ) < 2) fun _ ht ↦ mul_ne_zero (by linarith [ht.1]) (Real.exp_ne_zero _)
  have hg₀_mem : g₀ ∈ rcFilterAdmittanceL2 v₀ := mem_rcFilterAdmittanceL2_iff.mpr
    ⟨expDecayLinearFun, expDecayDerivFun, memLp_expDecayLinearFun, memLp_expDecayDerivFun,
      expDecayLinearFun_zero, fun t ht ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_expDecayLinearFun x) (SobolevSpace.intervalIntegrable_of_memLp_Ioi
          (SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici ▸ memLp_expDecayDerivFun)
          le_rfl ht)).symm,
      rfl, rfl⟩
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ by
    have hip := inner_rcFilterAdmittanceL2_eq_norm_sq hg₀_mem zero_mem_rcFilterAdmittanceL2_zero
    rw [sub_zero, sub_zero, h0, inner_zero_right] at hip
    exact hv₀_ne (norm_le_zero_iff.mp (by nlinarith [norm_nonneg v₀]))
  have hg₀_ae : (g₀ : ℝ → ℝ) =ᵐ[halfLineMeasure] fun t ↦ Real.exp (-t) := by
    filter_upwards [Lp.coeFn_add v₀ d₀, memLp_expDecayLinearFun.coeFn_toLp,
      memLp_expDecayDerivFun.coeFn_toLp] with t hadd hv hd
    rw [hadd, Pi.add_apply, hv, hd, expDecayLinearFun_def, expDecayDerivFun_def]; ring
  have hdiode : ∀ c : ℝ, 0 ≤ c → (0 : L2Signal) ∈ idealDiodeL2 (c • g₀) := fun c hc ↦
    ⟨by filter_upwards [Lp.coeFn_smul c g₀, hg₀_ae] with t hsm hg
        rw [hsm, Pi.smul_apply, smul_eq_mul, hg]; exact mul_nonneg hc (Real.exp_pos (-t)).le,
      zero_ae_halfLine.mono fun _ h ↦ h.le, zero_ae_halfLine.mono fun _ h ↦ by rw [h, mul_zero]⟩
  have hlat : ∀ k : ℕ,
      v₀ ∈ latticeImpedance rcFilterAdmittanceL2 idealDiodeL2 k (((k : ℝ) + 1) • g₀) := by
    intro k; induction k with
    | zero => rw [latticeImpedance_zero, MonotoneOperator.mem_opInv_iff]; simpa using hg₀_mem
    | succ k ih =>
      rw [latticeImpedance_succ, latticeStep_def, MonotoneOperator.mem_opInv_iff,
        MonotoneOperator.mem_opAdd_iff]
      refine ⟨g₀, hg₀_mem, ((k : ℝ) + 1) • g₀, MonotoneOperator.mem_opInv_iff.mpr
        (MonotoneOperator.mem_opAdd_iff.mpr ⟨0, hdiode ((k : ℝ) + 1) (by positivity), v₀, ih,
          zero_add v₀⟩), ?_⟩
      conv_lhs => arg 1; rw [← one_smul ℝ g₀]
      rw [← add_smul, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)]
  exact ⟨((n : ℝ) + 1) • g₀, v₀, smul_ne_zero (by positivity) hg₀_ne, hlat n, hv₀_ne⟩

/-! ### 3. Time-Varying Sector-Bounded Nonlinear Resistor (`paper.tex:736`) -/

/-- Pointwise time-varying Nemytskii operator lifting `r : ℝ → ℝ → ℝ` to a relation on
`L2Signal`. -/
noncomputable def l2TimeVaryingOp (r : ℝ → ℝ → ℝ) (u : L2Signal) : Set L2Signal :=
  {y : L2Signal | (fun t ↦ r t (u t)) =ᵐ[halfLineMeasure] y}
/-- Definitional expansion of `l2TimeVaryingOp`. -/
theorem l2TimeVaryingOp_def (r : ℝ → ℝ → ℝ) (u : L2Signal) :
    l2TimeVaryingOp r u = {y : L2Signal | (fun t ↦ r t (u t)) =ᵐ[halfLineMeasure] y} := rfl
/-- Membership characterization for `l2TimeVaryingOp`. -/
@[simp, grind =] theorem mem_l2TimeVaryingOp_iff {r : ℝ → ℝ → ℝ} {u y : L2Signal} :
    y ∈ l2TimeVaryingOp r u ↔ (fun t ↦ r t (u t)) =ᵐ[halfLineMeasure] y := Iff.rfl

/-- Concrete time-varying resistor characteristic $r(t, i) = (3/4 + \cos(t)/4)\, i$ with uniform
instantaneous sector $[1/2, 1]$. -/
noncomputable def timeVaryingResistorFun (t x : ℝ) : ℝ := (3 / 4 + Real.cos t / 4) * x
/-- Definitional expansion of `timeVaryingResistorFun`. -/
theorem timeVaryingResistorFun_def (t x : ℝ) :
    timeVaryingResistorFun t x = (3 / 4 + Real.cos t / 4) * x := rfl
/-- Time-varying sector-bounded nonlinear resistor `timeVaryingResistorL2` on `L2Signal`. -/
noncomputable def timeVaryingResistorL2 : L2Signal → Set L2Signal :=
  l2TimeVaryingOp timeVaryingResistorFun
/-- Definitional expansion of `timeVaryingResistorL2`. -/
theorem timeVaryingResistorL2_def :
    timeVaryingResistorL2 = l2TimeVaryingOp timeVaryingResistorFun := rfl
/-- At zero current, `(0 : L2Signal) ∈ timeVaryingResistorL2 0`. -/
theorem zero_mem_timeVaryingResistorL2_zero : (0 : L2Signal) ∈ timeVaryingResistorL2 0 := by
  rw [timeVaryingResistorL2_def, mem_l2TimeVaryingOp_iff]
  filter_upwards [zero_ae_halfLine] with t ht
  rw [ht, timeVaryingResistorFun_def, mul_zero]
/-- `timeVaryingResistorL2` satisfies `SatisfiesHilbertSectorBound (1 / 2) 1` on `L2Signal`. -/
theorem satisfiesHilbertSectorBound_timeVaryingResistorL2 :
    SatisfiesHilbertSectorBound (1 / 2) 1 timeVaryingResistorL2 := by
  intro u₁ u₂ y₁ y₂ hy₁ hy₂
  rw [timeVaryingResistorL2_def, mem_l2TimeVaryingOp_iff] at hy₁ hy₂
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_nonneg_of_ae ?_
  filter_upwards [Lp.coeFn_sub y₁ y₂, Lp.coeFn_sub u₁ u₂,
    Lp.coeFn_sub (y₁ - y₂) ((1 / 2 : ℝ) • (u₁ - u₂)),
    Lp.coeFn_sub ((1 : ℝ) • (u₁ - u₂)) (y₁ - y₂),
    Lp.coeFn_smul (1 / 2 : ℝ) (u₁ - u₂), Lp.coeFn_smul (1 : ℝ) (u₁ - u₂), hy₁, hy₂] with
    t hdy hdu hleft hright hsm1 hsm2 hr1 hr2
  rw [hleft, hright, Pi.sub_apply, Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
    hdy, hdu, Pi.sub_apply, Pi.sub_apply, ← hr1, ← hr2]
  dsimp only [timeVaryingResistorFun]
  have hcos1 := Real.cos_le_one t; have hcos2 := Real.neg_one_le_cos t
  rw [show ⟪(3 / 4 + Real.cos t / 4) * u₁ t - (3 / 4 + Real.cos t / 4) * u₂ t -
        (1 / 2 : ℝ) • (u₁ t - u₂ t),
      (1 : ℝ) • (u₁ t - u₂ t) -
        ((3 / 4 + Real.cos t / 4) * u₁ t - (3 / 4 + Real.cos t / 4) * u₂ t)⟫_ℝ =
      ((3 / 4 + Real.cos t / 4 - 1 / 2) * (1 - (3 / 4 + Real.cos t / 4))) *
        (u₁ t - u₂ t) ^ 2 by
    rw [RCLike.inner_apply, conj_trivial]; simp only [smul_eq_mul]; ring]
  exact mul_nonneg (by nlinarith) (sq_nonneg _)
/-- `timeVaryingResistorL2` has full effective domain `Set.univ` on `L2Signal`. -/
theorem effectiveDomain_timeVaryingResistorL2_eq_univ :
    MonotoneOperator.effectiveDomain timeVaryingResistorL2 = Set.univ := by
  rw [Set.eq_univ_iff_forall]; intro u
  have hmeas : AEStronglyMeasurable (fun t ↦ timeVaryingResistorFun t (u t)) halfLineMeasure :=
    ((measurable_const.add ((Real.continuous_cos.measurable).div_const 4)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u)
  have hmem : MemLp (fun t ↦ timeVaryingResistorFun t (u t)) 2 halfLineMeasure :=
    (Lp.memLp u).mono hmeas (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, timeVaryingResistorFun_def, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [Real.neg_one_le_cos t], by linarith [Real.cos_le_one t]⟩))
  exact MonotoneOperator.mem_effectiveDomain_iff.mpr
    ⟨hmem.toLp (fun t ↦ timeVaryingResistorFun t (u t)), hmem.coeFn_toLp.symm⟩

private lemma measurePreserving_add_right_Ici_Ici (τ : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t + τ) halfLineMeasure (volume.restrict (Set.Ici τ)) := by
  refine ⟨measurable_add_const τ, ?_⟩; ext s hs
  rw [Measure.map_apply (measurable_add_const τ) hs, Measure.restrict_apply hs,
    Measure.restrict_apply ((measurable_add_const τ) hs),
    show (fun t : ℝ ↦ t + τ) ⁻¹' s ∩ Set.Ici 0 = (fun t : ℝ ↦ t + τ) ⁻¹' (s ∩ Set.Ici τ) by
      ext t; simp [Set.mem_Ici],
    ← Measure.map_apply (measurable_add_const τ) (hs.inter measurableSet_Ici),
    (measurePreserving_add_right (volume : Measure ℝ) τ).map_eq]

private lemma measurePreserving_sub_right_Ici (τ : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t - τ) (volume.restrict (Set.Ici τ)) halfLineMeasure := by
  refine ⟨measurable_sub_const τ, ?_⟩; ext s hs
  rw [Measure.map_apply (measurable_sub_const τ) hs, Measure.restrict_apply hs,
    Measure.restrict_apply ((measurable_sub_const τ) hs),
    show (fun t : ℝ ↦ t - τ) ⁻¹' s ∩ Set.Ici τ = (fun t : ℝ ↦ t - τ) ⁻¹' (s ∩ Set.Ici 0) by
      ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, sub_nonneg],
    ← Measure.map_apply (measurable_sub_const τ) (hs.inter measurableSet_Ici),
    (measurePreserving_sub_right (volume : Measure ℝ) τ).map_eq]

/-- Causal right-shift (time-delay) operator $T_\tau$ on `L2Signal` for $\tau \ge 0$, mapping $u(t)$
to $u(t - \tau)$ for $t \ge \tau$ and $0$ for $0 \le t < \tau$. -/
noncomputable def timeDelayL2 {τ : ℝ} (hτ : 0 ≤ τ) (u : L2Signal) : L2Signal :=
  let g : ℝ → ℝ := fun t ↦ if τ ≤ t then u (t - τ) else 0
  have hg_mem : MemLp g 2 halfLineMeasure := by
    have hind : g = (Set.Ici τ).indicator (fun t ↦ u (t - τ)) := by
      funext t; simp [g, Set.indicator, Set.mem_Ici]
    rw [hind, memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet,
      Measure.restrict_restrict_of_subset (Set.Ici_subset_Ici.mpr hτ)]
    exact (Lp.memLp u).comp_measurePreserving (measurePreserving_sub_right_Ici τ)
  hg_mem.toLp g

private lemma timeDelayL2_ae {τ : ℝ} (hτ : 0 ≤ τ) (u : L2Signal) :
    (timeDelayL2 hτ u : ℝ → ℝ) =ᵐ[halfLineMeasure] fun t ↦ if τ ≤ t then u (t - τ) else 0 := by
  dsimp only [timeDelayL2]; exact MemLp.coeFn_toLp _

private lemma inner_timeDelayL2 {τ : ℝ} (hτ : 0 ≤ τ) (a b : L2Signal) :
    ⟪timeDelayL2 hτ a, timeDelayL2 hτ b⟫_ℝ = ⟪a, b⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hae : (fun t ↦ ⟪(timeDelayL2 hτ a) t, (timeDelayL2 hτ b) t⟫_ℝ) =ᵐ[halfLineMeasure]
      (Set.Ici τ).indicator (fun t ↦ ⟪a (t - τ), b (t - τ)⟫_ℝ) := by
    filter_upwards [timeDelayL2_ae hτ a, timeDelayL2_ae hτ b] with t ha hb
    rw [ha, hb]; by_cases h : τ ≤ t <;> simp [h, Set.mem_Ici]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Set.Ici_subset_Ici.mpr hτ)]
  simpa using ((measurePreserving_add_right_Ici_Ici τ).integral_comp
    (MeasurableEquiv.addRight τ).measurableEmbedding
    (fun t : ℝ ↦ ⟪a (t - τ), b (t - τ)⟫_ℝ)).symm

/-- Causal time delay $T_\tau$ ($\tau \ge 0$) is isometric on `L2Signal`: $\|T_\tau u\| = \|u\|$. -/
theorem norm_timeDelayL2 {τ : ℝ} (hτ : 0 ≤ τ) (u : L2Signal) :
    ‖timeDelayL2 hτ u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; exact inner_timeDelayL2 hτ u u)

private lemma inner_pulse_timeVarying {a : ℝ} (ha : 0 ≤ a) {u y : L2Signal}
    (hu_ae : (u : ℝ → ℝ) =ᵐ[halfLineMeasure] (Set.Ico a (a + 1 / 2)).indicator fun _ ↦ 1)
    (hy : y ∈ timeVaryingResistorL2 u) :
    ⟪u, y⟫_ℝ = 3 / 4 * (1 / 2) + 1 / 4 * ∫ t in a..(a + 1 / 2), Real.cos t := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun t ↦ ⟪u t, y t⟫_ℝ) =ᵐ[halfLineMeasure]
      (Set.Ico a (a + 1 / 2)).indicator (fun t ↦ 3 / 4 + Real.cos t / 4) := by
    filter_upwards [hu_ae, mem_l2TimeVaryingOp_iff.mp hy] with t hu hyt
    rw [RCLike.inner_apply, conj_trivial, mul_comm, ← hyt, timeVaryingResistorFun_def, hu]
    by_cases h : t ∈ Set.Ico a (a + 1 / 2)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; ring
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ico,
    Measure.restrict_restrict_of_subset (s := Set.Ico a (a + 1 / 2)) (t := Set.Ici 0)
      (fun _ hx ↦ Set.mem_Ici.mpr (ha.trans hx.1)),
    MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1 / 2),
    intervalIntegral.integral_add intervalIntegrable_const
      ((Real.continuous_cos.intervalIntegrable _ _).div_const 4),
    intervalIntegral.integral_const, intervalIntegral.integral_div, add_sub_cancel_left,
    smul_eq_mul]
  ring

/-- `timeVaryingResistorL2` is **not** time-invariant: shifting the pulse $u_0 = \mathbf{1}_{[0,
1/2)}$ by $\tau = \pi$ gives $u_1 = T_\pi u_0$ of equal norm, yet the delayed output
$T_\pi(R(u_0))$ fails to belong to $R(T_\pi u_0)$ because $\langle u_0, R(u_0) \rangle >
\frac{3}{4}\|u_0\|^2$ whereas $\langle u_1, R(u_1) \rangle < \frac{3}{4}\|u_1\|^2$. -/
theorem not_timeInvariant_timeVaryingResistorL2 :
    ∃ (u₀ y₀ : L2Signal), y₀ ∈ timeVaryingResistorL2 u₀ ∧
      timeDelayL2 Real.pi_pos.le y₀ ∉ timeVaryingResistorL2 (timeDelayL2 Real.pi_pos.le u₀) := by
  have hμ_fin : halfLineMeasure (Set.Ico (0 : ℝ) (1 / 2)) ≠ ⊤ := by
    rw [Measure.restrict_apply measurableSet_Ico, Set.Ico_inter_Ici, max_self, Real.volume_Ico,
      sub_zero]; exact ENNReal.ofReal_lt_top.ne
  let u₀ : L2Signal :=
    MeasureTheory.indicatorConstLp 2 (s := Set.Ico (0 : ℝ) (1 / 2)) measurableSet_Ico hμ_fin 1
  obtain ⟨y₀, hy₀⟩ := MonotoneOperator.mem_effectiveDomain_iff.mp
    (effectiveDomain_timeVaryingResistorL2_eq_univ ▸ Set.mem_univ u₀)
  let u₁ := timeDelayL2 Real.pi_pos.le u₀
  obtain ⟨y₁, hy₁⟩ := MonotoneOperator.mem_effectiveDomain_iff.mp
    (effectiveDomain_timeVaryingResistorL2_eq_univ ▸ Set.mem_univ u₁)
  refine ⟨u₀, y₀, hy₀, fun hmem ↦ ?_⟩
  have hu₀_ae : (u₀ : ℝ → ℝ) =ᵐ[halfLineMeasure]
      (Set.Ico (0 : ℝ) (1 / 2)).indicator fun _ ↦ 1 := indicatorConstLp_coeFn
  have hnorm_u₀ : ‖u₀‖ ^ 2 = 1 / 2 := by
    rw [MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num),
      Measure.real_def, Measure.restrict_apply measurableSet_Ico, Set.Ico_inter_Ici, max_self,
      Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
    simp only [norm_one, one_mul, one_div]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hcos_pos : 0 < ∫ t in (0 : ℝ)..(1 / 2), Real.cos t :=
    intervalIntegral.integral_pos (by norm_num) Real.continuous_cos.continuousOn
      (fun t ht ↦ (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos],
        lt_of_le_of_lt ht.2 (by linarith [Real.pi_gt_three])⟩).le)
      ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩
  have hip0_gt : 3 / 4 * ‖u₀‖ ^ 2 < ⟪u₀, y₀⟫_ℝ := by
    rw [inner_pulse_timeVarying le_rfl (by simpa only [zero_add] using hu₀_ae) hy₀,
      zero_add, hnorm_u₀]; linarith
  have hu₁_ae : (u₁ : ℝ → ℝ) =ᵐ[halfLineMeasure]
      (Set.Ico Real.pi (Real.pi + 1 / 2)).indicator fun _ ↦ 1 := by
    have hu_sub_ici : ∀ᵐ t ∂halfLineMeasure, Real.pi ≤ t → u₀ (t - Real.pi) =
        ((Set.Ico (0 : ℝ) (1 / 2)).indicator fun _ ↦ (1 : ℝ)) (t - Real.pi) := by
      change ∀ᵐ t ∂halfLineMeasure, t ∈ Set.Ici Real.pi → _
      rw [← ae_restrict_iff' measurableSet_Ici,
        Measure.restrict_restrict_of_subset (Set.Ici_subset_Ici.mpr Real.pi_pos.le)]
      exact (measurePreserving_sub_right_Ici Real.pi).quasiMeasurePreserving.ae hu₀_ae
    filter_upwards [timeDelayL2_ae Real.pi_pos.le u₀, hu_sub_ici] with t ht hsub
    rw [ht]; by_cases hpi : Real.pi ≤ t
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hpi hn), hsub hpi]
      by_cases hm : t ∈ Set.Ico Real.pi (Real.pi + 1 / 2)
      · have hm' : t - Real.pi ∈ Set.Ico (0 : ℝ) (1 / 2) :=
          ⟨sub_nonneg.mpr hm.1, by linarith [hm.2]⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm']
      · have hm' : t - Real.pi ∉ Set.Ico (0 : ℝ) (1 / 2) := fun ⟨h1, h2⟩ ↦
          hm ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm']
    · have hm : t ∉ Set.Ico Real.pi (Real.pi + 1 / 2) := fun h ↦ hpi h.1
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hpi), Set.indicator_of_notMem hm]
  have hip1_lt : ⟪u₁, y₁⟫_ℝ < 3 / 4 * ‖u₁‖ ^ 2 := by
    have hsub := intervalIntegral.integral_comp_add_right Real.cos Real.pi (a := 0) (b := 1 / 2)
    simp only [zero_add, add_comm (1 / 2) Real.pi, Real.cos_add_pi,
      intervalIntegral.integral_neg] at hsub
    rw [inner_pulse_timeVarying Real.pi_pos.le hu₁_ae hy₁, norm_timeDelayL2 Real.pi_pos.le u₀,
      hnorm_u₀, ← hsub]; linarith
  have heq_y : timeDelayL2 Real.pi_pos.le y₀ = y₁ := Lp.ext (by
    filter_upwards [mem_l2TimeVaryingOp_iff.mp hmem, mem_l2TimeVaryingOp_iff.mp hy₁] with t h1 h2
    exact h1.symm.trans h2)
  rw [← heq_y, inner_timeDelayL2 Real.pi_pos.le u₀ y₀,
    norm_timeDelayL2 Real.pi_pos.le u₀] at hip1_lt
  linarith

/-- The lattice truncation error bounds apply to the time-varying sector-bounded resistor
`timeVaryingResistorL2` ($\mu = 1/2, \lambda = 1$) with dynamic RC filter `rcFilterAdmittanceL2`.
-/
theorem lattice_truncation_error_gain_bounds_timeVarying_l2Signal (n r : ℕ) :
    UnitLatticeTruncationBounds timeVaryingResistorL2 n r :=
  lattice_truncation_error_gain_bounds_of_sectorBound (by norm_num) (by norm_num)
    isInputStrictlyIncrementallyPositive_rcFilterAdmittanceL2
    isInputStrictlyIncrementallyPositive_unitConductanceL2
    satisfiesHilbertSectorBound_timeVaryingResistorL2
    zero_mem_rcFilterAdmittanceL2_zero zero_mem_unitConductanceL2_zero
    zero_mem_timeVaryingResistorL2_zero n r

/-- Dynamic nonzero I/O pair witness for `generalLatticeImpedance G_stage timeVaryingResistorL2 n`
for arbitrary RC/linear stage schedules `G_stage`. -/
theorem exists_nonzero_dynamic_timeVarying_l2Signal
    (G_stage : ℕ → L2Signal → Set L2Signal)
    (hG : ∀ k, G_stage k = rcFilterAdmittanceL2 ∨ G_stage k = unitConductanceL2) (n : ℕ) :
    ∃ i v : L2Signal, i ≠ 0 ∧
      v ∈ generalLatticeImpedance G_stage timeVaryingResistorL2 n i ∧ v ≠ 0 := by
  have hR_sec : SatisfiesHilbertSectorBound 0 1 timeVaryingResistorL2 := by
    rw [← srg_subset_realDiamDisk_iff_satisfiesHilbertSectorBound le_rfl zero_le_one]
    exact ((srg_subset_realDiamDisk_iff_satisfiesHilbertSectorBound
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)).mpr
      satisfiesHilbertSectorBound_timeVaryingResistorL2).trans
      (Set.image_mono (realDiamDisk_subset_realDiamDisk (by norm_num) le_rfl))
  refine exists_nonzero_dynamic_generalLatticeImpedance_of_smooth G_stage hG hR_sec
    zero_mem_timeVaryingResistorL2_zero (fun f hfc hfs ↦ ⟨fun t ↦ timeVaryingResistorFun t (f t),
      (contDiff_const.add (Real.contDiff_cos.div_const 4)).mul hfc,
      fun t ht ↦ by dsimp only; rw [timeVaryingResistorFun_def, hfs t ht, mul_zero], fun hf hfR ↦ by
        rw [timeVaryingResistorL2_def, mem_l2TimeVaryingOp_iff]
        filter_upwards [hf.coeFn_toLp, hfR.coeFn_toLp] with t h1 h2; rw [h1, h2]⟩) n

/-! ### 4. Linear or Nonlinear Port-Closest Element (`paper.tex:736`) -/

/-- `tanhPlusIdAdmittanceL2` satisfies `SatisfiesHilbertSectorBound 1 2` on `L2Signal`. -/
theorem satisfiesHilbertSectorBound_tanhPlusIdAdmittanceL2 :
    SatisfiesHilbertSectorBound 1 2 tanhPlusIdAdmittanceL2 :=
  satisfiesHilbertSectorBound_l2NemytskiiOp (by norm_num : (1 : ℝ) ≤ 2)
    satisfiesScalarSectorBound_tanhPlusIdAdmittance
/-- The extended SRG of `tanhPlusIdAdmittanceL2` lies in `coerciveHalfPlaneRegion 1`. -/
theorem srg_tanhPlusIdAdmittanceL2_subset :
    MonotoneOperator.srg tanhPlusIdAdmittanceL2 ⊆ coerciveHalfPlaneRegion 1 :=
  (srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive 1).mpr
    (satisfiesHilbertSectorBound_tanhPlusIdAdmittanceL2.isInputStrictlyIncrementallyPositive
      (by norm_num : (1 : ℝ) ≤ 2))
/-- At zero voltage, `(0 : L2Signal) ∈ tanhPlusIdAdmittanceL2 0`. -/
theorem zero_mem_tanhPlusIdAdmittanceL2_zero : (0 : L2Signal) ∈ tanhPlusIdAdmittanceL2 0 :=
  zero_mem_l2NemytskiiOp_zero tanhPlusIdAdmittance_zero
/-- `tanhPlusIdAdmittanceL2` has full effective domain `Set.univ` on `L2Signal`. -/
theorem effectiveDomain_tanhPlusIdAdmittanceL2_eq_univ :
    MonotoneOperator.effectiveDomain tanhPlusIdAdmittanceL2 = Set.univ :=
  effectiveDomain_l2NemytskiiOp_eq_univ (L := 2) tanhPlusIdAdmittance_zero
    (lipschitz_of_satisfiesScalarSectorBound (by norm_num) (by norm_num)
      satisfiesScalarSectorBound_tanhPlusIdAdmittance)

private lemma srg_unitConductanceL2_subset :
    MonotoneOperator.srg unitConductanceL2 ⊆ coerciveHalfPlaneRegion 1 :=
  (srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive 1).mpr
    isInputStrictlyIncrementallyPositive_unitConductanceL2

private lemma srg_tanhPlusIdResistorL2_subset_diam :
    MonotoneOperator.srg tanhPlusIdResistorL2 ⊆
      ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk (1 / 2) 1 :=
  (srg_subset_realDiamDisk_iff_satisfiesHilbertSectorBound (by norm_num) (by norm_num)).mpr
    satisfiesHilbertSectorBound_tanhPlusIdResistorL2

private lemma srg_tanhPlusIdResistorL2_subset_secant :
    MonotoneOperator.srg tanhPlusIdResistorL2 ⊆ secantDiskRegion 1 :=
  (srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive zero_le_one).mpr
    (satisfiesHilbertSectorBound_tanhPlusIdResistorL2.isOutputStrictlyIncrementallyPositive
      (by norm_num) (by norm_num))

/-- Lattice truncation error bounds for an arbitrary `[0, 1]`-sector-bounded series resistor `R`
when the port-closest shunt element `G_port` is either linear (`rcFilterAdmittanceL2`) or
nonlinear (`tanhPlusIdAdmittanceL2`) (`paper.tex:736`). -/
theorem nonlinearPort_lattice_truncation_error_gain_bounds_l2Signal
    {G_port : L2Signal → Set L2Signal}
    (hG_port : G_port = rcFilterAdmittanceL2 ∨ G_port = tanhPlusIdAdmittanceL2)
    {R : L2Signal → Set L2Signal} (hR_sec : SatisfiesHilbertSectorBound 0 1 R)
    (hR0 : (0 : L2Signal) ∈ R 0) (n r : ℕ) :
    let G₁ : ℕ → L2Signal → Set L2Signal :=
      fun k ↦ if k = n then G_port else rcFilterAdmittanceL2
    let G₂ : ℕ → L2Signal → Set L2Signal :=
      fun k ↦ if k = n then G_port else
        if k < n - r then unitConductanceL2 else rcFilterAdmittanceL2
    let C := generalLatticeImpedance G₁ R n
    let C_hat := generalLatticeImpedance G₂ R n
    IsOutputStrictlyIncrementallyPositive (latticeSecantGain 1 n) C ∧
      IsOutputStrictlyIncrementallyPositive (latticeSecantGain 1 n) C_hat ∧
      (zeroInputErrorGain C C_hat ≤ incrementalErrorGain C C_hat ∧
        incrementalErrorGain C C_hat ≤ latticeSecantGain 1 n) ∧
      ∀ ⦃i v₀ v_hat₀ : L2Signal⦄, v₀ ∈ C i → v_hat₀ ∈ C_hat i →
        ‖v₀ - v_hat₀‖ ≤ latticeSecantGain 1 n * ‖i‖ := by
  have hGp_srg : MonotoneOperator.srg G_port ⊆ coerciveHalfPlaneRegion 1 := by
    rcases hG_port with rfl | rfl <;>
      first | exact srg_rcFilterAdmittanceL2_subset | exact srg_tanhPlusIdAdmittanceL2_subset
  have hGp0 : (0 : L2Signal) ∈ G_port 0 := by
    rcases hG_port with rfl | rfl <;>
      first | exact zero_mem_rcFilterAdmittanceL2_zero | exact zero_mem_tanhPlusIdAdmittanceL2_zero
  have hR_srg : MonotoneOperator.srg R ⊆ secantDiskRegion 1 :=
    (srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive zero_le_one).mpr
      (hR_sec.isOutputStrictlyIncrementallyPositive le_rfl zero_le_one)
  refine generalLattice_truncation_error_gain_bounds zero_le_one
    (fun k _ ↦ by split_ifs <;> [exact hGp_srg; exact srg_rcFilterAdmittanceL2_subset])
    (fun k _ ↦ by split_ifs <;>
      first | exact hGp_srg | exact srg_unitConductanceL2_subset |
        exact srg_rcFilterAdmittanceL2_subset)
    hR_srg (fun k _ ↦ by split_ifs <;> [exact hGp0; exact zero_mem_rcFilterAdmittanceL2_zero])
    (fun k _ ↦ by split_ifs <;>
      first | exact hGp0 | exact zero_mem_unitConductanceL2_zero |
        exact zero_mem_rcFilterAdmittanceL2_zero) hR0

private lemma generalLatticeImpedance_congr_local {H : Type*} [Add H]
    {G₁ G₂ : ℕ → H → Set H} {R : H → Set H} :
    ∀ {m : ℕ}, (∀ k ≤ m, G₁ k = G₂ k) →
      generalLatticeImpedance G₁ R m = generalLatticeImpedance G₂ R m
  | 0, h => by rw [generalLatticeImpedance_zero, generalLatticeImpedance_zero, h 0 le_rfl]
  | m + 1, h => by
    rw [generalLatticeImpedance_succ, generalLatticeImpedance_succ, h (m + 1) le_rfl,
      generalLatticeImpedance_congr_local (fun k hk ↦ h k (Nat.le_succ_of_le hk))]

private lemma exists_nonzero_dynamic_nonlinearPort_aux
    (G_rest : ℕ → L2Signal → Set L2Signal)
    (hG_rest : ∀ k, G_rest k = rcFilterAdmittanceL2 ∨ G_rest k = unitConductanceL2) (n : ℕ) :
    ∃ i v : L2Signal, i ≠ 0 ∧
      v ∈ generalLatticeImpedance
        (fun k ↦ if k = n then tanhPlusIdAdmittanceL2 else G_rest k)
        tanhPlusIdResistorL2 n i ∧ v ≠ 0 := by
  let G_st : ℕ → L2Signal → Set L2Signal :=
    fun k ↦ if k = n then tanhPlusIdAdmittanceL2 else G_rest k
  rcases n with _ | m
  · obtain ⟨v, hv, hv_ne⟩ := exists_nonzero_mem_tanhPlusIdResistorL2
    refine ⟨unitPulseL2Signal, v, unitPulseL2Signal_ne_zero, ?_, hv_ne⟩
    change v ∈ generalLatticeImpedance G_st tanhPlusIdResistorL2 0 unitPulseL2Signal
    rw [generalLatticeImpedance_zero, show G_st 0 = tanhPlusIdAdmittanceL2 by simp [G_st],
      opInv_tanhPlusIdAdmittanceL2_eq]
    exact hv
  · obtain ⟨i_m, v_m, hi_ne, hv_mem, _⟩ :=
      exists_nonzero_dynamic_generalLatticeImpedance_l2Signal G_rest hG_rest m
    have hZ_eq : generalLatticeImpedance G_st tanhPlusIdResistorL2 m =
        generalLatticeImpedance G_rest tanhPlusIdResistorL2 m :=
      generalLatticeImpedance_congr_local fun k _ ↦ by
        dsimp only [G_st]; simp [show k ≠ m + 1 by omega]
    have hZm_pos :
        IsIncrementallyPositive (generalLatticeImpedance G_rest tanhPlusIdResistorL2 m) :=
      ((srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive
        (latticeSecantGain_pos zero_le_one m).le).mp
        (srg_generalLatticeImpedance_subset_secantDiskRegion zero_le_one
          srg_tanhPlusIdResistorL2_subset_secant fun k _ ↦ by
            rcases hG_rest k with hk | hk <;> rw [hk] <;>
              first | exact srg_rcFilterAdmittanceL2_subset |
                exact srg_unitConductanceL2_subset)).isIncrementallyPositive
        (latticeSecantGain_pos zero_le_one m)
    have him_vm : 0 ≤ ⟪i_m, v_m⟫_ℝ := by
      have hz := zero_mem_generalLatticeImpedance_zero (n := m) zero_mem_tanhPlusIdResistorL2_zero
        (G_stage := G_rest) fun k _ ↦ by
          rcases hG_rest k with hk | hk <;> rw [hk] <;>
            first | exact zero_mem_rcFilterAdmittanceL2_zero | exact zero_mem_unitConductanceL2_zero
      simpa only [sub_zero] using hZm_pos hv_mem hz
    obtain ⟨vR, hvR⟩ := MonotoneOperator.mem_effectiveDomain_iff.mp
      (effectiveDomain_tanhPlusIdResistorL2_eq_univ ▸ Set.mem_univ i_m)
    have hivR : 0 < ⟪i_m, vR⟫_ℝ := by
      have h :=
        satisfiesHilbertSectorBound_tanhPlusIdResistorL2.isInputStrictlyIncrementallyPositive
          (by norm_num : (1 / 2 : ℝ) ≤ 1) hvR zero_mem_tanhPlusIdResistorL2_zero
      rw [sub_zero, sub_zero] at h; linarith [sq_pos_of_pos (norm_pos_iff.mpr hi_ne)]
    let v_p := vR + v_m
    have hip_p : 0 < ⟪i_m, v_p⟫_ℝ := by
      change 0 < ⟪i_m, vR + v_m⟫_ℝ; rw [inner_add_right]; linarith
    have hv_p_ne : v_p ≠ 0 :=
      fun h0 ↦ by rw [h0, inner_zero_right] at hip_p; exact lt_irrefl 0 hip_p
    obtain ⟨i_sh, hi_sh⟩ := MonotoneOperator.mem_effectiveDomain_iff.mp
      (effectiveDomain_tanhPlusIdAdmittanceL2_eq_univ ▸ Set.mem_univ v_p)
    have hsh_pos : 0 < ⟪v_p, i_sh⟫_ℝ := by
      have h :=
        satisfiesHilbertSectorBound_tanhPlusIdAdmittanceL2.isInputStrictlyIncrementallyPositive
          (by norm_num : (1 : ℝ) ≤ 2) hi_sh zero_mem_tanhPlusIdAdmittanceL2_zero
      rw [sub_zero, sub_zero, one_mul] at h
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hv_p_ne)) h
    let i_p := i_sh + i_m
    have hi_p_pos : 0 < ⟪v_p, i_p⟫_ℝ := by
      have hcomm : ⟪v_p, i_m⟫_ℝ = ⟪i_m, v_p⟫_ℝ := real_inner_comm i_m v_p
      change 0 < ⟪v_p, i_sh + i_m⟫_ℝ; rw [inner_add_right, hcomm]; linarith
    refine ⟨i_p, v_p, fun h0 ↦ by rw [h0, inner_zero_right] at hi_p_pos; exact lt_irrefl 0 hi_p_pos,
      ?_, hv_p_ne⟩
    change v_p ∈ generalLatticeImpedance G_st tanhPlusIdResistorL2 (m + 1) i_p
    rw [generalLatticeImpedance_succ, hZ_eq, latticeStep_def, MonotoneOperator.mem_opInv_iff,
      MonotoneOperator.mem_opAdd_iff]
    exact ⟨i_sh, (show G_st (m + 1) = tanhPlusIdAdmittanceL2 by simp [G_st]) ▸ hi_sh,
      i_m, MonotoneOperator.mem_opInv_iff.mpr
        (MonotoneOperator.mem_opAdd_iff.mpr ⟨vR, hvR, v_m, hv_mem, rfl⟩), rfl⟩

/-- Dynamic nonzero I/O pairs for both the full and capacitor-truncated lattice circuits with
nonlinear port-closest shunt admittance `tanhPlusIdAdmittanceL2` and `tanhPlusIdResistorL2`. -/
theorem exists_nonzero_dynamic_nonlinearPort_l2Signal (n r : ℕ) :
    let G₁ : ℕ → L2Signal → Set L2Signal :=
      fun k ↦ if k = n then tanhPlusIdAdmittanceL2 else rcFilterAdmittanceL2
    let G₂ : ℕ → L2Signal → Set L2Signal :=
      fun k ↦ if k = n then tanhPlusIdAdmittanceL2 else
        if k < n - r then unitConductanceL2 else rcFilterAdmittanceL2
    (∃ i v : L2Signal, i ≠ 0 ∧ v ∈ generalLatticeImpedance G₁ tanhPlusIdResistorL2 n i ∧
        v ≠ 0) ∧
      (∃ i v : L2Signal, i ≠ 0 ∧
        v ∈ generalLatticeImpedance G₂ tanhPlusIdResistorL2 n i ∧ v ≠ 0) :=
  ⟨exists_nonzero_dynamic_nonlinearPort_aux (fun _ ↦ rcFilterAdmittanceL2) (fun _ ↦ Or.inl rfl) n,
    exists_nonzero_dynamic_nonlinearPort_aux
      (fun k ↦ if k < n - r then unitConductanceL2 else rcFilterAdmittanceL2)
      (fun _ ↦ by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]) n⟩

private def IsTestSignalVI (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ t : ℝ, t ∉ Set.Icc (5 / 4 : ℝ) (7 / 4) → f t = 0

private lemma isTestSignalVI_memLp {f : ℝ → ℝ} (hf : IsTestSignalVI f) :
    MemLp f 2 halfLineMeasure :=
  (memLp_two_iff_integrable_sq hf.1.continuous.aestronglyMeasurable).mpr
    ((hf.1.continuous.pow 2).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact (f := f) isCompact_Icc fun t ht ↦ by
        by_contra hn; exact ht (hf.2 t hn)).comp_left (zero_pow two_ne_zero)))

private lemma isTestSignalVI_add {f g : ℝ → ℝ} (hf : IsTestSignalVI f) (hg : IsTestSignalVI g) :
    IsTestSignalVI (f + g) :=
  ⟨hf.1.add hg.1, fun t ht ↦ by rw [Pi.add_apply, hf.2 t ht, hg.2 t ht, add_zero]⟩

private lemma isTestSignalVI_deriv {f : ℝ → ℝ} (hf : IsTestSignalVI f) :
    IsTestSignalVI (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp hf.1).2, fun t ht ↦ by
    have hev : f =ᶠ[𝓝 t] 0 :=
      Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht) fun x hx ↦ hf.2 x hx
    rw [hev.deriv_eq]; simp⟩

private lemma isTestSignalVI_toLp_mem_rc {f : ℝ → ℝ} (hf : IsTestSignalVI f) :
    (isTestSignalVI_memLp (isTestSignalVI_add hf (isTestSignalVI_deriv hf))).toLp (f + deriv f) ∈
      rcFilterAdmittanceL2 ((isTestSignalVI_memLp hf).toLp f) :=
  mem_rcFilterAdmittanceL2_iff.mpr
    ⟨f, deriv f, isTestSignalVI_memLp hf, isTestSignalVI_memLp (isTestSignalVI_deriv hf),
      hf.2 0 (by norm_num), fun t ht ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ ((contDiff_infty_iff_deriv.mp hf.1).1 x).hasDerivAt)
        (SobolevSpace.intervalIntegrable_of_memLp_Ioi
          (SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici ▸
            isTestSignalVI_memLp (isTestSignalVI_deriv hf)) le_rfl ht)).symm,
      rfl, (isTestSignalVI_memLp hf).toLp_add (isTestSignalVI_memLp (isTestSignalVI_deriv hf))⟩

private lemma bump_isTestSignalVI : ∃ (b : ℝ → ℝ) (hb : IsTestSignalVI b),
    (isTestSignalVI_memLp hb).toLp b ≠ 0 ∧
    0 < ⟪(isTestSignalVI_memLp hb).toLp b, (isTestSignalVI_memLp hb).toLp b⟫_ℝ := by
  let b : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hb : IsTestSignalVI b := ⟨b.contDiff, fun t ht ↦ by
    by_contra hne
    have hm : t ∈ Metric.ball (3 / 2 : ℝ) (1 / 4) := by rw [← b.support_eq]; exact hne
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm; exact ht ⟨by linarith, by linarith⟩⟩
  have hne : (isTestSignalVI_memLp hb).toLp b ≠ 0 := toLp_ne_zero_of_pos_on_Ioo
    (isTestSignalVI_memLp hb) (by norm_num : (0 : ℝ) ≤ 11 / 8) (by norm_num : (11 / 8 : ℝ) < 13 / 8)
    fun t ht ↦ by
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by
        rw [Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]))]
      exact one_ne_zero
  exact ⟨b, hb, hne, by rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)⟩

private lemma contDiff_tanhPlusIdResistorFun_vi : ContDiff ℝ (⊤ : ℕ∞) tanhPlusIdResistorFun := by
  have hderiv : ∀ x : ℝ, HasDerivAt tanhPlusIdResistorFun
      (((Real.cosh (tanhPlusIdResistorFun x)) ^ 2)⁻¹ + 1)⁻¹ x := fun x ↦ by
    set v := tanhPlusIdResistorFun x
    have hnum : Real.cosh v * Real.cosh v - Real.sinh v * Real.sinh v = 1 := by
      linear_combination Real.cosh_sq_sub_sinh_sq v
    have htanh : HasDerivAt Real.tanh ((Real.cosh v) ^ 2)⁻¹ v := by
      rw [show Real.tanh = Real.sinh / Real.cosh from funext Real.tanh_eq_sinh_div_cosh,
        ← one_div, ← hnum]
      exact (Real.hasDerivAt_sinh v).div (Real.hasDerivAt_cosh v) (Real.cosh_pos v).ne'
    exact (htanh.add (hasDerivAt_id v)).of_local_left_inverse
      continuous_tanhPlusIdResistorFun.continuousAt (by positivity)
      (Filter.Eventually.of_forall tanhPlusIdAdmittance_resistorFun)
  refine contDiff_infty.mpr fun n ↦ ?_; induction n with
  | zero => exact contDiff_zero.mpr continuous_tanhPlusIdResistorFun
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hderiv x).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv tanhPlusIdResistorFun = fun x ↦
        (((Real.cosh (tanhPlusIdResistorFun x)) ^ 2)⁻¹ + 1)⁻¹ from funext fun x ↦ (hderiv x).deriv]
    exact ((((Real.contDiff_cosh.comp ih).pow 2).inv fun x ↦
      pow_ne_zero 2 (Real.cosh_pos _).ne').add contDiff_const).inv fun x ↦
        ne_of_gt (add_pos (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos _))) zero_lt_one)

private lemma circuitImpedance_add_two {H : Type*} [Add H] (R G : ℕ → H → Set H) (k : ℕ) :
    circuitImpedance R G (k + 2) = seriesParallelStep (R 0) (G 0)
      (circuitImpedance (fun j ↦ R (j + 1)) (fun j ↦ G (j + 1)) (k + 1)) := by
  rw [circuitImpedance_succ, circuitStages_def, List.range_succ_eq_map, List.map_cons,
    List.map_map, nestedLadderImpedance_cons]; rfl

private lemma zero_mem_circuitImpedance_zero {H : Type*} [AddZeroClass H]
    {R G : ℕ → H → Set H} (hR0 : ∀ j, (0 : H) ∈ R j 0) (hG0 : ∀ j, (0 : H) ∈ G j 0) :
    ∀ n : ℕ, (0 : H) ∈ circuitImpedance R G n 0
  | 0 => hR0 0
  | 1 => MonotoneOperator.mem_opAdd_iff.mpr ⟨0, hR0 0, 0, hR0 1, add_zero 0⟩
  | k + 2 => by
    rw [circuitImpedance_add_two, seriesParallelStep_def, MonotoneOperator.mem_opAdd_iff]
    exact ⟨0, hR0 0, 0, MonotoneOperator.mem_opInv_iff.mpr (MonotoneOperator.mem_opAdd_iff.mpr
      ⟨0, hG0 0, 0, MonotoneOperator.mem_opInv_iff.mpr
        (zero_mem_circuitImpedance_zero (fun j ↦ hR0 (j + 1)) (fun j ↦ hG0 (j + 1)) (k + 1)),
        add_zero 0⟩), add_zero 0⟩

private lemma series_resistor_props {R_el : L2Signal → Set L2Signal}
    (hR_el : R_el = sectorResistorL2 1 ∨ R_el = tanhPlusIdResistorL2 ∨
      R_el = unitSatResistorL2) :
    SatisfiesHilbertSectorBound 0 1 R_el ∧ (0 : L2Signal) ∈ R_el 0 ∧
      IsStrictlyOutputPositive R_el ∧ MonotoneOperator.effectiveDomain R_el = Set.univ ∧
      (∃ v ∈ R_el unitPulseL2Signal, 0 < ⟪unitPulseL2Signal, v⟫_ℝ) := by
  have hu1 : 0 < ⟪unitPulseL2Signal, unitPulseL2Signal⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, norm_unitPulseL2Signal]; norm_num
  rcases hR_el with rfl | rfl | rfl
  · have hs := satisfiesHilbertSectorBound_sectorResistorL2 (μ := 0) (lam := 1) zero_le_one le_rfl
    exact ⟨hs, by simp, ⟨1, one_pos, hs.isOutputStrictlyIncrementallyPositive le_rfl zero_le_one⟩,
      by simp [sectorResistorL2_def, linearImpedance_def], ⟨unitPulseL2Signal, by simp, hu1⟩⟩
  · have hs : SatisfiesHilbertSectorBound 0 1 tanhPlusIdResistorL2 := by
      rw [← srg_subset_realDiamDisk_iff_satisfiesHilbertSectorBound le_rfl zero_le_one]
      exact srg_tanhPlusIdResistorL2_subset_diam.trans
        (Set.image_mono (realDiamDisk_subset_realDiamDisk (by norm_num) le_rfl))
    obtain ⟨v, hv, _⟩ := exists_nonzero_mem_tanhPlusIdResistorL2
    have hip : 0 < ⟪unitPulseL2Signal, v⟫_ℝ := by
      have h :=
        satisfiesHilbertSectorBound_tanhPlusIdResistorL2.isInputStrictlyIncrementallyPositive
          (by norm_num : (1 / 2 : ℝ) ≤ 1) hv zero_mem_tanhPlusIdResistorL2_zero
      rw [sub_zero, sub_zero, norm_unitPulseL2Signal, one_pow, mul_one] at h; linarith
    exact ⟨hs, zero_mem_tanhPlusIdResistorL2_zero,
      ⟨1, one_pos, hs.isOutputStrictlyIncrementallyPositive le_rfl zero_le_one⟩,
      effectiveDomain_tanhPlusIdResistorL2_eq_univ, ⟨v, hv, hip⟩⟩
  · have hsat : unitPulseL2Signal ∈ unitSatResistorL2 unitPulseL2Signal := by
      rw [unitSatResistorL2_eq_ofFun, MonotoneOperator.mem_ofFun_iff]
      have h1 := unitSatFunL2_smul_unitPulse 1
      rw [one_smul, show unitSatFun 1 = 1 by norm_num [unitSatFun_def], one_smul] at h1
      exact h1.symm
    exact ⟨satisfiesHilbertSectorBound_unitSatResistorL2, zero_mem_unitSatResistorL2_zero,
      ⟨1, one_pos,
        satisfiesHilbertSectorBound_unitSatResistorL2.isOutputStrictlyIncrementallyPositive
          le_rfl zero_le_one⟩,
      effectiveDomain_unitSatResistorL2_eq_univ, ⟨unitPulseL2Signal, hsat, hu1⟩⟩

private lemma testSignalVI_G_step {G_shunt : L2Signal → Set L2Signal}
    (hG_shunt : G_shunt = rcFilterAdmittanceL2 ∨ G_shunt = unitConductanceL2)
    (fv : ℝ → ℝ) (hfv : IsTestSignalVI fv) :
    ∃ (fg : ℝ → ℝ) (hfg : IsTestSignalVI fg),
      (∀ c : ℝ, c • (isTestSignalVI_memLp hfg).toLp fg ∈
        G_shunt (c • (isTestSignalVI_memLp hfv).toLp fv)) ∧
      ⟪(isTestSignalVI_memLp hfv).toLp fv, (isTestSignalVI_memLp hfg).toLp fg⟫_ℝ =
        ‖(isTestSignalVI_memLp hfv).toLp fv‖ ^ 2 := by
  rcases hG_shunt with rfl | rfl
  · refine ⟨fv + deriv fv, isTestSignalVI_add hfv (isTestSignalVI_deriv hfv), fun c ↦ ?_, ?_⟩
    · obtain ⟨f, f', hf, hf', hf0, hftc, h1, h2⟩ :=
        mem_rcFilterAdmittanceL2_iff.mp (isTestSignalVI_toLp_mem_rc hfv)
      refine mem_rcFilterAdmittanceL2_iff.mpr
        ⟨c • f, c • f', hf.const_smul c, hf'.const_smul c, by simp [hf0], fun t ht ↦ ?_,
          by rw [h1, hf.toLp_const_smul c],
          by rw [h2, smul_add, hf.toLp_const_smul c, hf'.toLp_const_smul c]⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, hftc t ht,
        intervalIntegral.integral_const_mul]
    · simpa only [sub_zero] using inner_rcFilterAdmittanceL2_eq_norm_sq
        (isTestSignalVI_toLp_mem_rc hfv) zero_mem_rcFilterAdmittanceL2_zero
  · exact ⟨fv, hfv, fun _ ↦ by simp, real_inner_self_eq_norm_sq _⟩

private lemma exists_testSignal_const_circuitImpedance_core
    {R_tail G_shunt : L2Signal → Set L2Signal} (sh : Bool)
    (hR_sec : SatisfiesHilbertSectorBound 0 1 R_tail) (hR0 : (0 : L2Signal) ∈ R_tail 0)
    (hG_shunt : G_shunt = rcFilterAdmittanceL2 ∨ G_shunt = unitConductanceL2)
    (hR_step : ∀ (fi : ℝ → ℝ) (hfi : IsTestSignalVI fi),
      ∃ (fR : ℝ → ℝ) (hfR : IsTestSignalVI fR) (δ₁ : ℝ), 0 < δ₁ ∧
        ∀ c : ℝ, (if sh then 0 < c ∧ c ≤ δ₁ else c = 1) →
          c • (isTestSignalVI_memLp hfR).toLp fR ∈ R_tail (c • (isTestSignalVI_memLp hfi).toLp fi))
    (hR_base : ∃ (fi fv : ℝ → ℝ) (hfi : IsTestSignalVI fi) (hfv : IsTestSignalVI fv) (δ : ℝ),
      0 < δ ∧ (isTestSignalVI_memLp hfi).toLp fi ≠ 0 ∧ (isTestSignalVI_memLp hfv).toLp fv ≠ 0 ∧
      0 < ⟪(isTestSignalVI_memLp hfi).toLp fi, (isTestSignalVI_memLp hfv).toLp fv⟫_ℝ ∧
      ∀ c : ℝ, (if sh then 0 < c ∧ c ≤ δ else c = 1) →
        c • (isTestSignalVI_memLp hfv).toLp fv ∈
          R_tail (c • (isTestSignalVI_memLp hfi).toLp fi)) :
    ∀ m : ℕ, ∃ (fi fv : ℝ → ℝ) (hfi : IsTestSignalVI fi) (hfv : IsTestSignalVI fv) (δ : ℝ),
      0 < δ ∧ (isTestSignalVI_memLp hfi).toLp fi ≠ 0 ∧ (isTestSignalVI_memLp hfv).toLp fv ≠ 0 ∧
      0 < ⟪(isTestSignalVI_memLp hfi).toLp fi, (isTestSignalVI_memLp hfv).toLp fv⟫_ℝ ∧
      ∀ c : ℝ, (if sh then 0 < c ∧ c ≤ δ else c = 1) →
        c • (isTestSignalVI_memLp hfv).toLp fv ∈
          circuitImpedance (fun _ ↦ R_tail) (fun _ ↦ G_shunt) m
            (c • (isTestSignalVI_memLp hfi).toLp fi)
  | 0 => by simpa [circuitImpedance_zero] using hR_base
  | 1 => by
    obtain ⟨fi, fv, hfi, hfv, δ, hδ, hi_ne, hv_ne, hip, hm⟩ := hR_base
    refine ⟨fi, fv + fv, hfi, isTestSignalVI_add hfv hfv, δ, hδ, hi_ne, ?_, ?_, fun c hc ↦ ?_⟩
    · rw [(isTestSignalVI_memLp hfv).toLp_add (isTestSignalVI_memLp hfv), ← two_smul ℝ]
      exact smul_ne_zero (by norm_num) hv_ne
    · rw [(isTestSignalVI_memLp hfv).toLp_add (isTestSignalVI_memLp hfv), inner_add_right]
      linarith
    · rw [circuitImpedance_one, MonotoneOperator.mem_opAdd_iff,
        (isTestSignalVI_memLp hfv).toLp_add (isTestSignalVI_memLp hfv), smul_add]
      exact ⟨_, hm c hc, _, hm c hc, rfl⟩
  | k + 2 => by
    obtain ⟨fi, fv, hfi, hfv, δ, hδ, _, hv_ne, hiv, hmem⟩ :=
      exists_testSignal_const_circuitImpedance_core sh hR_sec hR0 hG_shunt hR_step hR_base (k + 1)
    let i := (isTestSignalVI_memLp hfi).toLp fi; let v := (isTestSignalVI_memLp hfv).toLp fv
    obtain ⟨fg, hfg, hG_mem, hG_ip⟩ := testSignalVI_G_step hG_shunt fv hfv
    let i_G := (isTestSignalVI_memLp hfg).toLp fg; let fi' := fg + fi
    have hfi' : IsTestSignalVI fi' := isTestSignalVI_add hfg hfi
    let i' := (isTestSignalVI_memLp hfi').toLp fi'
    have hi'_eq : i' = i_G + i := (isTestSignalVI_memLp hfg).toLp_add (isTestSignalVI_memLp hfi)
    have hip_vi' : 0 < ⟪v, i'⟫_ℝ := by
      have hcomm : ⟪v, i⟫_ℝ = ⟪i, v⟫_ℝ := real_inner_comm i v
      change 0 < ⟪v, i'⟫_ℝ; rw [hi'_eq, inner_add_right, hG_ip, hcomm]
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hv_ne)]
    have hi'_ne : i' ≠ 0 :=
      fun h0 ↦ by rw [h0, inner_zero_right] at hip_vi'; exact lt_irrefl 0 hip_vi'
    obtain ⟨fR, hfR, δ₁, hδ₁, hR_c⟩ := hR_step fi' hfi'
    let vR := (isTestSignalVI_memLp hfR).toLp fR
    have hip_R : 0 ≤ ⟪i', vR⟫_ℝ := by
      let c₁ : ℝ := if sh then δ₁ else 1
      have hc₁_pos : 0 < c₁ := by cases sh <;> [exact one_pos; exact hδ₁]
      have hc₁ : if sh then 0 < c₁ ∧ c₁ ≤ δ₁ else c₁ = 1 := by
        cases sh <;> [exact rfl; exact ⟨hδ₁, le_rfl⟩]
      have h := hR_sec.isInputStrictlyIncrementallyPositive zero_le_one (hR_c c₁ hc₁) hR0
      rw [sub_zero, sub_zero, zero_mul, real_inner_smul_left, real_inner_smul_right,
        ← mul_assoc] at h
      exact nonneg_of_mul_nonneg_right h (mul_pos hc₁_pos hc₁_pos)
    let fv' := fR + fv; have hfv' : IsTestSignalVI fv' := isTestSignalVI_add hfR hfv
    let v' := (isTestSignalVI_memLp hfv').toLp fv'
    have hv'_eq : v' = vR + v := (isTestSignalVI_memLp hfR).toLp_add (isTestSignalVI_memLp hfv)
    have hip_i'v' : 0 < ⟪i', v'⟫_ℝ := by
      have hcomm : ⟪i', v⟫_ℝ = ⟪v, i'⟫_ℝ := real_inner_comm v i'
      change 0 < ⟪i', v'⟫_ℝ; rw [hv'_eq, inner_add_right, hcomm]; linarith
    refine ⟨fi', fv', hfi', hfv', min δ δ₁, lt_min hδ hδ₁, hi'_ne, fun h0 ↦ by
        change v' = 0 at h0; rw [h0, inner_zero_right] at hip_i'v'; exact lt_irrefl 0 hip_i'v',
      hip_i'v', fun c hc ↦ ?_⟩
    change c • v' ∈ circuitImpedance (fun _ ↦ R_tail) (fun _ ↦ G_shunt) (k + 2) (c • i')
    rw [circuitImpedance_add_two, seriesParallelStep_def, MonotoneOperator.mem_opAdd_iff]
    exact ⟨c • vR, hR_c c (by cases sh <;> [exact hc; exact ⟨hc.1, hc.2.trans (min_le_right _ _)⟩]),
      c • v, MonotoneOperator.mem_opInv_iff.mpr (MonotoneOperator.mem_opAdd_iff.mpr
        ⟨c • i_G, hG_mem c, c • i, MonotoneOperator.mem_opInv_iff.mpr
          (hmem c (by cases sh <;> [exact hc; exact ⟨hc.1, hc.2.trans (min_le_left _ _)⟩])),
          by rw [hi'_eq, smul_add]⟩),
      by rw [hv'_eq, smul_add]⟩

private lemma exists_testSignal_const_circuitImpedance
    {R_tail G_shunt : L2Signal → Set L2Signal}
    (hR_tail : R_tail = sectorResistorL2 1 ∨ R_tail = tanhPlusIdResistorL2 ∨
      R_tail = unitSatResistorL2)
    (hG_shunt : G_shunt = rcFilterAdmittanceL2 ∨ G_shunt = unitConductanceL2) (m : ℕ) :
    ∃ (fi fv : ℝ → ℝ) (hfi : IsTestSignalVI fi) (hfv : IsTestSignalVI fv),
      (isTestSignalVI_memLp hfi).toLp fi ≠ 0 ∧
      (isTestSignalVI_memLp hfv).toLp fv ∈
        circuitImpedance (fun _ ↦ R_tail) (fun _ ↦ G_shunt) m ((isTestSignalVI_memLp hfi).toLp fi) ∧
      (isTestSignalVI_memLp hfv).toLp fv ≠ 0 ∧
      0 < ⟪(isTestSignalVI_memLp hfi).toLp fi, (isTestSignalVI_memLp hfv).toLp fv⟫_ℝ := by
  obtain ⟨hR_sec, hR0, _, _, _⟩ := series_resistor_props hR_tail
  obtain ⟨b, hb_test, hb_ne, hb_ip⟩ := bump_isTestSignalVI
  suffices hcore : ∃ (sh : Bool) (fi fv : ℝ → ℝ) (hfi : IsTestSignalVI fi) (hfv : IsTestSignalVI fv)
      (δ : ℝ), 0 < δ ∧ (isTestSignalVI_memLp hfi).toLp fi ≠ 0 ∧
      (isTestSignalVI_memLp hfv).toLp fv ≠ 0 ∧
      0 < ⟪(isTestSignalVI_memLp hfi).toLp fi, (isTestSignalVI_memLp hfv).toLp fv⟫_ℝ ∧
      ∀ c : ℝ, (if sh then 0 < c ∧ c ≤ δ else c = 1) →
        c • (isTestSignalVI_memLp hfv).toLp fv ∈
          circuitImpedance (fun _ ↦ R_tail) (fun _ ↦ G_shunt) m
            (c • (isTestSignalVI_memLp hfi).toLp fi) by
    obtain ⟨sh, fi, fv, hfi, hfv, δ, hδ, hi_ne, hv_ne, hip, hm⟩ := hcore
    let c₀ : ℝ := if sh then δ else 1
    have hc₀_pos : 0 < c₀ := by cases sh <;> [exact one_pos; exact hδ]
    have hc₀ : if sh then 0 < c₀ ∧ c₀ ≤ δ else c₀ = 1 := by
      cases sh <;> [exact rfl; exact ⟨hδ, le_rfl⟩]
    refine ⟨c₀ • fi, c₀ • fv, ⟨hfi.1.const_smul c₀, fun t ht ↦ by simp [hfi.2 t ht]⟩,
      ⟨hfv.1.const_smul c₀, fun t ht ↦ by simp [hfv.2 t ht]⟩, ?_, ?_, ?_, ?_⟩
    · rw [(isTestSignalVI_memLp hfi).toLp_const_smul c₀]; exact smul_ne_zero hc₀_pos.ne' hi_ne
    · rw [(isTestSignalVI_memLp hfi).toLp_const_smul c₀,
        (isTestSignalVI_memLp hfv).toLp_const_smul c₀]; exact hm c₀ hc₀
    · rw [(isTestSignalVI_memLp hfv).toLp_const_smul c₀]; exact smul_ne_zero hc₀_pos.ne' hv_ne
    · rw [(isTestSignalVI_memLp hfi).toLp_const_smul c₀,
        (isTestSignalVI_memLp hfv).toLp_const_smul c₀, real_inner_smul_left, real_inner_smul_right]
      exact mul_pos hc₀_pos (mul_pos hc₀_pos hip)
  have hsmall : ∀ (hId : R_tail = sectorResistorL2 1 ∨ R_tail = unitSatResistorL2)
      (fi : ℝ → ℝ) (hfi : IsTestSignalVI fi), ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ c : ℝ, 0 < c ∧ c ≤ δ₁ →
        c • (isTestSignalVI_memLp hfi).toLp fi ∈ R_tail (c • (isTestSignalVI_memLp hfi).toLp fi) :=
    fun hId fi hfi ↦ by
    rcases hId with rfl | rfl
    · exact ⟨1, one_pos, fun c _ ↦ by simp⟩
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hfi.1.continuous.continuousOn
      let M := max C 1; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      refine ⟨1 / M, div_pos one_pos hM, fun c hc ↦ ?_⟩
      rw [← (isTestSignalVI_memLp hfi).toLp_const_smul c, unitSatResistorL2_def,
        mem_l2NemytskiiOp_iff]
      filter_upwards [((isTestSignalVI_memLp hfi).const_smul c).coeFn_toLp] with t ht
      have hbd : |fi t| ≤ M := if hm : t ∈ Set.Icc (5 / 4 : ℝ) (7 / 4) then
        (hC t hm).trans (le_max_left C 1) else by rw [hfi.2 t hm, abs_zero]; positivity
      rw [ht, Pi.smul_apply, smul_eq_mul, unitSatFun_eq_self_of_abs_le_one (by
        rw [abs_mul, abs_of_pos hc.1]
        exact (mul_le_mul hc.2 hbd (abs_nonneg _)
          (by positivity)).trans_eq (div_mul_cancel₀ 1 hM.ne'))]
  rcases hR_tail with rfl | rfl | rfl
  · obtain ⟨δb, hδb, hRb⟩ := hsmall (Or.inl rfl) b hb_test
    exact ⟨true, exists_testSignal_const_circuitImpedance_core true hR_sec hR0 hG_shunt
      (fun fi hfi ↦ let ⟨δ₁, hδ₁, h⟩ := hsmall (Or.inl rfl) fi hfi; ⟨fi, hfi, δ₁, hδ₁, h⟩)
      ⟨b, b, hb_test, hb_test, δb, hδb, hb_ne, hb_ne, hb_ip, hRb⟩ m⟩
  · have hR_step : ∀ (fi : ℝ → ℝ) (hfi : IsTestSignalVI fi),
        ∃ (fR : ℝ → ℝ) (hfR : IsTestSignalVI fR) (δ₁ : ℝ), 0 < δ₁ ∧
          ∀ c : ℝ, (if false then 0 < c ∧ c ≤ δ₁ else c = 1) →
            c • (isTestSignalVI_memLp hfR).toLp fR ∈
              tanhPlusIdResistorL2 (c • (isTestSignalVI_memLp hfi).toLp fi) := fun fi hfi ↦ by
      let fR := tanhPlusIdResistorFun ∘ fi
      have hfR : IsTestSignalVI fR := ⟨contDiff_tanhPlusIdResistorFun_vi.comp hfi.1,
        fun t ht ↦ by simp [fR, hfi.2 t ht, tanhPlusIdResistorFun_zero]⟩
      refine ⟨fR, hfR, 1, one_pos, fun c (hc : c = 1) ↦ ?_⟩
      subst hc; simp only [one_smul, tanhPlusIdResistorL2_def, mem_l2NemytskiiOp_iff]
      filter_upwards [(isTestSignalVI_memLp hfi).coeFn_toLp,
        (isTestSignalVI_memLp hfR).coeFn_toLp] with t h1 h2; rw [h1, h2]; rfl
    obtain ⟨fRb, hfRb, δb, hδb, hRb⟩ := hR_step b hb_test
    have hip_b : 0 < ⟪(isTestSignalVI_memLp hb_test).toLp b,
        (isTestSignalVI_memLp hfRb).toLp fRb⟫_ℝ := by
      have h :=
        satisfiesHilbertSectorBound_tanhPlusIdResistorL2.isInputStrictlyIncrementallyPositive
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (hRb 1 rfl) zero_mem_tanhPlusIdResistorL2_zero
      rw [one_smul, one_smul, sub_zero, sub_zero] at h
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hb_ne)]
    exact ⟨false, exists_testSignal_const_circuitImpedance_core false hR_sec hR0 hG_shunt
      hR_step ⟨b, fRb, hb_test, hfRb, δb, hδb, hb_ne, fun h0 ↦ by
        rw [h0, inner_zero_right] at hip_b; exact lt_irrefl 0 hip_b, hip_b, hRb⟩ m⟩
  · obtain ⟨δb, hδb, hRb⟩ := hsmall (Or.inr rfl) b hb_test
    exact ⟨true, exists_testSignal_const_circuitImpedance_core true hR_sec hR0 hG_shunt
      (fun fi hfi ↦ let ⟨δ₁, hδ₁, h⟩ := hsmall (Or.inr rfl) fi hfi; ⟨fi, hfi, δ₁, hδ₁, h⟩)
      ⟨b, b, hb_test, hb_test, δb, hδb, hb_ne, hb_ne, hb_ip, hRb⟩ m⟩

private lemma exists_nonzero_series_circuit_aux
    {R₀ R_tail G_shunt : L2Signal → Set L2Signal}
    (hR₀ : R₀ = sectorResistorL2 1 ∨ R₀ = tanhPlusIdResistorL2 ∨ R₀ = unitSatResistorL2)
    (hR_tail : R_tail = sectorResistorL2 1 ∨ R_tail = tanhPlusIdResistorL2 ∨
      R_tail = unitSatResistorL2)
    (hG_shunt : G_shunt = rcFilterAdmittanceL2 ∨ G_shunt = unitConductanceL2) (m : ℕ) :
    ∃ i v : L2Signal, i ≠ 0 ∧
      v ∈ circuitImpedance (fun j ↦ if j = 0 then R₀ else R_tail) (fun _ ↦ G_shunt) m i ∧
      v ≠ 0 := by
  let R : ℕ → L2Signal → Set L2Signal := fun j ↦ if j = 0 then R₀ else R_tail
  let G : ℕ → L2Signal → Set L2Signal := fun _ ↦ G_shunt
  obtain ⟨hR₀_sec, hR0_0, _, hR₀_dom, v₀, hv₀, hip₀⟩ := series_resistor_props hR₀
  obtain ⟨hR_sec, hR_0, _, hR_dom, _⟩ := series_resistor_props hR_tail
  rcases m with _ | _ | k
  · exact ⟨unitPulseL2Signal, v₀, unitPulseL2Signal_ne_zero, by simpa [circuitImpedance_zero, R],
      fun h0 ↦ by rw [h0, inner_zero_right] at hip₀; exact lt_irrefl 0 hip₀⟩
  · obtain ⟨v₁, hv₁⟩ := MonotoneOperator.mem_effectiveDomain_iff.mp
      (hR_dom ▸ Set.mem_univ unitPulseL2Signal)
    have hip₁ : 0 ≤ ⟪unitPulseL2Signal, v₁⟫_ℝ := by
      simpa only [sub_zero, zero_mul] using
        hR_sec.isInputStrictlyIncrementallyPositive zero_le_one hv₁ hR_0
    refine ⟨unitPulseL2Signal, v₀ + v₁, unitPulseL2Signal_ne_zero, ?_, fun h0 ↦ by
      have htot : ⟪unitPulseL2Signal, v₀ + v₁⟫_ℝ =
          ⟪unitPulseL2Signal, v₀⟫_ℝ + ⟪unitPulseL2Signal, v₁⟫_ℝ := inner_add_right _ _ _
      rw [h0, inner_zero_right] at htot; linarith⟩
    rw [circuitImpedance_one, MonotoneOperator.mem_opAdd_iff]; exact ⟨v₀, hv₀, v₁, hv₁, rfl⟩
  · obtain ⟨fi, fv, hfi, hfv, _, hv_mem, hv_ne, hip⟩ :=
      exists_testSignal_const_circuitImpedance hR_tail hG_shunt (k + 1)
    let i_Z := (isTestSignalVI_memLp hfi).toLp fi; let v_Z := (isTestSignalVI_memLp hfv).toLp fv
    have hZ_eq : circuitImpedance (fun j ↦ R (j + 1)) (fun j ↦ G (j + 1)) (k + 1) =
        circuitImpedance (fun _ ↦ R_tail) (fun _ ↦ G_shunt) (k + 1) := by
      rw [show (fun j ↦ R (j + 1)) = fun _ ↦ R_tail from funext fun j ↦ by simp [R]]
    obtain ⟨i_G, hi_G, hG_ip⟩ : ∃ i_G ∈ G_shunt v_Z, ⟪v_Z, i_G⟫_ℝ = ‖v_Z‖ ^ 2 := by
      rcases hG_shunt with rfl | rfl
      · exact ⟨_, isTestSignalVI_toLp_mem_rc hfv, by
          simpa only [sub_zero] using inner_rcFilterAdmittanceL2_eq_norm_sq
            (isTestSignalVI_toLp_mem_rc hfv) zero_mem_rcFilterAdmittanceL2_zero⟩
      · exact ⟨v_Z, by simp, real_inner_self_eq_norm_sq _⟩
    let i_port := i_G + i_Z
    have hip_port : 0 < ⟪v_Z, i_port⟫_ℝ := by
      have hcomm : ⟪v_Z, i_Z⟫_ℝ = ⟪i_Z, v_Z⟫_ℝ := real_inner_comm i_Z v_Z
      change 0 < ⟪v_Z, i_G + i_Z⟫_ℝ; rw [inner_add_right, hG_ip, hcomm]
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hv_ne)]
    obtain ⟨v_R0, hv_R0⟩ := MonotoneOperator.mem_effectiveDomain_iff.mp
      (hR₀_dom ▸ Set.mem_univ i_port)
    have hip_R0 : 0 ≤ ⟪i_port, v_R0⟫_ℝ := by
      simpa only [sub_zero, zero_mul] using
        hR₀_sec.isInputStrictlyIncrementallyPositive zero_le_one hv_R0 hR0_0
    let v_port := v_R0 + v_Z
    have hv_port_ip : 0 < ⟪i_port, v_port⟫_ℝ := by
      have hcomm : ⟪i_port, v_Z⟫_ℝ = ⟪v_Z, i_port⟫_ℝ := real_inner_comm v_Z i_port
      change 0 < ⟪i_port, v_R0 + v_Z⟫_ℝ; rw [inner_add_right, hcomm]; linarith
    refine ⟨i_port, v_port, fun h0 ↦ by
        rw [h0, inner_zero_right] at hip_port; exact lt_irrefl 0 hip_port,
      ?_, fun h0 ↦ by rw [h0, inner_zero_right] at hv_port_ip; exact lt_irrefl 0 hv_port_ip⟩
    change v_port ∈ circuitImpedance R G (k + 2) i_port
    rw [circuitImpedance_add_two, hZ_eq, seriesParallelStep_def, MonotoneOperator.mem_opAdd_iff]
    exact ⟨v_R0, hv_R0, v_Z, MonotoneOperator.mem_opInv_iff.mpr
      (MonotoneOperator.mem_opAdd_iff.mpr ⟨i_G, hi_G, i_Z,
        MonotoneOperator.mem_opInv_iff.mpr hv_mem,
        rfl⟩), rfl⟩

/-- Figure 3 one-port series/parallel circuit `circuitImpedance R G n` and its truncation
`truncatedCircuitImpedance R G r` with linear (`sectorResistorL2 1`) or nonlinear
(`tanhPlusIdResistorL2`, `unitSatResistorL2`) port-closest series resistor `R 0` preserve strict
incremental positivity (Proposition 1) and admit nonzero dynamic `L2Signal` I/O pairs
(`paper.tex:736`). -/
theorem port_closest_linear_and_nonlinear_series_l2Signal
    {R₀ : L2Signal → Set L2Signal}
    (hR₀ : R₀ = sectorResistorL2 1 ∨ R₀ = tanhPlusIdResistorL2 ∨ R₀ = unitSatResistorL2)
    {R_tail : L2Signal → Set L2Signal}
    (hR_tail : R_tail = sectorResistorL2 1 ∨ R_tail = tanhPlusIdResistorL2 ∨
      R_tail = unitSatResistorL2)
    {G_shunt : L2Signal → Set L2Signal}
    (hG_shunt : G_shunt = rcFilterAdmittanceL2 ∨ G_shunt = unitConductanceL2)
    {n r : ℕ} (hr : r ≤ n) :
    let R : ℕ → L2Signal → Set L2Signal := fun j ↦ if j = 0 then R₀ else R_tail
    let G : ℕ → L2Signal → Set L2Signal := fun _ ↦ G_shunt
    IsStrictlyOutputPositive (circuitImpedance R G n) ∧
      IsStrictlyInputPositive (circuitAdmittance R G n) ∧
      IsStrictlyOutputPositive (truncatedCircuitImpedance R G r) ∧
      IsStrictlyInputPositive (truncatedCircuitAdmittance R G r) ∧
      (0 : L2Signal) ∈ circuitImpedance R G n 0 ∧
      (0 : L2Signal) ∈ truncatedCircuitImpedance R G r 0 ∧
      (∃ i v : L2Signal, i ≠ 0 ∧ v ∈ circuitImpedance R G n i ∧ v ≠ 0) ∧
      (∃ i v_hat : L2Signal, i ≠ 0 ∧ v_hat ∈ truncatedCircuitImpedance R G r i ∧ v_hat ≠ 0) := by
  intro R G
  have hR_out : ∀ j ≤ n, IsStrictlyOutputPositive (R j) := fun j _ ↦ by
    dsimp only [R]; split_ifs
    · exact (series_resistor_props hR₀).2.2.1
    · exact (series_resistor_props hR_tail).2.2.1
  have hG_in : ∀ j < n - 1, IsStrictlyInputPositive (G j) := fun _ _ ↦ by
    rcases hG_shunt with rfl | rfl <;> exact ⟨1, one_pos, by
      first | exact isInputStrictlyIncrementallyPositive_rcFilterAdmittanceL2 |
        exact isInputStrictlyIncrementallyPositive_unitConductanceL2⟩
  have hR_zero : ∀ j, (0 : L2Signal) ∈ R j 0 := fun j ↦ by
    dsimp only [R]; split_ifs
    · exact (series_resistor_props hR₀).2.1
    · exact (series_resistor_props hR_tail).2.1
  have hG_zero : ∀ j, (0 : L2Signal) ∈ G j 0 := fun _ ↦ by
    rcases hG_shunt with rfl | rfl <;>
      first | exact zero_mem_rcFilterAdmittanceL2_zero | exact zero_mem_unitConductanceL2_zero
  obtain ⟨hCn_out, hCn_in⟩ := strictIncrementalPositivity_circuit_l2Signal hR_out hG_in
  obtain ⟨hCr_out, hCr_in⟩ := strictIncrementalPositivity_truncatedCircuit_l2Signal hr hR_out hG_in
  exact ⟨hCn_out, hCn_in, hCr_out, hCr_in,
    zero_mem_circuitImpedance_zero hR_zero hG_zero n,
    zero_mem_circuitImpedance_zero hR_zero hG_zero r,
    exists_nonzero_series_circuit_aux hR₀ hR_tail hG_shunt n,
    exists_nonzero_series_circuit_aux hR₀ hR_tail hG_shunt r⟩

/-! ### 5. Voltage-to-Current ($v$-$i$) Admittance Realization (`paper.tex:344-346, 737-738`) -/

/-- Voltage-to-current ($v$-$i$) admittance realization on `L2Signal` (`paper.tex:737-738`):
for any lattice order `n`, `latticeAdmittance rcFilterAdmittanceL2 tanhPlusIdResistorL2 n`
satisfies the coercive half-plane SRG bound, the exact vertical-strip finite SRG bound when
`n = m + 1`, equilibrium at zero, and admits a nonzero dynamic `(v, i)` pair. -/
theorem admittance_nonvacuity_dynamic_rc_tanh_l2Signal (m : ℕ) :
    let G_RC := rcFilterAdmittanceL2
    let R := tanhPlusIdResistorL2
    let Y_0 := latticeAdmittance G_RC R m
    let Y_succ := latticeAdmittance G_RC R (m + 1)
    MonotoneOperator.srg Y_0 ⊆ coerciveHalfPlaneRegion (latticeSecantGain 1 m)⁻¹ ∧
      MonotoneOperator.finiteSRG Y_succ ⊆
        {z : ℂ | 1 + (1 + latticeSecantGain 1 m)⁻¹ ≤ z.re ∧ z.re ≤ 1 + (1 / 2 : ℝ)⁻¹} ∧
      (0 : L2Signal) ∈ Y_0 0 ∧ (0 : L2Signal) ∈ Y_succ 0 ∧
      (∃ v i : L2Signal, v ≠ 0 ∧ i ∈ Y_0 v ∧ i ≠ 0) ∧
      (∃ v i : L2Signal, v ≠ 0 ∧ i ∈ Y_succ v ∧ i ≠ 0) := by
  intro G_RC R Y_0 Y_succ
  obtain ⟨i₀, v₀, hi₀_ne, hv₀_mem, hv₀_ne⟩ :=
    exists_nonzero_dynamic_generalLatticeImpedance_l2Signal (fun _ ↦ G_RC) (fun _ ↦ Or.inl rfl) m
  obtain ⟨i₁, v₁, hi₁_ne, hv₁_mem, hv₁_ne⟩ :=
    exists_nonzero_dynamic_generalLatticeImpedance_l2Signal (fun _ ↦ G_RC) (fun _ ↦ Or.inl rfl)
      (m + 1)
  refine ⟨srg_latticeAdmittance_subset_coerciveHalfPlaneRegion zero_le_one
      srg_rcFilterAdmittanceL2_subset srg_tanhPlusIdResistorL2_subset_secant m,
    finiteSRG_latticeAdmittance_subset_verticalStrip (by norm_num) (by norm_num)
      finiteSRG_rcFilterAdmittanceL2_subset srg_tanhPlusIdResistorL2_subset_diam m,
    zero_mem_latticeImpedance_zero zero_mem_rcFilterAdmittanceL2_zero
      zero_mem_tanhPlusIdResistorL2_zero m,
    zero_mem_latticeImpedance_zero zero_mem_rcFilterAdmittanceL2_zero
      zero_mem_tanhPlusIdResistorL2_zero (m + 1),
    ⟨v₀, i₀, hv₀_ne, hv₀_mem, hi₀_ne⟩, ⟨v₁, i₁, hv₁_ne, hv₁_mem, hi₁_ne⟩⟩

/-- Truncated voltage-to-current ($v$-$i$) admittance realization and error bounds on `L2Signal`
(`paper.tex:344-346, 737-738`) for `Y := latticeAdmittance rcFilterAdmittanceL2
tanhPlusIdResistorL2 (m + 1)` and `Y_hat := capacitorTruncatedLatticeAdmittance
rcFilterAdmittanceL2 unitConductanceL2 tanhPlusIdResistorL2 (m + 1) r`. -/
theorem truncated_admittance_nonvacuity_dynamic_rc_tanh_l2Signal (m r : ℕ) :
    let G_RC := rcFilterAdmittanceL2
    let G_lin := unitConductanceL2
    let R := tanhPlusIdResistorL2
    let Y := latticeAdmittance G_RC R (m + 1)
    let Y_hat := capacitorTruncatedLatticeAdmittance G_RC G_lin R (m + 1) r
    let M := (1 / 2 : ℝ)⁻¹ - (1 + latticeSecantGain 1 m)⁻¹
    MonotoneOperator.srg Y ⊆ coerciveHalfPlaneRegion (latticeSecantGain 1 (m + 1))⁻¹ ∧
      MonotoneOperator.srg Y_hat ⊆ coerciveHalfPlaneRegion (latticeSecantGain 1 (m + 1))⁻¹ ∧
      MonotoneOperator.finiteSRG Y ⊆
        {z : ℂ | 1 + (1 + latticeSecantGain 1 m)⁻¹ ≤ z.re ∧ z.re ≤ 1 + (1 / 2 : ℝ)⁻¹} ∧
      MonotoneOperator.finiteSRG Y_hat ⊆
        {z : ℂ | 1 + (1 + latticeSecantGain 1 m)⁻¹ ≤ z.re ∧ z.re ≤ 1 + (1 / 2 : ℝ)⁻¹} ∧
      IsInputStrictlyIncrementallyPositive (latticeSecantGain 1 (m + 1))⁻¹ Y ∧
      IsInputStrictlyIncrementallyPositive (latticeSecantGain 1 (m + 1))⁻¹ Y_hat ∧
      (0 : L2Signal) ∈ Y 0 ∧ (0 : L2Signal) ∈ Y_hat 0 ∧
      (zeroInputErrorGain Y Y_hat ≤ incrementalErrorGain Y Y_hat ∧
        incrementalErrorGain Y Y_hat ≤ M) ∧
      (∀ ⦃v i i_hat : L2Signal⦄, i ∈ Y v → i_hat ∈ Y_hat v → ‖i - i_hat‖ ≤ M * ‖v‖) ∧
      (∃ v i : L2Signal, v ≠ 0 ∧ i ∈ Y v ∧ i ≠ 0) ∧
      (∃ v i_hat : L2Signal, v ≠ 0 ∧ i_hat ∈ Y_hat v ∧ i_hat ≠ 0) := by
  intro G_RC G_lin R Y Y_hat M
  have hb := lattice_admittance_truncation_error_gain_bounds (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) isAtMostSingleValued_rcFilterAdmittanceL2
    srg_rcFilterAdmittanceL2_subset srg_unitConductanceL2_subset
    srg_tanhPlusIdResistorL2_subset_diam zero_mem_rcFilterAdmittanceL2_zero
    zero_mem_unitConductanceL2_zero zero_mem_tanhPlusIdResistorL2_zero m r
  obtain ⟨i₀, v₀, hi₀_ne, hv₀_mem, hv₀_ne⟩ :=
    exists_nonzero_dynamic_generalLatticeImpedance_l2Signal (fun _ ↦ G_RC) (fun _ ↦ Or.inl rfl)
      (m + 1)
  obtain ⟨i₁, v₁, hi₁_ne, hv₁_mem, hv₁_ne⟩ :=
    exists_nonzero_dynamic_generalLatticeImpedance_l2Signal
      (fun k ↦ if k < (m + 1) - r then G_lin else G_RC)
      (fun k ↦ by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]) (m + 1)
  refine ⟨srg_latticeAdmittance_subset_coerciveHalfPlaneRegion zero_le_one
      srg_rcFilterAdmittanceL2_subset srg_tanhPlusIdResistorL2_subset_secant (m + 1),
    srg_capacitorTruncatedLatticeAdmittance_subset_coerciveHalfPlaneRegion zero_le_one
      srg_rcFilterAdmittanceL2_subset srg_unitConductanceL2_subset
      srg_tanhPlusIdResistorL2_subset_secant (m + 1) r,
    finiteSRG_latticeAdmittance_subset_verticalStrip (by norm_num) (by norm_num)
      finiteSRG_rcFilterAdmittanceL2_subset srg_tanhPlusIdResistorL2_subset_diam m,
    finiteSRG_capacitorTruncatedLatticeAdmittance_subset_verticalStrip (by norm_num) (by norm_num)
      finiteSRG_rcFilterAdmittanceL2_subset finiteSRG_unitConductanceL2_subset
      srg_tanhPlusIdResistorL2_subset_diam m r,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2,
    ⟨v₀, i₀, hv₀_ne, hv₀_mem, hi₀_ne⟩, ⟨v₁, i₁, hv₁_ne, hv₁_mem, hi₁_ne⟩⟩

end Papers.arxiv_2204_01434
