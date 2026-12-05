module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Equilibria in
   Electrochemistry and Maximal Rates of Reaction", arXiv:2209.12363,
   https://arxiv.org/abs/2209.12363. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Papers.arxiv_2209_12363.Defs
public import Papers.arxiv_2209_12363.IdealThermo
public import Papers.arxiv_2209_12363.Paths
public import Papers.arxiv_2209_12363.IdealErrorAndRates
public import Papers.arxiv_2209_12363.NonConstantEnthalpy
public import Papers.arxiv_2209_12363.LoopCompatibility

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

Concrete non-degenerate thermodynamic, reaction-path, Kirchhoff, and electrochemical witnesses
verifying joint satisfiability of the main theorem hypotheses in `Papers.arxiv_2209_12363`
under standard Lean axioms.

## Main declarations

* `witnessStoich`, `witnessQuotient`, `witnessExtentDeriv`: 3-species mixed-sign stoichiometry
  `![-1, 2, -1]` and non-ideal quotient/extent-derivative system.
* `witness_firstLaw_and_idealError_eqlines`, `witness_isFeasiblePath_and_chemEq`,
  `witness_straightLine_and_dynamicEq`, `witness_solventFeasiblePath`,
  `witness_maximalReaction_curve`, `witness_compatMatrix_kernel`,
  `witness_nonconstEnthalpy_gibbsHelmholtz`, `witness_nonconstEnthalpy_eqlines_limits`,
  `witness_electrochem_cell`: joint witnesses across all core thermodynamic, rate, enthalpy,
  loop-compatibility, and electrochemical models.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval Matrix

namespace Papers.arxiv_2209_12363

-- ## Section 13: Joint Intended-Domain Non-Vacuity Witnesses

section JointWitnesses

/-- Concrete mixed-sign stoichiometry `[-1, 2, -1]` for 3-species thermodynamic witnesses. -/
def witnessStoich : Fin 3 → ℝ := ![-1, 2, -1]

/-- Concrete non-ideal activity quotient `exp ((3 * log P - P) / T)` with nonzero `eps = 3`. -/
noncomputable def witnessQuotient (T P : ℝ) : ℝ := Real.exp ((3 * Real.log P - P) / T)

/-- Concrete extent derivative `5 + 3 * log P - 2 * T` matching `witnessQuotient`. -/
noncomputable def witnessExtentDeriv (T P : ℝ) : ℝ := 5 + 3 * Real.log P - 2 * T

/-- Concrete 3-species thermodynamic potential `gibbsEnergy wU wV wS` satisfying the first law and
`idealError_eqlines_eps_ne_zero` with nonzero `eps = 3`, `β = -2`, and `ε P = P`. -/
theorem witness_firstLaw_and_idealError_eqlines :
    let wU : ℝ × ℝ × (Fin 3 → ℝ) → ℝ := fun p ↦ (5 / 2 + (3 / 2) * Real.log p.2.1 - 3 / 2) * p.2.2 1
    let wV : ℝ × ℝ × (Fin 3 → ℝ) → ℝ := fun p ↦ (3 / (2 * p.2.1)) * p.2.2 1
    let wS : ℝ × ℝ × (Fin 3 → ℝ) → ℝ := fun p ↦ p.2.2 1
    (∀ T > 0, ∀ P > 0, ∀ n₀ : Fin 3 → ℝ, ∀ ξ : ℝ,
      HasDerivAt (fun t ↦ wU (t, P, n₀)) (T * 0 - P * 0) T ∧
      HasDerivAt (fun p ↦ wU (T, p, n₀)) (T * 0 - P * (-(3 / (2 * P ^ 2)) * n₀ 1)) P ∧
      extentDeriv (gibbsEnergy wU wV wS) witnessStoich T P n₀ ξ = witnessExtentDeriv T P) ∧
    (0 = (0 : ℝ) ∧ 5 + (3 : ℝ) * Real.log 1 = 5 ∧ (-2 : ℝ) = ((5 - 2 * 1) - 5) / 1 ∧
      (∀ T₂ > 0, ∀ P' > 0,
        witnessQuotient T₂ P' = Real.exp ((3 * Real.log (P' / 1) - P') / (1 * T₂)))) := by
  intro wU wV wS
  refine ⟨fun T hT P hP n₀ ξ ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using hasDerivAt_const T ((5 / 2 + (3 / 2) * Real.log P - 3 / 2) * n₀ 1)
  · have hl := (((Real.hasDerivAt_log hP.ne').const_mul (3 / 2 : ℝ)).const_add (5 / 2 : ℝ))
      |>.sub_const (3 / 2 : ℝ)
    exact (hl.mul_const (n₀ 1)).congr_deriv (by field_simp [hP.ne']; ring)
  · have hfun : (fun t ↦ gibbsEnergy wU wV wS (T, P, fun i ↦ n₀ i + t * witnessStoich i)) =
        fun t ↦ ((5 + 3 * Real.log P) / 2 - T) * (n₀ 1 + 2 * t) := funext fun t ↦ by
      simp only [gibbsEnergy_apply, wU, wV, wS, witnessStoich, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      field_simp [hP.ne']; ring
    rw [extentDeriv_def, hfun]
    have hd := (((hasDerivAt_id' ξ).const_mul 2).const_add (n₀ 1)).const_mul
      ((5 + 3 * Real.log P) / 2 - T)
    simpa [witnessExtentDeriv] using hd.deriv.trans (by ring)
  · exact idealError_eqlines_eps_ne_zero (dGdξ := witnessExtentDeriv) (Q := witnessQuotient)
      (dG₀ := fun T ↦ 5 - 2 * T) (dS₀ := fun _ ↦ 2) (ε := id) (lam := 5) (eps := 3) (β := -2)
      (sig := 0) (dH₀ := 5) (R := 1) (P₀ := 1) (T₁ := 1) one_ne_zero one_pos one_pos
      (fun T _ P _ ↦ by simp [witnessExtentDeriv]; ring) (fun T _ ↦ by simp [witnessQuotient])
      (fun T _ P _ ↦ Real.exp_pos _)
      (fun T hT P _ ↦ by
        simp [witnessExtentDeriv, witnessQuotient, Real.log_exp]; field_simp [hT.ne']; ring)
      (fun T _ ↦ ((hasDerivAt_const T 5).fun_sub ((hasDerivAt_id' T).const_mul 2)).congr_deriv
        (by ring))
      (fun T _ ↦ by ring)

/-- Concrete non-constant feasible & chemical-equilibrium path inhabiting `IsFeasiblePath` and
`IsChemicalEquilibriumPath` for 3 species with mixed-sign stoichiometry `witnessStoich`. -/
theorem witness_isFeasiblePath_and_chemEq :
    let T_eq : ℝ → ℝ := fun t ↦ 1 + t
    let P_eq : ℝ → ℝ := fun t ↦ Real.exp ((2 * (1 + t) - 5) / 3)
    let r_eq : ℝ → ℝ := fun t ↦ Real.exp ((3 * Real.log (P_eq t) - P_eq t) / (2 * T_eq t))
    let ξ_eq : ℝ → ℝ := fun t ↦ (r_eq t - 1) / (r_eq t + 2)
    let γ_eq : ℝ → ℝ × ℝ × (Fin 3 → ℝ) :=
      fun t ↦ (T_eq t, P_eq t, ![1 - ξ_eq t, 1 + 2 * ξ_eq t, 1 - ξ_eq t])
    IsFeasiblePath witnessStoich witnessQuotient γ_eq ∧
      IsChemicalEquilibriumPath witnessExtentDeriv witnessStoich witnessQuotient γ_eq := by
  intro T_eq P_eq r_eq ξ_eq γ_eq
  have hT_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < T_eq t := fun t ht ↦ by dsimp [T_eq]; linarith [ht.1]
  have hP_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < P_eq t := fun t _ ↦ Real.exp_pos _
  have hr_pos : ∀ t : ℝ, 0 < r_eq t := fun t ↦ Real.exp_pos _
  have hr_sq : ∀ t : ℝ, r_eq t ^ 2 = witnessQuotient (T_eq t) (P_eq t) := fun t ↦ by
    dsimp [r_eq, witnessQuotient]; rw [← Real.exp_nat_mul]; congr 1; push_cast
    by_cases hT : T_eq t = 0
    · simp [hT]
    · field_simp [hT]
  have hT_diff : DifferentiableOn ℝ T_eq (Icc 0 1) :=
    (differentiableOn_const 1).add differentiableOn_id
  have hP_diff : DifferentiableOn ℝ P_eq (Icc 0 1) := fun t ht ↦
    (((((differentiableWithinAt_const 1).add differentiableWithinAt_id).const_mul 2).sub_const
      5).div_const 3).exp
  have hr_diff : DifferentiableOn ℝ r_eq (Icc 0 1) := fun t ht ↦
    (((((hP_diff t ht).log (hP_pos t ht).ne').const_mul 3).sub (hP_diff t ht)).div
      ((hT_diff t ht).const_mul 2) (mul_ne_zero two_ne_zero (hT_pos t ht).ne')).exp
  have hξ_diff : DifferentiableOn ℝ ξ_eq (Icc 0 1) := fun t ht ↦
    ((hr_diff t ht).sub_const 1).div ((hr_diff t ht).add_const 2) (by linarith [hr_pos t])
  have h1_eq : ∀ t, 1 - ξ_eq t = 3 / (r_eq t + 2) := fun t ↦ by
    have h2r : r_eq t + 2 ≠ 0 := by linarith [hr_pos t]
    dsimp [ξ_eq]; field_simp [h2r]; ring
  have h2_eq : ∀ t, 1 + 2 * ξ_eq t = 3 * r_eq t / (r_eq t + 2) := fun t ↦ by
    have h2r : r_eq t + 2 ≠ 0 := by linarith [hr_pos t]
    dsimp [ξ_eq]; field_simp [h2r]; ring
  have hn_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 3, 0 < (γ_eq t).2.2 i := fun t _ i ↦ by
    have hr := hr_pos t
    fin_cases i
    · change 0 < 1 - ξ_eq t; rw [h1_eq t]; positivity
    · change 0 < 1 + 2 * ξ_eq t; rw [h2_eq t]; positivity
    · change 0 < 1 - ξ_eq t; rw [h1_eq t]; positivity
  have hγ_diff : DifferentiableOn ℝ γ_eq (Icc 0 1) := fun t ht ↦
    (hT_diff t ht).prodMk ((hP_diff t ht).prodMk (differentiableWithinAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact (differentiableWithinAt_const 1).sub (hξ_diff t ht)
      · exact (differentiableWithinAt_const 1).add ((hξ_diff t ht).const_mul 2)
      · exact (differentiableWithinAt_const 1).sub (hξ_diff t ht)))
  have hrate : ∀ t ∈ Icc (0 : ℝ) 1, ∃ ξ' : ℝ,
      ∀ i, derivWithin (fun s ↦ (γ_eq s).2.2 i) (Icc 0 1) t = witnessStoich i * ξ' :=
    fun t ht ↦ ⟨derivWithin ξ_eq (Icc 0 1) t, fun i ↦ by
      have hd := (hξ_diff t ht).hasDerivWithinAt
      have hud := uniqueDiffOn_Icc zero_lt_one t ht
      fin_cases i
      · have hc := ((hasDerivWithinAt_const t (Icc 0 1) 1).fun_sub hd).derivWithin hud
        simpa [γ_eq, witnessStoich] using hc
      · have hc := ((hasDerivWithinAt_const t (Icc 0 1) 1).fun_add (hd.const_mul 2)).derivWithin hud
        simpa [γ_eq, witnessStoich] using hc
      · have hc := ((hasDerivWithinAt_const t (Icc 0 1) 1).fun_sub hd).derivWithin hud
        simpa [γ_eq, witnessStoich] using hc⟩
  have hQ_eq : ∀ t ∈ Icc (0 : ℝ) 1, witnessQuotient (γ_eq t).1 (γ_eq t).2.1 =
      activityQuotient (moleFraction (γ_eq t).2.2) witnessStoich := fun t _ ↦ by
    have hmc : moleCount (γ_eq t).2.2 = 3 := by
      simp [γ_eq, moleCount_def, Fin.sum_univ_three]; ring
    have hxf : ∀ i : Fin 3, moleFraction (γ_eq t).2.2 i = (γ_eq t).2.2 i / 3 := fun i ↦ by
      rw [moleFraction_def, hmc]
    simp_rw [activityQuotient_def, Fin.prod_univ_three, hxf]
    simp only [γ_eq, witnessStoich, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h1_eq t, h2_eq t,
      Real.rpow_neg_one, Real.rpow_two]
    rw [← hr_sq t]
    have hr := (hr_pos t).ne'; have h2r : r_eq t + 2 ≠ 0 := by linarith [hr_pos t]
    field_simp [hr, h2r]
  have hfeas : IsFeasiblePath witnessStoich witnessQuotient γ_eq :=
    (isFeasiblePath_def _ _ _).mpr ⟨hγ_diff, fun t ht ↦ ⟨hT_pos t ht, hP_pos t ht, hn_pos t ht⟩,
      hrate, hQ_eq⟩
  refine ⟨hfeas, (isChemicalEquilibriumPath_def _ _ _ _).mpr ⟨hfeas, fun t _ ↦ ?_⟩⟩
  rw [isChemicalEquilibrium_def]; simp [γ_eq, witnessExtentDeriv, P_eq, Real.log_exp]; ring

/-- Concrete straight-line dynamic and quasi-chemical equilibrium path inhabiting
`IsStraightLineFeasiblePath` and `IsDynamicEquilibriumPath`. -/
theorem witness_straightLine_and_dynamicEq :
    let γ_str : ℝ → ℝ × ℝ × (Fin 3 → ℝ) := fun t ↦ (1, (1 - t) * 1 + t * 2, ![1, 1, 1])
    IsStraightLineFeasiblePath witnessStoich (fun _ _ ↦ 1) 1 1 2 γ_str ∧
      IsDynamicEquilibriumPath witnessStoich (fun _ _ ↦ 1) γ_str := by
  intro γ_str
  have h := eqlines_eps_eq_zero (dGdξ := fun T _ ↦ T - 1) (Q := fun _ _ ↦ 1)
    (dG₀ := fun T ↦ T - 1) (ν := witnessStoich) (n₀ := ![1, 1, 1]) (R := 1) (P₀ := 1)
    (P₁ := 2) (T₁ := 1) one_ne_zero one_pos two_pos one_pos (fun _ _ ↦ rfl) rfl
    (fun _ _ ↦ one_pos) (fun _ _ ↦ by simp) (fun i ↦ by fin_cases i <;> exact one_pos)
    (by simp [activityQuotient_def, moleFraction_def, moleCount_def, Fin.prod_univ_three,
      Fin.sum_univ_three, witnessStoich]; norm_num)
  obtain ⟨_, _, _, _, _⟩ := h
  have hP_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 - t) * (1 : ℝ) + t * 2 :=
    fun t ht ↦ by linarith [ht.1, ht.2]
  have hn_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 3, 0 < (γ_str t).2.2 i := fun _ _ i ↦ by
    fin_cases i <;> exact one_pos
  have hr0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 3,
      derivWithin (fun s ↦ (γ_str s).2.2 i) (Icc 0 1) t = 0 := fun t ht i ↦ by
    change derivWithin (fun _ ↦ (![(1 : ℝ), 1, 1] i)) (Icc 0 1) t = 0
    exact (hasDerivWithinAt_const t (Icc 0 1) _).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hfeas : IsFeasiblePath witnessStoich (fun _ _ ↦ 1) γ_str :=
    (isFeasiblePath_def _ _ _).mpr ⟨fun t _ ↦ (differentiableWithinAt_const 1).prodMk
      (((((differentiableWithinAt_const 1).sub differentiableWithinAt_id).mul_const 1).add
        (differentiableWithinAt_id.mul_const 2)).prodMk (differentiableWithinAt_const _)),
      fun t ht ↦ ⟨one_pos, hP_pos t ht, hn_pos t ht⟩,
      fun t ht ↦ ⟨0, fun i ↦ by rw [hr0 t ht i, mul_zero]⟩,
      fun _ _ ↦ by simp [γ_str, activityQuotient_def, moleFraction_def, moleCount_def,
        Fin.prod_univ_three, Fin.sum_univ_three, witnessStoich]; norm_num⟩
  exact ⟨(isStraightLineFeasiblePath_def _ _ _ _ _ _).mpr
    ⟨hfeas, rfl, by simp [γ_str], rfl, by simp [γ_str], fun _ _ ↦ rfl⟩,
    (isDynamicEquilibriumPath_def _ _ _).mpr ⟨hfeas, hr0⟩⟩

/-- Concrete solvent-feasible paths inhabiting `IsSolventFeasiblePath` for both
`includeSolvent = false` (`Fin 3`) and `includeSolvent = true` (`Fin 2`). -/
theorem witness_solventFeasiblePath :
    let T_eq : ℝ → ℝ := fun t ↦ 1 + t
    let P_eq : ℝ → ℝ := fun t ↦ Real.exp ((2 * (1 + t) - 5) / 3)
    let r_eq : ℝ → ℝ := fun t ↦ Real.exp ((3 * Real.log (P_eq t) - P_eq t) / (2 * T_eq t))
    let ξ_eq : ℝ → ℝ := fun t ↦ (r_eq t - 1) / (r_eq t + 2)
    let γ_false : ℝ → ℝ × ℝ × ℝ × (Fin 3 → ℝ) :=
      fun t ↦ (T_eq t, P_eq t, 10, ![1 - ξ_eq t, 1 + 2 * ξ_eq t, 1 - ξ_eq t])
    let q₂ : ℝ → ℝ := fun t ↦ witnessQuotient (T_eq t) (P_eq t)
    let ξ₂ : ℝ → ℝ := fun t ↦ ((6 / 5) * q₂ t - 1) / ((6 / 5) * q₂ t + 1)
    let γ_true : ℝ → ℝ × ℝ × ℝ × (Fin 2 → ℝ) :=
      fun t ↦ (T_eq t, P_eq t, 10, ![1 - ξ₂ t, 1 + ξ₂ t])
    IsSolventFeasiblePath false witnessStoich witnessQuotient γ_false ∧
      IsSolventFeasiblePath true ![-1, 1] witnessQuotient γ_true := by
  intro T_eq P_eq r_eq ξ_eq γ_false q₂ ξ₂ γ_true
  obtain ⟨hfeas, _⟩ := witness_isFeasiblePath_and_chemEq
  refine ⟨(isSolventFeasiblePath_def _ _ _ _).mpr ⟨?_, ?_, fun _ _ ↦ rfl, ?_, ?_⟩, ?_⟩
  · exact fun t ht ↦ (hfeas.1 t ht).fst.prodMk ((hfeas.1 t ht).snd.fst.prodMk
      ((differentiableWithinAt_const 10).prodMk (hfeas.1 t ht).snd.snd))
  · exact fun t ht ↦ ⟨(hfeas.2.1 t ht).1, (hfeas.2.1 t ht).2.1, by norm_num, (hfeas.2.1 t ht).2.2⟩
  · exact hfeas.2.2.1
  · intro t _
    have h2r : r_eq t + 2 ≠ 0 := by positivity
    have h1 : 1 - ξ_eq t = 3 / (r_eq t + 2) := by dsimp [ξ_eq]; field_simp [h2r]; ring
    have h2 : 1 + 2 * ξ_eq t = 3 * r_eq t / (r_eq t + 2) := by dsimp [ξ_eq]; field_simp [h2r]; ring
    have hmc : moleCount (γ_false t).2.2.2 = 3 := by
      simp [γ_false, moleCount_def, Fin.sum_univ_three]; ring
    have hsf : ∀ i : Fin 3, solventMoleFraction 10 (γ_false t).2.2.2 i =
        (γ_false t).2.2.2 i / 13 := fun i ↦ by rw [solventMoleFraction_def, hmc]; norm_num
    have hr_sq : r_eq t ^ 2 = witnessQuotient (T_eq t) (P_eq t) := by
      dsimp [r_eq, witnessQuotient]; rw [← Real.exp_nat_mul]; congr 1; push_cast
      by_cases hT : T_eq t = 0
      · simp [hT]
      · field_simp [hT]
    have h10 : (γ_false t).2.2.1 = 10 := rfl
    rw [show (if false then solventSelfFraction (γ_false t).2.2.1 (γ_false t).2.2.2 else (1 : ℝ)) =
        1 from rfl, one_mul]
    simp_rw [h10, activityQuotient_def, Fin.prod_univ_three, hsf]
    simp only [γ_false, witnessStoich, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h1, h2,
      Real.rpow_neg_one, Real.rpow_two]
    rw [← hr_sq]
    have hr := (Real.exp_pos ((3 * Real.log (P_eq t) - P_eq t) / (2 * T_eq t))).ne'
    field_simp [hr, h2r]
  · have hT_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < T_eq t := fun t ht ↦ by dsimp [T_eq]; linarith [ht.1]
    have hP_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < P_eq t := fun t _ ↦ Real.exp_pos _
    have hq_pos : ∀ t : ℝ, 0 < q₂ t := fun t ↦ Real.exp_pos _
    have hT_diff : DifferentiableOn ℝ T_eq (Icc 0 1) :=
      (differentiableOn_const 1).add differentiableOn_id
    have hP_diff : DifferentiableOn ℝ P_eq (Icc 0 1) := fun t ht ↦
      (((((differentiableWithinAt_const 1).add differentiableWithinAt_id).const_mul 2).sub_const
        5).div_const 3).exp
    have hq_diff : DifferentiableOn ℝ q₂ (Icc 0 1) := fun t ht ↦ by
      dsimp only [q₂, witnessQuotient]
      exact (((((hP_diff t ht).log (hP_pos t ht).ne').const_mul 3).sub (hP_diff t ht)).div
        (hT_diff t ht) (hT_pos t ht).ne').exp
    have hξ₂_diff : DifferentiableOn ℝ ξ₂ (Icc 0 1) := fun t ht ↦
      (((hq_diff t ht).const_mul (6 / 5 : ℝ)).sub_const 1).div
        (((hq_diff t ht).const_mul (6 / 5 : ℝ)).add_const 1) (by linarith [hq_pos t])
    have h1 : ∀ t, 1 - ξ₂ t = 2 / ((6 / 5) * q₂ t + 1) := fun t ↦ by
      have h5 : (6 : ℝ) * q₂ t + 5 ≠ 0 := by linarith [hq_pos t]
      dsimp [ξ₂]; field_simp [h5]; ring
    have h2 : ∀ t, 1 + ξ₂ t = 2 * ((6 / 5) * q₂ t) / ((6 / 5) * q₂ t + 1) := fun t ↦ by
      have h5 : (6 : ℝ) * q₂ t + 5 ≠ 0 := by linarith [hq_pos t]
      dsimp [ξ₂]; field_simp [h5]; ring
    refine (isSolventFeasiblePath_def _ _ _ _).mpr ⟨fun t ht ↦ (hT_diff t ht).prodMk
      ((hP_diff t ht).prodMk ((differentiableWithinAt_const 10).prodMk
        (differentiableWithinAt_pi.mpr fun i ↦ by
          fin_cases i
          · exact (differentiableWithinAt_const 1).sub (hξ₂_diff t ht)
          · exact (differentiableWithinAt_const 1).add (hξ₂_diff t ht)))),
      fun t ht ↦ ⟨hT_pos t ht, hP_pos t ht, by norm_num, fun i ↦ by
        have hq := hq_pos t
        fin_cases i
        · change 0 < 1 - ξ₂ t; rw [h1 t]; positivity
        · change 0 < 1 + ξ₂ t; rw [h2 t]; positivity⟩,
      fun _ _ ↦ rfl, fun t ht ↦ ⟨derivWithin ξ₂ (Icc 0 1) t, fun i ↦ by
        have hd := (hξ₂_diff t ht).hasDerivWithinAt
        have hud := uniqueDiffOn_Icc zero_lt_one t ht
        fin_cases i
        · simpa [γ_true] using ((hasDerivWithinAt_const t (Icc 0 1) 1).fun_sub hd).derivWithin hud
        · simp [γ_true, ((hasDerivWithinAt_const t (Icc 0 1) 1).fun_add hd).derivWithin hud]⟩,
      fun t _ ↦ ?_⟩
    have hmc : moleCount (γ_true t).2.2.2 = 2 := by
      simp [γ_true, moleCount_def, Fin.sum_univ_two]; ring
    have hsf : ∀ i : Fin 2, solventMoleFraction 10 (γ_true t).2.2.2 i =
        (γ_true t).2.2.2 i / 12 := fun i ↦ by rw [solventMoleFraction_def, hmc]; norm_num
    have hself : solventSelfFraction 10 (γ_true t).2.2.2 = 10 / 12 := by
      rw [solventSelfFraction_def, hmc]; norm_num
    have h10 : (γ_true t).2.2.1 = 10 := rfl
    rw [show (if true then solventSelfFraction (γ_true t).2.2.1 (γ_true t).2.2.2 else (1 : ℝ)) =
        solventSelfFraction 10 (γ_true t).2.2.2 from rfl, hself]
    simp_rw [h10, activityQuotient_def, Fin.prod_univ_two, hsf]
    simp only [γ_true, Matrix.cons_val_zero, Matrix.cons_val_one, h1 t, h2 t, Real.rpow_neg_one,
      Real.rpow_one]
    have hden : (6 / 5 : ℝ) * q₂ t + 1 ≠ 0 := by linarith [hq_pos t]
    dsimp [q₂] at hden ⊢
    have hq_ne : witnessQuotient (T_eq t) (P_eq t) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hq_ne, hden]
    rw [mul_div_cancel_right₀ _ (by dsimp [witnessQuotient]; positivity)]
    norm_num

/-- Concrete integral curve of $\nabla Q$ at `(1, 1)` inhabiting `exists_maximalReaction_curve`. -/
theorem witness_maximalReaction_curve :
    ∃ T P : ℝ → ℝ, T 0 = 1 ∧ P 0 = 1 ∧ ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ,
      (T t, P t) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∧
        HasDerivAt T (partialFst (Function.uncurry witnessQuotient) (T t, P t)) t ∧
        HasDerivAt P (partialSnd (Function.uncurry witnessQuotient) (T t, P t)) t := by
  let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  have hQ_cd : ContDiffOn ℝ 2 (Function.uncurry witnessQuotient) S := by
    rw [show Function.uncurry witnessQuotient =
        fun p : ℝ × ℝ ↦ Real.exp ((3 * Real.log p.2 - p.2) / p.1) from rfl]
    exact (((contDiffOn_const.mul (Real.contDiffOn_log.comp (contDiffOn_snd (s := S))
      fun p hp ↦ hp.2.ne')).sub (contDiffOn_snd (s := S))).div (contDiffOn_fst (s := S))
        fun p hp ↦ hp.1.ne').exp
  exact exists_maximalReaction_curve (isOpen_Ioi.prod isOpen_Ioi) hQ_cd
    (⟨one_pos, one_pos⟩ : ((1 : ℝ), (1 : ℝ)) ∈ S)

/-- Concrete positive kernel of `compatMatrix` (`L3527–3532`). -/
theorem witness_compatMatrix_kernel :
    let f : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let n₀ : Fin 3 → ℝ := ![3, 2, 1]
    (∀ i, 0 < f i) ∧ ∑ i, f i = 1 ∧ (∀ i, 0 < n₀ i) ∧ compatMatrix f *ᵥ n₀ = 0 ∧
      (∀ i, moleFraction n₀ i = f i) := by
  intro f n₀
  have hf_pos : ∀ i, 0 < f i := fun i ↦ by fin_cases i <;> norm_num [f]
  have hf_sum : ∑ i, f i = 1 := by simp [f, Fin.sum_univ_three]; norm_num
  have hn_pos : ∀ i, 0 < n₀ i := fun i ↦ by fin_cases i <;> norm_num [n₀]
  have hfrac : ∀ i, moleFraction n₀ i = f i := fun i ↦ by
    have hmc : moleCount n₀ = 6 := by simp [n₀, moleCount_def, Fin.sum_univ_three]; norm_num
    fin_cases i <;> simp [moleFraction_def, hmc, n₀, f] <;> norm_num
  exact ⟨hf_pos, hf_sum, hn_pos, (compatMatrix_mulVec_eq_zero_iff (moleCount_pos hn_pos)).mpr hfrac,
    hfrac⟩

/-- Concrete non-constant-enthalpy Kirchhoff system inhabiting
`nonconstEnthalpy_gibbsHelmholtz_kirchhoff`, nonzero remainder at `m_mix = 100`, and
`tendsto_enthalpy_error_zero`. -/
theorem witness_nonconstEnthalpy_gibbsHelmholtz :
    let wm_mol : Fin 3 → ℝ := ![2, 18, 32]
    let wC : Fin 3 → ℝ → ℝ := ![fun T ↦ 20 + T, fun _ ↦ 30, fun T ↦ 25 + 2 * T]
    let wdG₀ : ℝ → ℝ → ℝ := fun m T ↦
      (10 + 207 / m) - 2 * T + (240 / m) * T * Real.log T - (33 / m) * T ^ 2
    (∀ m > 0, wdG₀ m 2 = (2 / 4) * wdG₀ m 4 - 10 * (2 / 4 - 1) +
      gibbsHelmholtzRemainder witnessStoich wm_mol wC 1 m 2 4) ∧
    gibbsHelmholtzRemainder witnessStoich wm_mol wC 1 100 2 4 ≠ 0 ∧
    Tendsto (fun m_mix ↦ gibbsHelmholtzRemainder witnessStoich wm_mol wC 1 m_mix 2 4)
      atTop (𝓝 0) := by
  intro wm_mol wC wdG₀
  let wdS₀ : ℝ → ℝ → ℝ := fun m T ↦ 2 - (240 / m) * Real.log T - 240 / m + (66 / m) * T
  have hsum : ∀ s : ℝ, ∑ i : Fin 3, witnessStoich i * wm_mol i * wC i s = 240 - 66 * s :=
    fun s ↦ by simp [Fin.sum_univ_three, witnessStoich, wm_mol, wC]; ring
  have hrem : ∀ m s : ℝ, kirchhoffRemainder witnessStoich wm_mol wC 1 m s =
      -(1 / m) * (240 * s - 33 * s ^ 2 - 207) := fun m s ↦ by
    rw [kirchhoffRemainder_factor]; simp_rw [hsum]
    have hd : ∀ u : ℝ, HasDerivAt (fun x ↦ 240 * x - 33 * x ^ 2) (240 - 66 * u) u := fun u ↦
      (((hasDerivAt_id' u).const_mul 240).fun_sub (((hasDerivAt_id' u).fun_pow 2).const_mul
        33)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 1 s)]; ring
  have hC : ∀ i : Fin 3, ContinuousOn (wC i)
      (Icc (min 1 (min 2 4)) (max 1 (max 2 4))) := fun i ↦ by
    fin_cases i <;> exact Continuous.continuousOn (by dsimp [wC]; fun_prop)
  refine ⟨fun m hm ↦ ?_, ?_, ?_⟩
  · refine nonconstEnthalpy_gibbsHelmholtz_kirchhoff (dS₀ := wdS₀ m) (T₁ := 2) (T₂ := 4)
      (by norm_num) (by norm_num)
      (fun T hT ↦ by rw [uIcc_of_le (by norm_num)] at hT; linarith [hT.1]) (fun T hT ↦ ?_)
      (fun T _ ↦ by rw [hrem m T]; dsimp [wdG₀, wdS₀]; field_simp [hm.ne']; ring) hC
    rw [uIcc_of_le (by norm_num)] at hT
    have hT_pos : 0 < T := by linarith [hT.1]
    have hlog := ((hasDerivAt_id' T).fun_mul (Real.hasDerivAt_log hT_pos.ne')).const_mul (240 / m)
    have hdg : HasDerivAt (wdG₀ m) _ T :=
      ((((hasDerivAt_const T (10 + 207 / m)).fun_sub ((hasDerivAt_id' T).const_mul 2)).fun_add
        hlog).fun_sub (((hasDerivAt_id' T).fun_pow 2).const_mul (33 / m))).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by dsimp [wdG₀]; ring)
    exact hdg.congr_deriv (by dsimp [wdS₀]; field_simp [hT_pos.ne', hm.ne']; ring)
  · rw [gibbsHelmholtzRemainder_def]; simp_rw [hrem]
    have hd : ∀ s ∈ uIcc (2 : ℝ) 4, HasDerivAt (fun x ↦ -(1 / 100 : ℝ) *
        (240 * Real.log x - 33 * x + 207 * x⁻¹))
        (-(1 / 100 : ℝ) * (240 * s - 33 * s ^ 2 - 207) / s ^ 2) s := fun s hs ↦ by
      rw [uIcc_of_le (by norm_num)] at hs; have hs0 : s ≠ 0 := by linarith [hs.1]
      exact ((((Real.hasDerivAt_log hs0).const_mul 240).fun_sub
        ((hasDerivAt_id' s).const_mul 33)).fun_add
        (((hasDerivAt_id' s).fun_inv hs0).const_mul 207)).const_mul (-(1 / 100 : ℝ)) |>.congr_deriv
          (by field_simp [hs0]; ring)
    have hc : ContinuousOn (fun s : ℝ ↦ -(1 / 100 : ℝ) * (240 * s - 33 * s ^ 2 - 207) / s ^ 2)
        (uIcc 2 4) :=
      ((continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).sub
        (continuousOn_const.mul (continuousOn_id.pow 2))).sub continuousOn_const)).div
        (continuousOn_id.pow 2)) fun s hs ↦ by
        rw [uIcc_of_le (by norm_num)] at hs
        have hs_pos : 0 < s := by linarith [hs.1]
        exact pow_ne_zero 2 hs_pos.ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    have hlog4 : Real.log 4 - Real.log 2 = Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h := Real.log_lt_log (by norm_num) (Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0))
      rw [show -(1 / 2 : ℝ) + 1 = 2⁻¹ by norm_num, Real.log_inv, Real.log_exp] at h; linarith
    intro hzero
    have hval : 240 * (Real.log 4 - Real.log 2) - 33 * (4 - 2) + 207 * (4⁻¹ - 2⁻¹) = 0 := by
      linarith
    rw [hlog4] at hval; linarith
  · exact (tendsto_enthalpy_error_zero (C := wC) witnessStoich wm_mol 1 2 4
      (by norm_num) (by norm_num) hC).2

/-- Concrete non-constant-enthalpy witness on `wC` (`240 - 66 * T`) simultaneously inhabiting
`nonconstEnthalpy_eqlines_deviations`, `limit_eqlines_coefficients`, and
`limit_activityQuotient_ratio`. -/
theorem witness_nonconstEnthalpy_eqlines_limits :
    let wm_mol : Fin 3 → ℝ := ![2, 18, 32]
    let wC : Fin 3 → ℝ → ℝ := ![fun T ↦ 20 + T, fun _ ↦ 30, fun T ↦ 25 + 2 * T]
    let wdG₀ : ℝ → ℝ → ℝ := fun m T ↦
      (10 + 207 / m) - 2 * T + (240 / m) * T * Real.log T - (33 / m) * T ^ 2
    let wr : ℝ → ℝ → ℝ → ℝ := fun m T P ↦
      207 / m + (240 / m) * T * Real.log T - (33 / m) * T ^ 2 + (P - 1) / m
    let wdGdξ : ℝ → ℝ → ℝ → ℝ := fun m T P ↦ wdG₀ m T + 3 * Real.log P + (P - 1) / m
    let wQ : ℝ → ℝ → ℝ → ℝ := fun m T P ↦ Real.exp ((3 * Real.log P + (P - 1) / m - P) / T)
    (∀ m > 0, (∀ T > 0, ∀ P > 0, wdGdξ m T P = 10 + 3 * Real.log P + (-2) * T + wr m T P) ∧
      (0 : ℝ) = (2 * ((1 * ∫ s in (1 : ℝ)..1,
          kirchhoffRemainder witnessStoich wm_mol wC 1 m s / s ^ 2) + wr m 1 1) -
        3 * ((2 * ∫ s in (1 : ℝ)..2,
          kirchhoffRemainder witnessStoich wm_mol wC 1 m s / s ^ 2) + wr m 2 1) +
        ((4 * ∫ s in (1 : ℝ)..4,
          kirchhoffRemainder witnessStoich wm_mol wC 1 m s / s ^ 2) + wr m 4 1)) / Real.log 2) ∧
    Tendsto (fun m ↦ wQ m 2 2) atTop (𝓝 (Real.exp ((3 * Real.log 2 - 2) / 2))) ∧
    Tendsto (fun m ↦ partialSnd (Function.uncurry (wQ m)) (2, 2) /
      partialFst (Function.uncurry (wQ m)) (2, 2)) atTop
      (𝓝 (2 * (3 / 2 - 1) / (-(2 * 0) - 3 * Real.log 2 + 2))) := by
  intro wm_mol wC wdG₀ wr wdGdξ wQ
  let wdS₀ : ℝ → ℝ → ℝ := fun m T ↦ 2 - (240 / m) * Real.log T - 240 / m + (66 / m) * T
  let wε₂ : ℝ → ℝ → ℝ := fun _ P ↦ P
  let wdrT : ℝ → ℝ := fun m ↦ (240 / m) * (Real.log 2 + 1) - (66 / m) * 2
  let wdrP : ℝ → ℝ := fun m ↦ 1 / m
  have hsum : ∀ s : ℝ, ∑ i : Fin 3, witnessStoich i * wm_mol i * wC i s = 240 - 66 * s :=
    fun s ↦ by simp [Fin.sum_univ_three, witnessStoich, wm_mol, wC]; ring
  have hrem : ∀ m s : ℝ, kirchhoffRemainder witnessStoich wm_mol wC 1 m s =
      -(1 / m) * (240 * s - 33 * s ^ 2 - 207) := fun m s ↦ by
    rw [kirchhoffRemainder_factor]; simp_rw [hsum]
    have hd : ∀ u : ℝ, HasDerivAt (fun x ↦ 240 * x - 33 * x ^ 2) (240 - 66 * u) u := fun u ↦
      (((hasDerivAt_id' u).const_mul 240).fun_sub (((hasDerivAt_id' u).fun_pow 2).const_mul
        33)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 1 s)]; ring
  have hC : ∀ i : Fin 3, ContinuousOn (wC i) (Ioi 0) := fun i ↦ by
    fin_cases i <;> exact Continuous.continuousOn (by dsimp [wC]; fun_prop)
  have hForm : ∀ m > 0, ∀ T > 0, ∀ P > 0,
      wdGdξ m T P = 10 + 3 * Real.log P + (-2) * T + 0 * Real.log T + wr m T P :=
    fun m _ T _ P _ ↦ by simp only [wdGdξ, wdG₀, wr, zero_mul, add_zero]; ring
  have hr_lim : ∀ T > 0, ∀ P > 0, Tendsto (fun m ↦ wr m T P) atTop (𝓝 0) := fun T _ P _ ↦ by
    have hinv : Tendsto (fun m : ℝ ↦ 1 / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have heq : (fun m : ℝ ↦ wr m T P) =
        fun m ↦ (207 + 240 * T * Real.log T - 33 * T ^ 2 + (P - 1)) * (1 / m) :=
      funext fun m ↦ by dsimp only [wr]; ring
    rw [heq]; simpa using hinv.const_mul _
  have hrT : ∀ m > 0, HasDerivAt (fun t ↦ wr m t 2) (wdrT m) 2 := fun m _ ↦ by
    have hlog := ((hasDerivAt_id' (2 : ℝ)).fun_mul (Real.hasDerivAt_log two_ne_zero)).const_mul
      (240 / m)
    have h1 := (((hasDerivAt_const (2 : ℝ) (207 / m)).fun_add hlog).fun_sub
      (((hasDerivAt_id' (2 : ℝ)).fun_pow 2).const_mul (33 / m))).fun_add
      (hasDerivAt_const (2 : ℝ) ((2 - 1 : ℝ) / m))
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp [wr]; ring)).congr_deriv (by dsimp [wdrT]; field_simp; ring)
  have hrP : ∀ m > 0, HasDerivAt (fun p ↦ wr m 2 p) (wdrP m) 2 := fun m _ ↦ by
    have h1 := (hasDerivAt_const (2 : ℝ) (207 / m + (240 / m) * 2 * Real.log 2 -
      (33 / m) * 2 ^ 2)).fun_add (((hasDerivAt_id' (2 : ℝ)).sub_const 1).div_const m)
    exact h1.congr_deriv (by dsimp [wdrP]; ring)
  have hdrT_lim : Tendsto wdrT atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℝ ↦ 1 / m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have heq : wdrT = fun m ↦ (240 * (Real.log 2 + 1) - 132) * (1 / m) :=
      funext fun m ↦ by dsimp only [wdrT]; ring
    rw [heq]; simpa using hinv.const_mul _
  have hdrP_lim : Tendsto wdrP atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hQ₀ : ∀ m > 0, ∀ T > 0, wQ m T 1 = Real.exp (-wε₂ T 1 / (1 * T)) := fun m _ T _ ↦ by
    simp [wQ, wε₂]
  have hQ_pos : ∀ m > 0, ∀ T > 0, ∀ P > 0, 0 < wQ m T P := fun _ _ _ _ _ _ ↦ Real.exp_pos _
  have hGibbs : ∀ m > 0, ∀ T > 0, ∀ P > 0,
      wdGdξ m T P = wdG₀ m T + 1 * T * Real.log (wQ m T P) + wε₂ T P := fun _ _ T hT P _ ↦ by
    simp only [wdGdξ, wQ, wε₂, Real.log_exp]; field_simp [hT.ne']; ring
  have hdG : ∀ m > 0, ∀ T > 0, HasDerivAt (wdG₀ m) (-wdS₀ m T) T := fun m hm T hT ↦ by
    have hlog := ((hasDerivAt_id' T).fun_mul (Real.hasDerivAt_log hT.ne')).const_mul (240 / m)
    have hdg : HasDerivAt (wdG₀ m) _ T :=
      ((((hasDerivAt_const T (10 + 207 / m)).fun_sub ((hasDerivAt_id' T).const_mul 2)).fun_add
        hlog).fun_sub (((hasDerivAt_id' T).fun_pow 2).const_mul (33 / m))).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by dsimp [wdG₀]; ring)
    exact hdg.congr_deriv (by dsimp [wdS₀]; field_simp [hT.ne', hm.ne']; ring)
  have hH : ∀ m > 0, ∀ T > 0,
      10 + kirchhoffRemainder witnessStoich wm_mol wC 1 m T = wdG₀ m T + T * wdS₀ m T :=
    fun m hm T _ ↦ by rw [hrem m T]; dsimp [wdG₀, wdS₀]; field_simp [hm.ne']; ring
  have hdG_lim : Tendsto (fun m ↦ wdG₀ m 1) atTop (𝓝 8) := by
    have heq : (fun m : ℝ ↦ wdG₀ m 1) = fun m ↦ 8 + 174 * (1 / m) :=
      funext fun m ↦ by dsimp only [wdG₀]; simp; ring
    have hinv : Tendsto (fun m : ℝ ↦ 1 / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    rw [heq]; simpa using tendsto_const_nhds.add (hinv.const_mul 174)
  have hv_cont m : ContinuousOn (kirchhoffRemainder witnessStoich wm_mol wC 1 m) (Ioi 0) :=
    fun T _ ↦ by
      rw [show kirchhoffRemainder witnessStoich wm_mol wC 1 m =
          fun s ↦ -(1 / m) * (240 * s - 33 * s ^ 2 - 207) from funext (hrem m)]
      fun_prop
  obtain ⟨_, _, _, _, hQ_lim⟩ := limit_eqlines_coefficients (lam := fun _ ↦ 10)
    (eps := fun _ ↦ 3) (β := fun _ ↦ -2) (sig := fun _ ↦ 0) (dH_ref := 10) (dG_ref₁ := 8)
    (eps_lim := 3) (R := 1) (P₀ := 1) (T₀ := 1) (T₁ := 1) one_ne_zero one_pos one_pos one_pos
    hC hForm hr_lim hQ₀ hQ_pos hGibbs hdG hH hdG_lim tendsto_const_nhds
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlog2_gt : (2 : ℝ) < 3 * Real.log 2 := by
    have h := Real.log_lt_log (Real.exp_pos 2) hexp2
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h; linarith
  have hne : -(2 * (0 : ℝ)) - 3 * Real.log 2 + 2 ≠ 0 := by linarith
  obtain ⟨_, _, hratio⟩ := limit_activityQuotient_ratio (lam := fun _ ↦ 10)
    (eps := fun _ ↦ 3) (β := fun _ ↦ -2) (sig := fun _ ↦ 0) (dH_ref := 10) (dG_ref₁ := 8)
    (eps_lim := 3) (R := 1) (P₀ := 1) (T₀ := 1) (T₁ := 1) (T₂ := 2) (P' := 2) (dεT := 0)
    (dεP := 1) one_ne_zero one_pos one_pos one_pos two_pos two_pos hC hForm hr_lim hrT hrP
    hdrT_lim hdrP_lim hQ₀ hQ_pos hGibbs hdG hH hdG_lim tendsto_const_nhds (hasDerivAt_const 2 2)
    (hasDerivAt_id' 2)
  refine ⟨fun m hm ↦ ⟨fun T hT P hP ↦ by
      simpa only [zero_mul, add_zero] using hForm m hm T hT P hP, ?_⟩, ?_, ?_⟩
  · have hd := (nonconstEnthalpy_eqlines_deviations one_ne_zero one_pos one_pos (hForm m hm)
      (hQ₀ m hm) (hQ_pos m hm) (hGibbs m hm) (hdG m hm) (hH m hm) (hv_cont m)).1
    dsimp only at hd; exact hd
  · simpa using hQ_lim 2 two_pos 2 two_pos
  · simpa [wε₂] using hratio (by simpa [wε₂] using hne)

/-- Concrete 4-species electrochemical cell (`Fin 2 ⊕ Fin 2`, `eL = 0 ≠ eR = 1`, `nₑ = 2`, `F = 1`)
inhabiting `extentDeriv_electrochem_cell`, `idealError_equivalences`, `idealError_nernst_general`,
`idealError_stdGibbsChange_eq_nernst_diff`, and
`electrochem_potential_diff_standardCell_with_error`. -/
theorem witness_electrochem_cell :
    let z : Fin 2 → ℝ := ![-1, -1]; let φ : Fin 2 → ℝ := ![0, 1]
    let ν : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![2, -2] ![-1, 1]
    let Uchem : ℝ × ℝ × (Fin 2 ⊕ Fin 2 → ℝ) → ℝ :=
      fun p ↦ (5 + 3 * Real.log p.2.1 - 4) * p.2.2 (Sum.inr 1)
    let Vcell : ℝ × ℝ × (Fin 2 ⊕ Fin 2 → ℝ) → ℝ :=
      fun p ↦ (3 / p.2.1 + 1) * p.2.2 (Sum.inr 1)
    let Scell : ℝ × ℝ × (Fin 2 ⊕ Fin 2 → ℝ) → ℝ := fun p ↦ 2 * p.2.2 (Sum.inr 1)
    let dG_chem : ℝ → ℝ → ℝ := fun T P ↦ 5 + 3 * Real.log P + (P - 1) - 2 * T
    let E : ℝ → ℝ → ℝ := fun T P ↦ -dG_chem T P / 2
    let E₀ : ℝ → ℝ := fun T ↦ -(5 - 2 * T) / 2
    let T_eq : ℝ := 4 + (Real.exp 1 - 1) / 2
    (∀ T > 0, ∀ P > 0, ∀ n₀ : Fin 2 ⊕ Fin 2 → ℝ, ∀ ξ : ℝ,
      extentDeriv (gibbsEnergy (electrochemInternalEnergy Uchem φ 1 z) Vcell Scell) ν T P n₀ ξ =
        dG_chem T P + 2 * (φ 1 - φ 0) * 1) ∧
    (E 1 (Real.exp 1) - E₀ 1 = -(1 * 1 * Real.log (Real.exp (3 * Real.log (Real.exp 1) / 1))) /
      (2 * 1) - (Real.exp 1 - 1) / (2 * 1) ∧ E 1 (Real.exp 1) ≠ E₀ 1) ∧
    (IsChemicalEquilibrium dG_chem T_eq (Real.exp 1) ∧
      5 - 2 * T_eq = 2 * 1 * (E T_eq (Real.exp 1) - E₀ T_eq)) ∧
    2 * 1 * (E 1 (Real.exp 1) - E₀ 1) = (dG_chem 1 (Real.exp 1) + 2 * E 1 (Real.exp 1) * 1) -
      (dG_chem 1 1 + 2 * E₀ 1 * 1) - 1 * 1 * Real.log (Real.exp (3 * Real.log (Real.exp 1) / 1)) -
      (Real.exp 1 - 1) := by
  intro z φ ν Uchem Vcell Scell dG_chem E E₀ T_eq
  let Q : ℝ → ℝ → ℝ := fun T P ↦ Real.exp (3 * Real.log P / T)
  let ε : ℝ → ℝ := fun P ↦ P - 1
  let dG₀ : ℝ → ℝ := fun T ↦ 5 - 2 * T
  refine ⟨fun T _ P hP n₀ ξ ↦ ?_, ?_, ?_, ?_⟩
  · have hG : DifferentiableAt ℝ (fun m ↦ gibbsEnergy Uchem Vcell Scell (T, P, m))
        (fun k ↦ n₀ k + ξ * ν k) := by
      simp only [gibbsEnergy_apply, Uchem, Vcell, Scell]; fun_prop
    have hext := extentDeriv_electrochem_cell Uchem Vcell Scell φ 1 z ν T P n₀ ξ 0 1 (by decide) 2
      hG rfl rfl rfl rfl (fun j hj0 hj1 ↦ by fin_cases j <;> contradiction) (by
        simp [chemPotential_def, gibbsEnergy_apply, Uchem, Vcell, Scell])
    have hch1 : chemPotential (gibbsEnergy Uchem Vcell Scell) (Sum.inr 1)
        (T, P, fun k ↦ n₀ k + ξ * ν k) = dG_chem T P := by
      have hfun : (fun x ↦ gibbsEnergy Uchem Vcell Scell
          (T, P, Function.update (fun k ↦ n₀ k + ξ * ν k) (Sum.inr 1) x)) =
          fun x ↦ dG_chem T P * x := funext fun x ↦ by
        simp only [gibbsEnergy_apply, Uchem, Vcell, Scell, dG_chem, Function.update_self]
        field_simp [hP.ne']; ring
      rw [chemPotential_def, hfun]
      simp [((hasDerivAt_id' _).const_mul (dG_chem T P)).deriv]
    have hch0 : chemPotential (gibbsEnergy Uchem Vcell Scell) (Sum.inr 0)
        (T, P, fun k ↦ n₀ k + ξ * ν k) = 0 := by
      simp [chemPotential_def, gibbsEnergy_apply, Uchem, Vcell, Scell]
    rw [hext, Fin.sum_univ_two, hch0, hch1]; simp [ν]
  · have hner := nernst_standardCell_with_error (dG_chem := dG_chem) (Q := Q) (E := E) (dG₀ := dG₀)
      (E₀ := E₀) (ε := ε) (R := 1) (F := 1) (T := 1) (P := Real.exp 1) (P₀ := 1) one_ne_zero
      one_ne_zero one_ne_zero (by simp [Q, ε]) (by dsimp [E]; ring)
      (by dsimp [E₀, dG_chem]; simp; ring) (by simp [dG_chem, Q, ε, dG₀, Real.log_exp]; ring)
      (by simp [dG_chem, Q, ε, dG₀])
    exact ⟨hner, fun h ↦ by
      have h' : Real.log (Real.exp 1) * 3 + (Real.exp 1 - 1) = 0 := by
        dsimp [E, E₀, dG_chem] at h; linarith
      rw [Real.log_exp] at h'; linarith [Real.add_one_lt_exp one_ne_zero]⟩
  · have hT_ne : T_eq ≠ 0 := by dsimp [T_eq]; linarith [Real.exp_pos (1 : ℝ)]
    have hChem : IsChemicalEquilibrium dG_chem T_eq (Real.exp 1) := by
      rw [isChemicalEquilibrium_def]; dsimp [dG_chem, T_eq]; rw [Real.log_exp]; ring
    have hstd := stdGibbsChange_eq_nernst_diff_with_error (dG_chem := dG_chem) (Q := Q) (E := E)
      (dG₀ := dG₀) (E₀ := E₀) (ε := ε) (R := 1) (F := 1) (T := T_eq) (P := Real.exp 1) (P₀ := 1)
      one_ne_zero hT_ne one_ne_zero (by simp [Q, ε]) (by dsimp [E]; ring)
      (by dsimp [E₀, dG_chem]; simp; ring)
      (by simp [dG_chem, Q, ε, dG₀, Real.log_exp]; field_simp [hT_ne]; ring)
      (by simp [dG_chem, Q, ε, dG₀]) hChem
    exact ⟨hChem, hstd⟩
  · have hE1 : E 1 1 = E₀ 1 := by dsimp [dG_chem, E, E₀]; simp
    have he := electrochem_potential_diff_standardCell_with_error (dGdξ := fun T P ↦ dG_chem T P +
        2 * E T P * 1) (dG_chem := dG_chem) (Q := Q) (E := E) (dG₀ := dG₀) (E₀ := E₀) (ε := ε)
        (R := 1) (F := 1) (T₁ := 1) (P₁ := Real.exp 1) (P₀ := 1) one_ne_zero one_ne_zero
        (by simp [Q, ε]) rfl (by dsimp [dG_chem]; simp [hE1])
        (by simp [dG_chem, Q, ε, dG₀, Real.log_exp]; ring) (by simp [dG_chem, Q, ε, dG₀])
    simpa [hE1, Q, ε] using he

end JointWitnesses

end Papers.arxiv_2209_12363
