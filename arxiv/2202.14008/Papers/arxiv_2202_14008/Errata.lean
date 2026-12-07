module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, "The Aronsson Equation for Absolute
Minimizers of Supremal Functionals in Carnot-Carathéodory Spaces", arXiv:2202.14008,
https://arxiv.org/abs/2202.14008 (DOI: https://doi.org/10.1112/blms.12773). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2202_14008.AronssonDefs

import PaperLib.Analysis.Convolution.HolderMollifier
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Papers.arxiv_2202_14008.HorizontalSobolev
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Statement Discrepancies and Counterexamples for `arXiv:2202.14008`

Formal counterexamples on genuine Euclidean spaces and Carnot–Carathéodory frames satisfying all
standing hypotheses `(X1)`, `(X2)`, `(f1)`, and `(f2)`, clarifying three statement discrepancies in
Pinamonti, Verzellesi, and Wang (`arXiv:2202.14008`).

## Main declarations

- **Unit-interval subunit parametrization discrepancy**:
  - `literalUnitSubunitEDist`, `literalUnitSubunitEDist_def`: literal `[0, 1]`
    subunit infimum from line 146 of `main.tex`.
  - `stdFrame1D`, `stdFrame1D_def`: standard 1D Euclidean frame.
  - `conditionX1_stdFrame1D_univ`, `conditionX2_stdFrame1D_univ`: `(X1)` and
    `(X2)` hold for `stdFrame1D` on `Set.univ`.
  - `norm_sub_le_one_of_isSubunitCurve_one_stdFrame1D`,
    `literalUnitSubunitEDist_eq_top_of_gt_one`: any subunit curve on `[0, 1]` for
    `stdFrame1D` has endpoint displacement at most `1`, so `literalUnitSubunitEDist` equals `⊤`
    at distance `2` while `ccEDist` equals `2`.
- **Unreflected viscosity supersolution discrepancy**:
  - `errataDomain`, `errataDomain_def`, `errataHamiltonian`,
    `errataHamiltonian_def`, `errataMinimizer`, `errataMinimizer_def`.
  - `conditionX1_stdFrame1D_errataDomain`, `conditionX2_stdFrame1D_errataDomain`,
    `conditionF1_errataHamiltonian`, `conditionF2_errataHamiltonian`.
  - `isAbsoluteMinimizer_errataMinimizer`, `isViscositySolution_errataMinimizer`.
  - `aronssonEval_neg_errataMinimizer_eq_32`,
    `not_isViscositySubsolution_neg_errataMinimizer`.
  - `errata_unreflected_supersolution_counterexample`: simultaneous witness showing that
    all standing hypotheses hold, `errataMinimizer` is an absolute minimizer and viscosity solution,
    while `-errataMinimizer` fails to be a viscosity subsolution of the unreflected equation.
- **Step 4 change-of-variables discrepancy**:
  - `step4ErrataDomain`, `step4ErrataDomain_def`, `step4ErrataFrame`,
    `step4ErrataFrame_def`, `step4ErrataFrame_apply`,
    `conditionX1_step4ErrataFrame`, `conditionX2_step4ErrataFrame`.
  - `step4ErrataF`, `step4ErrataF_def`, `step4ErrataF_apply`,
    `conditionF1_step4ErrataF`, `conditionF2_step4ErrataF`,
    `step4ErrataU`, `step4ErrataU_def`, `step4ErrataU_apply`,
    `isAbsoluteMinimizer_step4ErrataU`, `step4ErrataPhi`,
    `step4ErrataPhi_def`, `step4ErrataPhi_apply`,
    `contDiffOn_step4ErrataPhi`, `aronssonEval_step4ErrataPhi_zero`.
  - `step4ErrataG`, `step4ErrataG_def`, `step4ErrataG_apply`,
    `step4ErrataLitHamiltonian`, `step4ErrataLitHamiltonian_def`,
    `step4ErrataLitHamiltonian_apply`, `step4ErrataUBar`,
    `step4ErrataUBar_def`, `step4ErrataUBar_apply`,
    `step4ErrataPhiBar`, `step4ErrataPhiBar_def`,
    `step4ErrataPhiBar_apply`.
  - `step4ErrataUBar_zero`, `step4ErrataPhiBar_zero`,
    `step4ErrataU_eq_transform`, `step4ErrataPhi_eq_transform`,
    `contDiffOn_step4ErrataPhiBar`, `conditionF1_step4ErrataLitHamiltonian`,
    `conditionF2_step4ErrataLitHamiltonian`.
  - `step4ErrataLitHamiltonian_ne_step4ErrataF`,
    `aronssonEval_step4ErrataLitHamiltonian_phiBar_zero`,
    `not_isAbsoluteMinimizer_step4ErrataUBar`, `errata_step4_counterexample`:
    simultaneous witness refuting the literal Step 4 identities at lines 816, 823, and 833 when
    the frame varies spatially.

## Source correspondence

- `main.tex`, line 146: unit-interval `[0, 1]` parametrization in
  the definition of `d_X(x, y)`.
- `main.tex`, line 691: definition of viscosity supersolution via
  `-u` as a subsolution without reflecting `f(x, s, p)` to `f(x, -s, -p)`.
- `main.tex`, lines 803–858: Step 4 change of variables using
  constant `u(0)` and `C(0)` (`g`, `ū`, `φ̄`, lines 805, 810, 813, 816, 823, 833, 842–856).

## Formalization notes

- All three discrepancies documented above are formalized here by explicit counterexamples on
  genuine Carnot–Carathéodory spaces satisfying `(X1)`, `(X2)`, `(f1)`, and `(f2)`. In
  particular, in Step 4 (lines 803–858), substituting `u(0) + q · x + G(s)` and
  `q · C(0)^T + G'(s) p` into `f` uses constant `u(0)` and `C(0)` rather than `u(x)` and `C(x)`,
  so away from `0` with spatially varying `X`, `ū` fails to be an absolute minimizer on every open
  neighborhood of `0` (line 816), `g(x, φ̄(x), Xφ̄(x)) ≠ f(x, φ(x), Xφ(x))` for `x ≠ 0` (line 823),
  and `A_g[φ̄](0) ≠ G'(0) A_f[φ](0)` (line 833).
-/

public section

open scoped ENNReal NNReal InnerProductSpace Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2202_14008

/-! ### 1. Discrepancy 1: Unit-interval `[0, 1]` subunit parametrization in `d_X` -/

section UnitIntervalDiscrepancy

/-- Literal unit-interval `[0, 1]` subunit infimum from line 146 of
`main.tex`. -/
@[expose] noncomputable def literalUnitSubunitEDist {n m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (x y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (_ : IsSubunitCurve X U 1 γ ∧ γ 0 = x ∧ γ 1 = y),
    ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γ t‖)

lemma literalUnitSubunitEDist_def {n m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (x y : EuclideanSpace ℝ (Fin n)) :
    literalUnitSubunitEDist X U x y =
      ⨅ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (_ : IsSubunitCurve X U 1 γ ∧ γ 0 = x ∧ γ 1 = y),
        ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) := rfl

/-- Standard unit frame on `ℝ¹`: `X₁(x) = e₀`. -/
@[expose] noncomputable def stdFrame1D :
    Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ ↦ EuclideanSpace.single 0 1

lemma stdFrame1D_def :
    stdFrame1D = fun _ _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := rfl

@[simp, grind =]
lemma stdFrame1D_apply (j : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    stdFrame1D j x = EuclideanSpace.single 0 1 := rfl

private lemma isSubunitCurve_straightLine_stdFrame1D {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU : Convex ℝ U) {x y : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 1),
      IsSubunitCurve stdFrame1D U ‖y - x‖ γ ∧ γ 0 = x ∧ γ ‖y - x‖ = y := by
  by_cases hxy : y = x
  · subst hxy
    refine ⟨fun _ ↦ y, ?_, rfl, by simp⟩
    simpa using isSubunitCurve_const stdFrame1D hy
  have hpos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hxy
  let d : ℝ := ‖y - x‖
  let s : ℝ := (y 0 - x 0) / d
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ x + (t / d) • (y - x)
  have hnorm1 : ‖y - x‖ = |y 0 - x 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hs_abs : |s| = 1 := by
    dsimp [s, d]
    rw [abs_div, abs_of_pos hpos, ← hnorm1, div_self hpos.ne']
  have hs_smul : s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = d⁻¹ • (y - x) := by
    ext i
    fin_cases i
    simp [s, d, div_eq_inv_mul, mul_comm]
  let A : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 s
  have hAC : AbsolutelyContinuousOnInterval γ 0 d := by
    have hcd : ContDiff ℝ 1 γ :=
      contDiff_const.add ((contDiff_id.div_const d).smul contDiff_const)
    exact hcd.contDiffOn.absolutelyContinuousOnInterval
  have hstay : ∀ t ∈ Icc (0 : ℝ) d, γ t ∈ U := fun t ht ↦ by
    have hcomb : γ t = (1 - t / d) • x + (t / d) • y := by
      dsimp [γ]
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hcomb]
    have htd0 : 0 ≤ t / d := div_nonneg ht.1 hpos.le
    have htd1 : 0 ≤ 1 - t / d := sub_nonneg.mpr ((div_le_one hpos).mpr ht.2)
    exact hU hx hy htd1 htd0 (sub_add_cancel 1 (t / d))
  have hderiv : ∀ t : ℝ, HasDerivAt γ (∑ j : Fin 1, A t j • stdFrame1D j (γ t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ / d) (d⁻¹) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const d
    have hmul : HasDerivAt γ (d⁻¹ • (y - x)) t := by
      simpa [γ] using (hlin.smul_const (y - x)).const_add x
    have hsum : ∑ j : Fin 1, A t j • stdFrame1D j (γ t) = d⁻¹ • (y - x) := by
      simp [A, stdFrame1D_apply, hs_smul]
    rw [hsum]
    exact hmul
  have hAnorm : ∀ t : ℝ, ‖A t‖ ≤ 1 := fun t ↦ by
    have hnormA : ‖EuclideanSpace.single (0 : Fin 1) s‖ = |s| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    change ‖EuclideanSpace.single (0 : Fin 1) s‖ ≤ 1
    rw [hnormA, hs_abs]
  refine ⟨γ, ⟨norm_nonneg _, A, ⟨hAC, hstay, aestronglyMeasurable_const,
    Eventually.of_forall hderiv⟩, Eventually.of_forall hAnorm⟩, by simp [γ], ?_⟩
  simp [γ, d, hpos.ne']

private lemma norm_sub_le_of_isSubunitCurve_stdFrame1D {U : Set (EuclideanSpace ℝ (Fin 1))}
    {δ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 1)} (hγ : IsSubunitCurve stdFrame1D U δ γ) :
    ‖γ δ - γ 0‖ ≤ δ := by
  obtain ⟨hδ, A, hH, hnorm⟩ := hγ
  have hderiv : ∀ᵐ s, s ∈ uIoc (0 : ℝ) δ →
      HasDerivAt γ (∑ j : Fin 1, A s j • stdFrame1D j (γ s)) s := by
    rw [uIoc_of_le hδ, ← ae_restrict_iff' measurableSet_Ioc]
    exact hH.2.2.2
  rw [← hH.1.integral_eq_sub_of_ae_hasDerivAt hderiv]
  refine (intervalIntegral.norm_integral_le_integral_norm hδ).trans ?_
  have hconst : (∫ _ in (0 : ℝ)..δ, (1 : ℝ)) = δ := by simp
  calc ∫ s in (0 : ℝ)..δ, ‖∑ j : Fin 1, A s j • stdFrame1D j (γ s)‖
      ≤ ∫ _ in (0 : ℝ)..δ, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_ae_restrict hδ
          (hH.1.intervalIntegrable_of_ae_hasDerivAt hderiv).norm intervalIntegrable_const ?_
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        filter_upwards [hnorm] with t ht
        have heq : ∑ j : Fin 1, A t j • stdFrame1D j (γ t) =
            A t 0 • EuclideanSpace.single 0 1 := by
          simp [stdFrame1D_apply]
        have h1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp
        have hAt : |A t 0| = ‖A t‖ := by
          rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
        rw [heq, norm_smul, Real.norm_eq_abs, h1, mul_one, hAt]
        exact ht
    _ = δ := hconst

private lemma ccEDist_stdFrame1D_eq {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU_conv : Convex ℝ U) {x y : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ U) (hy : y ∈ U) : ccEDist stdFrame1D U x y = ENNReal.ofReal ‖x - y‖ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨γ, hγ, h0, hd⟩ := isSubunitCurve_straightLine_stdFrame1D hU_conv hx hy
    simpa [norm_sub_rev] using ccEDist_le_of_isSubunitCurve hγ h0 hd
  · rw [ccEDist_def]
    refine le_iInf₂ fun δ ⟨γ, hγ, hγ0, hγδ⟩ ↦ ?_
    have hbound := norm_sub_le_of_isSubunitCurve_stdFrame1D hγ
    rw [hγ0, hγδ, norm_sub_rev] at hbound
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hbound

/-- Condition `(X1)` holds for `stdFrame1D` on `Set.univ`. -/
lemma conditionX1_stdFrame1D_univ :
    ConditionX1 stdFrame1D (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := by
  have hX : ∀ j, ContinuousOn (stdFrame1D j) Set.univ := fun _ ↦ continuousOn_const
  have hfin : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
      ∀ y ∈ Set.univ, ccEDist stdFrame1D Set.univ x y ≠ ⊤ := fun x _ y _ ↦ by
    rw [ccEDist_stdFrame1D_eq convex_univ (mem_univ x) (mem_univ y)]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨isOpen_univ, isConnected_univ, hX, hfin⟩, ?_⟩
  have heq : Function.uncurry (ccDist stdFrame1D Set.univ) =
      fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ ‖p.1 - p.2‖ := by
    ext ⟨x, y⟩
    rw [Function.uncurry_apply_pair, ccDist_def,
      ccEDist_stdFrame1D_eq convex_univ (mem_univ x) (mem_univ y),
      ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [heq]
  exact (continuous_fst.sub continuous_snd).norm.continuousOn

/-- Condition `(X2)` holds for `stdFrame1D` on `Set.univ`. -/
lemma conditionX2_stdFrame1D_univ :
    ConditionX2 stdFrame1D (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
  fun _ ↦ contDiffOn_const

/-- Any subunit curve for `stdFrame1D` on `[0, 1]` has Euclidean endpoint displacement at most
`1`. -/
lemma norm_sub_le_one_of_isSubunitCurve_one_stdFrame1D {U : Set (EuclideanSpace ℝ (Fin 1))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 1)} (hγ : IsSubunitCurve stdFrame1D U 1 γ) :
    ‖γ 1 - γ 0‖ ≤ 1 :=
  norm_sub_le_of_isSubunitCurve_stdFrame1D hγ

/-- Counterexample for the unit-interval `[0, 1]` subunit parametrization (line 146): at points
`x = 0` and `y = 2 e₀`, `literalUnitSubunitEDist stdFrame1D Set.univ x y = ⊤`, whereas
`ccEDist stdFrame1D Set.univ x y = 2 ≠ ⊤` and `ccDist stdFrame1D Set.univ x y = 2`. -/
theorem literalUnitSubunitEDist_eq_top_of_gt_one :
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • EuclideanSpace.single 0 1
    literalUnitSubunitEDist stdFrame1D Set.univ x y = ⊤ ∧
      ccEDist stdFrame1D Set.univ x y = 2 ∧
      ccDist stdFrame1D Set.univ x y = 2 := by
  intro x y
  have hnorm : ‖y - x‖ = 2 := by
    have h1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp
    simp [x, y, norm_smul, h1]
  have hlit : literalUnitSubunitEDist stdFrame1D Set.univ x y = ⊤ := by
    rw [literalUnitSubunitEDist_def, iInf₂_eq_top]
    intro γ ⟨hγ, h0, h1⟩
    exfalso
    have hle := norm_sub_le_one_of_isSubunitCurve_one_stdFrame1D hγ
    rw [h0, h1, hnorm] at hle
    linarith
  have hed : ccEDist stdFrame1D Set.univ x y = 2 := by
    rw [ccEDist_stdFrame1D_eq convex_univ (mem_univ x) (mem_univ y), norm_sub_rev, hnorm]
    norm_num
  have hd : ccDist stdFrame1D Set.univ x y = 2 := by
    rw [ccDist_def, hed]
    norm_num
  exact ⟨hlit, hed, hd⟩

end UnitIntervalDiscrepancy

/-! ### 2. Discrepancy 2: Unreflected viscosity supersolution wording -/

section SupersolutionDiscrepancy

/-- Bounded open connected domain `B(0, 2) ⊆ ℝ¹` for the supersolution counterexample. -/
@[expose] noncomputable def errataDomain : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2

lemma errataDomain_def : errataDomain = Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 := rfl

/-- Hamiltonian `f(x, s, p) = (p₁ - x₁)²` on `ℝ¹ × ℝ × ℝ¹`. -/
@[expose] def errataHamiltonian
    (q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (q.2.2 0 - q.1 0) ^ 2

lemma errataHamiltonian_def
    (q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1)) :
    errataHamiltonian q = (q.2.2 0 - q.1 0) ^ 2 := rfl

@[simp, grind =]
lemma errataHamiltonian_apply (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 1)) :
    errataHamiltonian (x, s, p) = (p 0 - x 0) ^ 2 := rfl

/-- Candidate absolute minimizer `u(x) = x₁² / 2` on `errataDomain`. -/
@[expose] noncomputable def errataMinimizer (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * (x 0) ^ 2

lemma errataMinimizer_def (x : EuclideanSpace ℝ (Fin 1)) :
    errataMinimizer x = (1 / 2 : ℝ) * (x 0) ^ 2 := rfl

@[simp, grind =]
lemma errataMinimizer_apply (x : EuclideanSpace ℝ (Fin 1)) :
    errataMinimizer x = (1 / 2 : ℝ) * (x 0) ^ 2 := rfl

/-- Condition `(X1)` holds for `stdFrame1D` on `errataDomain`. -/
lemma conditionX1_stdFrame1D_errataDomain : ConditionX1 stdFrame1D errataDomain := by
  have hopen : IsOpen errataDomain := Metric.isOpen_ball
  have hconn : IsConnected errataDomain :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 2).isConnected
      ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hX : ∀ j, ContinuousOn (stdFrame1D j) errataDomain := fun _ ↦ continuousOn_const
  have hconv : Convex ℝ errataDomain := convex_ball _ _
  have hfin : ∀ x ∈ errataDomain, ∀ y ∈ errataDomain,
      ccEDist stdFrame1D errataDomain x y ≠ ⊤ := fun x hx y hy ↦ by
    rw [ccEDist_stdFrame1D_eq hconv hx hy]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨hopen, hconn, hX, hfin⟩, ?_⟩
  have heq : Set.EqOn (Function.uncurry (ccDist stdFrame1D errataDomain))
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ ‖p.1 - p.2‖)
      (errataDomain ×ˢ errataDomain) := by
    intro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Function.uncurry_apply_pair, ccDist_def, ccEDist_stdFrame1D_eq hconv hx hy,
      ENNReal.toReal_ofReal (norm_nonneg _)]
  exact (continuous_fst.sub continuous_snd).norm.continuousOn.congr heq

/-- Condition `(X2)` holds for `stdFrame1D` on `errataDomain`. -/
lemma conditionX2_stdFrame1D_errataDomain : ConditionX2 stdFrame1D errataDomain :=
  fun _ ↦ contDiffOn_const

private lemma contDiff_coord0 :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff

/-- Condition `(f1)` holds for `errataHamiltonian` on `errataDomain`. -/
lemma conditionF1_errataHamiltonian : ConditionF1 errataDomain errataHamiltonian := by
  have hcd : ContDiff ℝ 2 errataHamiltonian := by
    have hp : ContDiff ℝ 2
        (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.2.2 0) :=
      contDiff_coord0.comp (contDiff_snd.comp contDiff_snd)
    have hx : ContDiff ℝ 2
        (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.1 0) :=
      contDiff_coord0.comp contDiff_fst
    exact (hp.sub hx).pow 2
  exact ⟨hcd.contDiffOn, fun _ _ _ _ ↦ sq_nonneg _⟩

/-- Condition `(f2)` holds for `errataHamiltonian` on `errataDomain`. -/
lemma conditionF2_errataHamiltonian : ConditionF2 errataDomain errataHamiltonian := by
  intro x _ s
  let hlin : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  have hconv_sq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
    (even_two.convexOn_pow : ConvexOn ℝ Set.univ fun t : ℝ ↦ t ^ 2)
  have hconv : ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin 1) ↦ (p 0 - x 0) ^ 2) := by
    have hcomp : ConvexOn ℝ (hlin ⁻¹' Set.univ) ((fun t : ℝ ↦ t ^ 2) ∘ hlin) :=
      hconv_sq.comp_linearMap hlin
    have htrans := hcomp.translate_left (-x)
    refine htrans.congr fun p _ ↦ ?_
    simp [hlin, sub_eq_add_neg, add_comm]
  exact ConvexOn.isQuasiconvex hconv

private lemma hasFDerivAt_coord0 (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt

private lemma fderiv_errataMinimizer (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt errataMinimizer (x 0 • (EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x := by
  have hsq := ((hasFDerivAt_coord0 x).pow 2).const_mul (1 / 2 : ℝ)
  refine hsq.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]
  ring

private lemma classicalXGrad_errataMinimizer (x : EuclideanSpace ℝ (Fin 1)) :
    classicalXGrad stdFrame1D errataMinimizer x = EuclideanSpace.single 0 (x 0) := by
  ext j
  fin_cases j
  rw [classicalXGrad_apply, stdFrame1D_apply, (fderiv_errataMinimizer x).fderiv]
  simp [PiLp.proj_apply]

private lemma setIntegral_fderiv_coord_eq_zero_1D {U : Set (EuclideanSpace ℝ (Fin 1))}
    {F : EuclideanSpace ℝ (Fin 1) → ℝ} (hF_cd : ContDiff ℝ 1 F)
    (hF_cs : HasCompactSupport F) (hF_sub : tsupport F ⊆ U) :
    ∫ x in U, fderiv ℝ F x (EuclideanSpace.single 0 1) = 0 := by
  have hF_not : ∀ y ∉ U, fderiv ℝ F y (EuclideanSpace.single 0 1) = 0 := fun y hy ↦ by
    rw [fderiv_of_notMem_tsupport ℝ fun hm ↦ hy (hF_sub hm), zero_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF_not]
  have hint : Integrable (fderiv ℝ F) volume :=
    (hF_cd.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hF_cs.fderiv ℝ)
  rw [← ContinuousLinearMap.integral_apply hint (EuclideanSpace.single 0 1),
    hF_cs.integral_fderiv_eq_zero hF_cd, zero_apply]

private lemma hasWeakXGradOn_of_contDiff_1D {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin 1) → ℝ} (hu : ContDiff ℝ 1 u) :
    HasWeakXGradOn stdFrame1D U u (classicalXGrad stdFrame1D u) := by
  have hfu : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hg_cont : Continuous (classicalXGrad stdFrame1D u) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun _ ↦ hfu.clm_apply continuous_const)
  refine ⟨hu.continuous.continuousOn.locallyIntegrableOn hU.measurableSet,
    hg_cont.continuousOn.locallyIntegrableOn hU.measurableSet, fun φ hφ hcomp hsupp ↦ ?_⟩
  have hprod_eq : ∀ x ∈ U, ⟪classicalXGrad stdFrame1D u x, φ x⟫_ℝ + u x * horizDiv stdFrame1D φ x =
      fderiv ℝ (fun y ↦ u y * φ y 0) x (EuclideanSpace.single 0 1) := fun x _ ↦ by
    have hux : DifferentiableAt ℝ u x := hu.differentiable one_ne_zero x
    have hφx : DifferentiableAt ℝ (fun y ↦ φ y 0) x :=
      ((contDiff_coord0.of_le (by simp)).comp (hφ.of_le (by simp))).differentiable one_ne_zero x
    have hdiv : horizDiv stdFrame1D φ x =
        fderiv ℝ (fun y ↦ φ y 0) x (EuclideanSpace.single 0 1) := by
      simp [horizDiv_def, stdFrame1D_apply]
    have hmul : fderiv ℝ (fun y ↦ u y * φ y 0) x =
        u x • fderiv ℝ (fun y ↦ φ y 0) x + φ x 0 • fderiv ℝ u x :=
      fderiv_mul hux hφx
    rw [hdiv, hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_one, classicalXGrad_apply, stdFrame1D_apply,
      RCLike.inner_apply, conj_trivial]
    ring
  have hF_cd : ContDiff ℝ 1 (fun y ↦ u y * φ y 0) :=
    hu.mul ((contDiff_coord0.of_le (by simp)).comp (hφ.of_le (by simp)))
  have hF_cs : HasCompactSupport (fun y ↦ u y * φ y 0) :=
    hcomp.mono fun y hy h0 ↦ hy (by simp [h0])
  have hF_sub : tsupport (fun y ↦ u y * φ y 0) ⊆ U := by
    refine (tsupport_mul_subset_right (f := u) (g := fun y ↦ φ y 0)).trans ?_
    have hsub : Function.support (fun y ↦ φ y 0) ⊆ Function.support φ := by
      intro y hy h0
      exact hy (by simp [h0])
    exact (closure_mono hsub).trans hsupp
  have hterm : ∫ x in U, fderiv ℝ (fun y ↦ u y * φ y 0) x (EuclideanSpace.single 0 1) = 0 :=
    setIntegral_fderiv_coord_eq_zero_1D hF_cd hF_cs hF_sub
  have hint_L : IntegrableOn (fun x ↦ ⟪classicalXGrad stdFrame1D u x, φ x⟫_ℝ) U volume :=
    (hg_cont.inner hφ.continuous).integrable_of_hasCompactSupport
      (hcomp.mono fun y hy h0 ↦ hy (by simp [h0])) |>.integrableOn
  have hint_R : IntegrableOn (fun x ↦ u x * horizDiv stdFrame1D φ x) U volume := by
    have hdiv_cont : Continuous (horizDiv stdFrame1D φ) := by
      have h0 : ContDiff ℝ 1 (fun y ↦ φ y 0) :=
        (contDiff_coord0.of_le (by simp)).comp (hφ.of_le (by simp))
      have heq : horizDiv stdFrame1D φ =
          fun y ↦ fderiv ℝ (fun z ↦ φ z 0) y (EuclideanSpace.single 0 1) := by
        ext y
        simp [horizDiv_def, stdFrame1D_apply]
      rw [heq]
      exact (h0.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsupp_R : HasCompactSupport (fun x ↦ u x * horizDiv stdFrame1D φ x) :=
      HasCompactSupport.of_support_subset_isCompact hcomp.isCompact fun y hy ↦ by
        by_contra hnot
        have hnot_ts : y ∉ tsupport φ := fun hm ↦ hnot hm
        exact hy (by simp [horizDiv_eq_zero_of_notMem_tsupport stdFrame1D hnot_ts])
    exact (hu.continuous.mul hdiv_cont).integrable_of_hasCompactSupport hsupp_R |>.integrableOn
  have hsum0 :
      ∫ x in U, (⟪classicalXGrad stdFrame1D u x, φ x⟫_ℝ + u x * horizDiv stdFrame1D φ x) = 0 := by
    rw [setIntegral_congr_fun hU.measurableSet hprod_eq]
    exact hterm
  rw [integral_add hint_L hint_R] at hsum0
  linarith

/-- `errataMinimizer` is an absolute minimizer of the supremal functional for
`(stdFrame1D, errataHamiltonian)` on `errataDomain`. -/
lemma isAbsoluteMinimizer_errataMinimizer :
    IsAbsoluteMinimizer stdFrame1D errataDomain errataHamiltonian errataMinimizer := by
  have hcd_u : ContDiff ℝ 1 errataMinimizer :=
    contDiff_const.mul ((contDiff_coord0.of_le one_le_two).pow 2)
  have hu_cont : ContinuousOn errataMinimizer errataDomain := hcd_u.continuous.continuousOn
  have hu_mem : MemWX1p stdFrame1D errataDomain ⊤ errataMinimizer := by
    have hwg := hasWeakXGradOn_of_contDiff_1D (Metric.isOpen_ball : IsOpen errataDomain) hcd_u
    have hu_meas : AEStronglyMeasurable errataMinimizer (volume.restrict errataDomain) :=
      hcd_u.continuous.aestronglyMeasurable
    have hg_meas : AEStronglyMeasurable (classicalXGrad stdFrame1D errataMinimizer)
        (volume.restrict errataDomain) :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun _ ↦
          (hcd_u.continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable
    have hx_bd : ∀ x ∈ errataDomain, |x 0| < 2 := fun x hx ↦ by
      have h : ‖x‖ < 2 := by simpa [errataDomain_def, Metric.mem_ball, dist_zero_right] using hx
      simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        Real.sqrt_sq_eq_abs] using h
    have hu_bd : ∀ᵐ x ∂volume.restrict errataDomain, ‖errataMinimizer x‖ ≤ 2 := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have h0 := hx_bd x hx
      have hsq : (x 0) ^ 2 ≤ 4 := by
        calc (x 0) ^ 2 = |x 0| ^ 2 := (sq_abs (x 0)).symm
          _ ≤ 2 ^ 2 := by gcongr
          _ = 4 := by norm_num
      rw [errataMinimizer_apply, Real.norm_of_nonneg (by positivity)]
      linarith
    have hg_bd : ∀ᵐ x ∂volume.restrict errataDomain,
        ‖classicalXGrad stdFrame1D errataMinimizer x‖ ≤ 2 := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have h0 := hx_bd x hx
      rw [classicalXGrad_errataMinimizer, EuclideanSpace.norm_eq]
      simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using h0.le
    exact ⟨memLp_top_of_bound hu_meas 2 hu_bd, classicalXGrad stdFrame1D errataMinimizer, hwg,
      memLp_top_of_bound hg_meas 2 hg_bd⟩
  refine ⟨hu_cont, hu_mem, fun V hV v _ _ _ ↦ ?_⟩
  have hwgV : HasWeakXGradOn stdFrame1D V errataMinimizer
      (classicalXGrad stdFrame1D errataMinimizer) :=
    hasWeakXGradOn_of_contDiff_1D hV.isOpen hcd_u
  have hF0 : supremalFunctionalWith errataHamiltonian errataMinimizer
      (classicalXGrad stdFrame1D errataMinimizer) V = 0 := by
    rw [supremalFunctionalWith_def, eLpNormEssSup_eq_zero_iff]
    refine Eventually.of_forall fun x ↦ ?_
    simp [errataHamiltonian_apply, classicalXGrad_errataMinimizer]
  calc supremalFunctional stdFrame1D errataHamiltonian errataMinimizer V
      ≤ supremalFunctionalWith errataHamiltonian errataMinimizer
          (classicalXGrad stdFrame1D errataMinimizer) V :=
        supremalFunctional_le_of_hasWeakXGradOn hwgV
    _ = 0 := hF0
    _ ≤ supremalFunctional stdFrame1D errataHamiltonian v V := bot_le

/-- At `x₀ = e₀ ∈ errataDomain`, `A_f[-u](x₀) = 32 > 0`. -/
lemma aronssonEval_neg_errataMinimizer_eq_32 :
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    x₀ ∈ errataDomain ∧
      aronssonEval stdFrame1D errataHamiltonian (-errataMinimizer) x₀ = 32 := by
  intro x₀
  have hx₀ : x₀ ∈ errataDomain := by
    rw [errataDomain_def, Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simp [x₀]
  have hP_eval : ∀ (y : EuclideanSpace ℝ (Fin 1)) (s : ℝ) (p : EuclideanSpace ℝ (Fin 1)),
      partialP errataHamiltonian (y, s, p) = EuclideanSpace.single 0 (2 * (p 0 - y 0)) := by
    intro y s p
    have hp0 : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 1) ↦ r 0 - y 0)
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) p :=
      (hasFDerivAt_coord0 p).sub_const (y 0)
    have hgrad : HasGradientAt (fun r : EuclideanSpace ℝ (Fin 1) ↦ (r 0 - y 0) ^ 2)
        (EuclideanSpace.single 0 (2 * (p 0 - y 0))) p := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hp0.pow 2).congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.proj_apply]
      ring
    rw [partialP_apply]
    exact hgrad.gradient
  have hU_open : IsOpen errataDomain := Metric.isOpen_ball
  have hX1 : ∀ j, ContDiffOn ℝ 1 (stdFrame1D j) errataDomain := fun _ ↦ contDiffOn_const
  have hf1 := conditionF1_errataHamiltonian.contDiffOn_one
  have hφ2 : ContDiffOn ℝ 2 (-errataMinimizer) errataDomain :=
    (contDiff_const.mul (contDiff_coord0.pow 2)).neg.contDiffOn
  have heval := aronssonEval_eq_neg_inner_classicalXGrad hU_open hX1 hf1 hφ2 hx₀
  have hcomp_deriv : HasFDerivAt
      (fun y ↦ errataHamiltonian (y, (-errataMinimizer) y,
        classicalXGrad stdFrame1D (-errataMinimizer) y))
      (8 • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x₀ := by
    have heq : (fun y ↦ errataHamiltonian (y, (-errataMinimizer) y,
        classicalXGrad stdFrame1D (-errataMinimizer) y)) = fun y ↦ 4 * (y 0) ^ 2 := by
      ext y
      simp [errataHamiltonian_apply, classicalXGrad_neg, classicalXGrad_errataMinimizer]
      ring
    rw [heq]
    refine (((hasFDerivAt_coord0 x₀).pow 2).const_mul 4).congr_fderiv ?_
    ext v
    simp [x₀, PiLp.proj_apply]
    ring
  have hXgrad : classicalXGrad stdFrame1D
      (fun y ↦ errataHamiltonian (y, (-errataMinimizer) y,
        classicalXGrad stdFrame1D (-errataMinimizer) y)) x₀ =
      EuclideanSpace.single 0 8 := by
    ext j
    fin_cases j
    rw [classicalXGrad_apply, stdFrame1D_apply, hcomp_deriv.fderiv]
    simp [PiLp.proj_apply]
  have hdp : partialP errataHamiltonian
      (x₀, (-errataMinimizer) x₀, classicalXGrad stdFrame1D (-errataMinimizer) x₀) =
      EuclideanSpace.single 0 (-4) := by
    rw [hP_eval, classicalXGrad_neg, classicalXGrad_errataMinimizer]
    simp [x₀]
    norm_num
  rw [heval, hXgrad, hdp, PiLp.inner_apply, Fin.sum_univ_one]
  refine ⟨hx₀, ?_⟩
  simp [RCLike.inner_apply]
  norm_num

/-- `-errataMinimizer` is NOT a viscosity subsolution of `A_f[v] ≤ 0` on `errataDomain`. -/
lemma not_isViscositySubsolution_neg_errataMinimizer :
    ¬ IsViscositySubsolution stdFrame1D errataDomain errataHamiltonian (-errataMinimizer) := by
  intro hsub
  obtain ⟨hx₀, h32⟩ := aronssonEval_neg_errataMinimizer_eq_32
  have hcd : ContDiffOn ℝ 2 (-errataMinimizer) errataDomain :=
    (contDiff_const.mul (contDiff_coord0.pow 2)).neg.contDiffOn
  have htouch : TouchesFromAboveAt errataDomain (-errataMinimizer) (-errataMinimizer)
      (EuclideanSpace.single 0 1) :=
    ⟨rfl, Eventually.of_forall fun _ ↦ le_rfl⟩
  have hle := hsub.2 (EuclideanSpace.single 0 1) hx₀ (-errataMinimizer) hcd htouch
  linarith

/-- `errataMinimizer` IS a viscosity solution to `A_f[u] = 0` on `errataDomain`. -/
lemma isViscositySolution_errataMinimizer :
    IsViscositySolution stdFrame1D errataDomain errataHamiltonian errataMinimizer := by
  have hcd_u : ContDiff ℝ 1 errataMinimizer :=
    contDiff_const.mul ((contDiff_coord0.of_le one_le_two).pow 2)
  have hzero_of_extr : ∀ {x₀ : EuclideanSpace ℝ (Fin 1)} {φ : EuclideanSpace ℝ (Fin 1) → ℝ},
      x₀ ∈ errataDomain → ContDiffOn ℝ 2 φ errataDomain →
      (TouchesFromAboveAt errataDomain errataMinimizer φ x₀ ∨
        TouchesFromBelowAt errataDomain errataMinimizer φ x₀) →
      aronssonEval stdFrame1D errataHamiltonian φ x₀ = 0 := by
    intro x₀ φ hx₀ hφ htouch
    have hfderiv_eq : fderiv ℝ φ x₀ = fderiv ℝ errataMinimizer x₀ := by
      have hdiff_diff : fderiv ℝ (φ - errataMinimizer) x₀ = 0 := by
        rcases htouch with ⟨heq, hev⟩ | ⟨heq, hev⟩
        · have hmin : IsLocalMin (φ - errataMinimizer) x₀ :=
            hev.mono fun y hy ↦ by simp only [Pi.sub_apply]; linarith
          exact hmin.fderiv_eq_zero
        · have hmax : IsLocalMax (φ - errataMinimizer) x₀ :=
            hev.mono fun y hy ↦ by simp only [Pi.sub_apply]; linarith
          exact hmax.fderiv_eq_zero
      have hφ_diff : DifferentiableAt ℝ φ x₀ :=
        ((hφ.of_le one_le_two).differentiableOn one_ne_zero x₀ hx₀).differentiableAt
          (Metric.isOpen_ball.mem_nhds hx₀)
      have hu_diff : DifferentiableAt ℝ errataMinimizer x₀ :=
        hcd_u.differentiable one_ne_zero x₀
      rw [fderiv_sub hφ_diff hu_diff, sub_eq_zero] at hdiff_diff
      exact hdiff_diff
    have hXgrad_eq : classicalXGrad stdFrame1D φ x₀ =
        classicalXGrad stdFrame1D errataMinimizer x₀ := by
      ext j
      fin_cases j
      simp [classicalXGrad_apply, hfderiv_eq]
    have hP_zero : partialP errataHamiltonian (x₀, φ x₀, classicalXGrad stdFrame1D φ x₀) = 0 := by
      rw [hXgrad_eq, classicalXGrad_errataMinimizer, partialP_apply]
      have hp0 : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 1) ↦ r 0 - x₀ 0)
          (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
          (EuclideanSpace.single 0 (x₀ 0)) :=
        (hasFDerivAt_coord0 (EuclideanSpace.single 0 (x₀ 0))).sub_const (x₀ 0)
      have hgrad : HasGradientAt (fun r : EuclideanSpace ℝ (Fin 1) ↦ (r 0 - x₀ 0) ^ 2) 0
          (EuclideanSpace.single 0 (x₀ 0)) := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine (hp0.pow 2).congr_fderiv ?_
        ext v
        simp
      exact hgrad.gradient
    rw [aronssonEval_def, aronssonOp_apply, hP_zero]
    simp
  refine ⟨⟨hcd_u.continuous.continuousOn, fun x₀ hx₀ φ hφ htouch ↦ ?_⟩,
    ⟨hcd_u.continuous.continuousOn, fun x₀ hx₀ φ hφ htouch ↦ ?_⟩⟩
  · exact (hzero_of_extr hx₀ hφ (Or.inl htouch)).le
  · exact (hzero_of_extr hx₀ hφ (Or.inr htouch)).ge

/-- Complete witness for the unreflected viscosity supersolution discrepancy (line 691): all
standing hypotheses `(X1)`, `(X2)`, `(f1)`, `(f2)` hold on `errataDomain` for `(stdFrame1D,
errataHamiltonian)`, `errataMinimizer` is both an absolute minimizer and a viscosity solution, yet
`-errataMinimizer` fails to be a viscosity subsolution for the unreflected Hamiltonian
`errataHamiltonian`. -/
theorem errata_unreflected_supersolution_counterexample :
    ConditionX1 stdFrame1D errataDomain ∧
    ConditionX2 stdFrame1D errataDomain ∧
    ConditionF1 errataDomain errataHamiltonian ∧
    ConditionF2 errataDomain errataHamiltonian ∧
    IsAbsoluteMinimizer stdFrame1D errataDomain errataHamiltonian errataMinimizer ∧
    IsViscositySolution stdFrame1D errataDomain errataHamiltonian errataMinimizer ∧
    ¬ IsViscositySubsolution stdFrame1D errataDomain errataHamiltonian (-errataMinimizer) :=
  ⟨conditionX1_stdFrame1D_errataDomain,
   conditionX2_stdFrame1D_errataDomain,
   conditionF1_errataHamiltonian,
   conditionF2_errataHamiltonian,
   isAbsoluteMinimizer_errataMinimizer,
   isViscositySolution_errataMinimizer,
   not_isViscositySubsolution_neg_errataMinimizer⟩

end SupersolutionDiscrepancy

/-! ### 3. Discrepancy 3: Step 4 change-of-variables `u(0)`/`C(0)` discrepancy -/

section Step4Discrepancy

/-- Bounded open connected domain `B(0, 1 / 8) ⊆ ℝ¹` for the Step 4 change-of-variables
counterexample. -/
@[expose] noncomputable def step4ErrataDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  Metric.ball 0 (1 / 8)

lemma step4ErrataDomain_def :
    step4ErrataDomain = Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 8) := rfl

/-- Spatially varying non-constant frame on `ℝ¹`: `X₁(x) = (1 + x₀) e₀`. -/
@[expose] noncomputable def step4ErrataFrame :
    Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ x ↦ (1 + x 0) • EuclideanSpace.single 0 1

lemma step4ErrataFrame_def :
    step4ErrataFrame = fun _ (x : EuclideanSpace ℝ (Fin 1)) ↦
      (1 + x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := rfl

@[simp, grind =]
lemma step4ErrataFrame_apply (j : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    step4ErrataFrame j x = (1 + x 0) • EuclideanSpace.single 0 1 := rfl

private lemma norm_eq_abs_coord0 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma eq_smul_single0 (x : EuclideanSpace ℝ (Fin 1)) :
    x = x 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  fin_cases i
  simp

private lemma mem_step4ErrataDomain_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ step4ErrataDomain ↔ |x 0| < (1 / 8 : ℝ) := by
  rw [step4ErrataDomain_def, Metric.mem_ball, dist_zero_right, norm_eq_abs_coord0]

private lemma one_add_coord0_pos {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ step4ErrataDomain) :
    0 < 1 + x 0 := by
  linarith [(abs_lt.mp (mem_step4ErrataDomain_iff.mp hx)).1]

private lemma one_add_two_coord0_pos {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ step4ErrataDomain) :
    0 < 1 + 2 * x 0 := by
  linarith [(abs_lt.mp (mem_step4ErrataDomain_iff.mp hx)).1]

private lemma step4PhiBar_radicand_pos {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ step4ErrataDomain) :
    0 < 1 + 2 * (2 * x 0 - (x 0) ^ 2) := by
  have h := abs_lt.mp (mem_step4ErrataDomain_iff.mp hx)
  nlinarith [h.1, h.2]

private lemma hasFDerivAt_comp_coord0 {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)} {c : ℝ}
    (hg : HasDerivAt g c (x 0)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))
      (c • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x := by
  refine (hg.comp_hasFDerivAt x (hasFDerivAt_coord0 x)).congr_fderiv ?_
  ext v; simp [PiLp.proj_apply]

private lemma classicalXGrad_step4_of_hasFDerivAt {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} {c : ℝ}
    (hu : HasFDerivAt u (c • (EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x) :
    classicalXGrad step4ErrataFrame u x = EuclideanSpace.single 0 ((1 + x 0) * c) := by
  ext j; fin_cases j
  rw [classicalXGrad_apply, step4ErrataFrame_apply, hu.fderiv]
  simp [PiLp.proj_apply]

private lemma ccEDist_step4ErrataFrame_eq {x y : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ step4ErrataDomain) (hy : y ∈ step4ErrataDomain) :
    ccEDist step4ErrataFrame step4ErrataDomain x y =
      ENNReal.ofReal |Real.log (1 + y 0) - Real.log (1 + x 0)| := by
  refine le_antisymm ?_ ?_
  · by_cases hxy : x = y
    · subst hxy; simp [ccEDist_self _ hx]
    have hx0_ne : x 0 ≠ y 0 := fun h ↦
      hxy (by rw [eq_smul_single0 x, eq_smul_single0 y, h])
    let a : ℝ := x 0
    let b : ℝ := y 0
    have ha_pos : 0 < 1 + a := one_add_coord0_pos hx
    have hb_pos : 0 < 1 + b := one_add_coord0_pos hy
    let L : ℝ := Real.log (1 + b) - Real.log (1 + a)
    have hL_ne : L ≠ 0 := sub_ne_zero.mpr
      (Real.log_injOn_pos.ne hb_pos ha_pos fun h ↦ hx0_ne (by linarith [h]))
    let δ : ℝ := |L|
    have hδ_pos : 0 < δ := abs_pos.mpr hL_ne
    let sgn : ℝ := L / δ
    have hsgn_mul : sgn * δ = L := div_mul_cancel₀ L hδ_pos.ne'
    have hsgn_abs : |sgn| = 1 := by
      dsimp [sgn, δ]; rw [abs_div, abs_abs, div_self hδ_pos.ne']
    let γ : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ ((1 + a) * Real.exp (sgn * t) - 1) • EuclideanSpace.single 0 1
    let A : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 sgn
    have hAC : AbsolutelyContinuousOnInterval γ 0 δ :=
      (((contDiff_const.mul (Real.contDiff_exp.comp
        (contDiff_const.mul contDiff_id))).sub contDiff_const).smul
        contDiff_const).contDiffOn.absolutelyContinuousOnInterval
    have ha_abs := abs_lt.mp (mem_step4ErrataDomain_iff.mp hx)
    have hb_abs := abs_lt.mp (mem_step4ErrataDomain_iff.mp hy)
    have hstay : ∀ t ∈ Icc (0 : ℝ) δ, γ t ∈ step4ErrataDomain := fun t ht ↦ by
      rw [mem_step4ErrataDomain_iff]
      have hγt0 : γ t 0 = (1 + a) * Real.exp (sgn * t) - 1 := by simp [γ]
      have hexpL : (1 + a) * Real.exp L = 1 + b := by
        dsimp [L]
        rw [Real.exp_sub, Real.exp_log hb_pos, Real.exp_log ha_pos, mul_div_cancel₀ _ ha_pos.ne']
      have hst : min 0 L ≤ sgn * t ∧ sgn * t ≤ max 0 L := by
        rcases le_or_gt 0 L with hL0 | hL0
        · have hsgn0 : 0 ≤ sgn := div_nonneg hL0 hδ_pos.le
          exact ⟨le_trans (min_le_left _ _) (mul_nonneg hsgn0 ht.1),
            le_trans ((mul_le_mul_of_nonneg_left ht.2 hsgn0).trans_eq hsgn_mul) (le_max_right _ _)⟩
        · have hsgn0 : sgn ≤ 0 := div_nonpos_of_nonpos_of_nonneg hL0.le hδ_pos.le
          exact ⟨le_trans (min_le_right _ _)
            (hsgn_mul.symm ▸ mul_le_mul_of_nonpos_left ht.2 hsgn0),
            le_trans (mul_nonpos_of_nonpos_of_nonneg hsgn0 ht.1) (le_max_left _ _)⟩
      have he_lo : min (1 + a) (1 + b) ≤ (1 + a) * Real.exp (sgn * t) := by
        have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hst.1) ha_pos.le
        rwa [Real.exp_monotone.map_min, Real.exp_zero, mul_min_of_nonneg _ _ ha_pos.le,
          mul_one, hexpL] at hm
      have he_hi : (1 + a) * Real.exp (sgn * t) ≤ max (1 + a) (1 + b) := by
        have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hst.2) ha_pos.le
        rwa [Real.exp_monotone.map_max, Real.exp_zero, mul_max_of_nonneg _ _ ha_pos.le,
          mul_one, hexpL] at hm
      rcases min_le_iff.mp he_lo with hlo | hlo <;> rcases le_max_iff.mp he_hi with hhi | hhi <;>
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hderiv :
        ∀ t : ℝ, HasDerivAt γ (∑ j : Fin 1, A t j • step4ErrataFrame j (γ t)) t := fun t ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ sgn * τ) sgn t := by
        simpa using (hasDerivAt_id t).const_mul sgn
      have hcoord := ((hlin.exp.const_mul (1 + a)).sub_const 1).smul_const
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      have hsum : ∑ j : Fin 1, A t j • step4ErrataFrame j (γ t) =
          ((1 + a) * (Real.exp (sgn * t) * sgn)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext i; fin_cases i; simp [A, γ, step4ErrataFrame_apply]; ring
      rwa [hsum]
    have hAnorm : ∀ t : ℝ, ‖A t‖ ≤ 1 := fun t ↦ by
      change ‖EuclideanSpace.single (0 : Fin 1) sgn‖ ≤ 1
      rw [norm_eq_abs_coord0]; simp [hsgn_abs]
    have h0 : γ 0 = x := by ext i; fin_cases i; simp [γ, a]
    have hd : γ δ = y := by
      have hexpL : (1 + a) * Real.exp (sgn * δ) = 1 + b := by
        rw [hsgn_mul]; dsimp [L]
        rw [Real.exp_sub, Real.exp_log hb_pos, Real.exp_log ha_pos, mul_div_cancel₀ _ ha_pos.ne']
      ext i; fin_cases i; simp [γ, hexpL, b]
    exact ccEDist_le_of_isSubunitCurve
      ⟨hδ_pos.le, A, ⟨hAC, hstay, aestronglyMeasurable_const, Eventually.of_forall hderiv⟩,
        Eventually.of_forall hAnorm⟩ h0 hd
  · rw [ccEDist_def]
    refine le_iInf₂ fun δ ⟨γ, hγ, hγ0, hγδ⟩ ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hδ, A, hH, hnorm⟩ := hγ
    let f : ℝ → ℝ := fun t ↦ 1 + γ t 0
    have hLip : LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 + z 0) :=
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        rw [Real.dist_eq, add_sub_add_left_eq_sub, NNReal.coe_one, one_mul, dist_eq_norm,
          norm_eq_abs_coord0]
        simp
    have hf_AC : AbsolutelyContinuousOnInterval f 0 δ :=
      hLip.comp_absolutelyContinuousOnInterval hH.1
    have hf_ne : ∀ t ∈ uIcc (0 : ℝ) δ, f t ≠ 0 := fun t ht ↦
      (one_add_coord0_pos (hH.2.1 t (uIcc_of_le hδ ▸ ht))).ne'
    have hf_deriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) δ → HasDerivAt f (A t 0 * f t) t := by
      rw [uIoc_of_le hδ, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hH.2.2.2] with t ht
      have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 + z 0)
          (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (γ t) := by
        simpa using (EuclideanSpace.proj (0 : Fin 1) :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.const_add 1
      have hcomp := hproj.comp_hasDerivAt t ht
      have hval : (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
          (∑ j : Fin 1, A t j • step4ErrataFrame j (γ t)) = A t 0 * f t := by
        simp [f, step4ErrataFrame_apply, PiLp.proj_apply, mul_comm]
      rwa [hval] at hcomp
    have hFTC := hf_AC.integral_div_eq_log_sub_log hf_ne hf_deriv
    rw [show f 0 = 1 + x 0 by simp [f, hγ0], show f δ = 1 + y 0 by simp [f, hγδ]] at hFTC
    rw [← hFTC, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hδ).trans ?_
    calc ∫ t in (0 : ℝ)..δ, ‖A t 0 * f t / f t‖
        ≤ ∫ _ in (0 : ℝ)..δ, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_ae_restrict hδ
            (hf_AC.intervalIntegrable_div_of_ae_hasDerivAt hf_ne hf_deriv).norm
            intervalIntegrable_const ?_
          rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
          filter_upwards [hnorm, ae_restrict_mem measurableSet_Ioc] with t ht hmem
          have hft_ne : f t ≠ 0 := hf_ne t (by rw [uIcc_of_le hδ]; exact Ioc_subset_Icc_self hmem)
          rwa [mul_div_cancel_right₀ _ hft_ne, Real.norm_eq_abs, ← norm_eq_abs_coord0]
      _ = δ := by simp

/-- Condition `(X1)` holds for `step4ErrataFrame` on `step4ErrataDomain`. -/
lemma conditionX1_step4ErrataFrame : ConditionX1 step4ErrataFrame step4ErrataDomain := by
  have hopen : IsOpen step4ErrataDomain := Metric.isOpen_ball
  have hconn : IsConnected step4ErrataDomain :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 8)).isConnected
      ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hX : ∀ j, ContinuousOn (step4ErrataFrame j) step4ErrataDomain := fun _ ↦
    ((continuous_const.add (EuclideanSpace.proj (0 : Fin 1)).continuous).smul
      continuous_const).continuousOn
  have hfin : ∀ x ∈ step4ErrataDomain, ∀ y ∈ step4ErrataDomain,
      ccEDist step4ErrataFrame step4ErrataDomain x y ≠ ⊤ := fun x hx y hy ↦ by
    rw [ccEDist_step4ErrataFrame_eq hx hy]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨hopen, hconn, hX, hfin⟩, ?_⟩
  have heq : Set.EqOn (Function.uncurry (ccDist step4ErrataFrame step4ErrataDomain))
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        |Real.log (1 + p.2 0) - Real.log (1 + p.1 0)|)
      (step4ErrataDomain ×ˢ step4ErrataDomain) := by
    intro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Function.uncurry_apply_pair, ccDist_def, ccEDist_step4ErrataFrame_eq hx hy,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  have hlog2 : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ Real.log (1 + p.2 0))
      (step4ErrataDomain ×ˢ step4ErrataDomain) :=
    ContinuousOn.log (continuous_const.add ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      continuous_snd)).continuousOn fun p hp ↦ (one_add_coord0_pos hp.2).ne'
  have hlog1 : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ Real.log (1 + p.1 0))
      (step4ErrataDomain ×ˢ step4ErrataDomain) :=
    ContinuousOn.log (continuous_const.add ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      continuous_fst)).continuousOn fun p hp ↦ (one_add_coord0_pos hp.1).ne'
  exact (hlog2.sub hlog1).abs.congr heq

/-- Condition `(X2)` holds for `step4ErrataFrame` on `step4ErrataDomain`. -/
lemma conditionX2_step4ErrataFrame : ConditionX2 step4ErrataFrame step4ErrataDomain := fun _ ↦
  ((contDiff_const.add contDiff_coord0).smul contDiff_const).contDiffOn

/-- Hamiltonian `f(x, s, p) = p₀²` on `ℝ¹ × ℝ × ℝ¹`. -/
@[expose] def step4ErrataF (q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (q.2.2 0) ^ 2

lemma step4ErrataF_def (q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1)) :
    step4ErrataF q = (q.2.2 0) ^ 2 := rfl

@[simp, grind =]
lemma step4ErrataF_apply (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    step4ErrataF (x, s, p) = (p 0) ^ 2 := rfl

/-- Condition `(f1)` holds for `step4ErrataF` on `step4ErrataDomain`. -/
lemma conditionF1_step4ErrataF : ConditionF1 step4ErrataDomain step4ErrataF :=
  ⟨((contDiff_coord0.comp (contDiff_snd.comp contDiff_snd)).pow 2).contDiffOn,
    fun _ _ _ _ ↦ sq_nonneg _⟩

/-- Condition `(f2)` holds for `step4ErrataF` on `step4ErrataDomain`. -/
lemma conditionF2_step4ErrataF : ConditionF2 step4ErrataDomain step4ErrataF := fun _ _ _ ↦
  ConvexOn.isQuasiconvex
    ((even_two.convexOn_pow : ConvexOn ℝ Set.univ fun t : ℝ ↦ t ^ 2).comp_linearMap
      (EuclideanSpace.proj (0 : Fin 1)).toLinearMap)

/-- Constant candidate absolute minimizer `u(x) = 0` on `step4ErrataDomain`. -/
@[expose] def step4ErrataU : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0

lemma step4ErrataU_def : step4ErrataU = fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ) := rfl

@[simp, grind =]
lemma step4ErrataU_apply (x : EuclideanSpace ℝ (Fin 1)) : step4ErrataU x = 0 := rfl

/-- `step4ErrataU` is an absolute minimizer of the supremal functional for
`(step4ErrataFrame, step4ErrataF)` on `step4ErrataDomain`. -/
lemma isAbsoluteMinimizer_step4ErrataU :
    IsAbsoluteMinimizer step4ErrataFrame step4ErrataDomain step4ErrataF step4ErrataU := by
  have hX1 : ∀ j, ContDiffOn ℝ 1 (step4ErrataFrame j) step4ErrataDomain := fun j ↦
    (conditionX2_step4ErrataFrame j).of_le one_le_two
  have hwg : HasWeakXGradOn step4ErrataFrame step4ErrataDomain step4ErrataU
      (classicalXGrad step4ErrataFrame step4ErrataU) :=
    hasWeakXGradOn_of_contDiffOn Metric.isOpen_ball hX1 contDiffOn_const
  have hg_eq : classicalXGrad step4ErrataFrame step4ErrataU = 0 := by
    ext x j; rw [step4ErrataU_def, classicalXGrad_const]; rfl
  have hu_mem : MemWX1p step4ErrataFrame step4ErrataDomain ⊤ step4ErrataU :=
    ⟨(show step4ErrataU = (0 : EuclideanSpace ℝ (Fin 1) → ℝ) from rfl) ▸ MemLp.zero,
      classicalXGrad step4ErrataFrame step4ErrataU, hwg, hg_eq ▸ MemLp.zero⟩
  refine ⟨continuousOn_const, hu_mem, fun V hV v _ _ _ ↦ ?_⟩
  have hF0 : supremalFunctionalWith step4ErrataF step4ErrataU
      (classicalXGrad step4ErrataFrame step4ErrataU) V = 0 := by
    rw [supremalFunctionalWith_def, hg_eq, eLpNormEssSup_eq_zero_iff]
    exact Eventually.of_forall fun x ↦ by simp
  calc supremalFunctional step4ErrataFrame step4ErrataF step4ErrataU V
      ≤ supremalFunctionalWith step4ErrataF step4ErrataU
          (classicalXGrad step4ErrataFrame step4ErrataU) V :=
        supremalFunctional_le_of_hasWeakXGradOn (hwg.mono hV.subset)
    _ = 0 := hF0
    _ ≤ supremalFunctional step4ErrataFrame step4ErrataF v V := bot_le

/-- Test function `φ(x) = x₀ - x₀²` on `step4ErrataDomain`. -/
@[expose] def step4ErrataPhi (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 - (x 0) ^ 2

lemma step4ErrataPhi_def (x : EuclideanSpace ℝ (Fin 1)) :
    step4ErrataPhi x = x 0 - (x 0) ^ 2 := rfl

@[simp, grind =]
lemma step4ErrataPhi_apply (x : EuclideanSpace ℝ (Fin 1)) :
    step4ErrataPhi x = x 0 - (x 0) ^ 2 := rfl

/-- `step4ErrataPhi` is `C²` on `step4ErrataDomain`. -/
lemma contDiffOn_step4ErrataPhi : ContDiffOn ℝ 2 step4ErrataPhi step4ErrataDomain :=
  (contDiff_coord0.sub (contDiff_coord0.pow 2)).contDiffOn

private lemma classicalXGrad_step4ErrataPhi (x : EuclideanSpace ℝ (Fin 1)) :
    classicalXGrad step4ErrataFrame step4ErrataPhi x =
      EuclideanSpace.single 0 ((1 + x 0) * (1 - 2 * x 0)) := by
  have hd : HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * x 0) (x 0) :=
    ((hasDerivAt_id (x 0)).sub (hasDerivAt_pow 2 (x 0))).congr_deriv (by simp)
  exact classicalXGrad_step4_of_hasFDerivAt (hasFDerivAt_comp_coord0 hd)

/-- At `x = 0`, `A_f[φ](0) = 4`. -/
lemma aronssonEval_step4ErrataPhi_zero :
    aronssonEval step4ErrataFrame step4ErrataF step4ErrataPhi 0 = 4 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ step4ErrataDomain :=
    Metric.mem_ball_self (by norm_num)
  have hX1 : ∀ j, ContDiffOn ℝ 1 (step4ErrataFrame j) step4ErrataDomain := fun j ↦
    (conditionX2_step4ErrataFrame j).of_le one_le_two
  have heval := aronssonEval_eq_neg_inner_classicalXGrad Metric.isOpen_ball hX1
    conditionF1_step4ErrataF.contDiffOn_one contDiffOn_step4ErrataPhi h0
  have hXgrad : classicalXGrad step4ErrataFrame
      (fun y ↦ step4ErrataF (y, step4ErrataPhi y,
        classicalXGrad step4ErrataFrame step4ErrataPhi y)) 0 =
      EuclideanSpace.single 0 (-2) := by
    have heq : (fun y ↦ step4ErrataF (y, step4ErrataPhi y,
        classicalXGrad step4ErrataFrame step4ErrataPhi y)) =
        fun y ↦ ((1 + y 0) * (1 - 2 * y 0)) ^ 2 := by
      ext y; simp [classicalXGrad_step4ErrataPhi]
    have ha : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 (0 : ℝ) :=
      ((hasDerivAt_id (0 : ℝ)).const_add 1).congr_deriv (by norm_num)
    have hb : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) (0 : ℝ) :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul 2)).congr_deriv
        (by norm_num)
    have hd2 : HasDerivAt (fun t : ℝ ↦ ((1 + t) * (1 - 2 * t)) ^ 2) (-2) (0 : ℝ) :=
      ((ha.mul hb).pow 2).congr_deriv (by norm_num)
    rw [heq]
    simpa using classicalXGrad_step4_of_hasFDerivAt
      (hasFDerivAt_comp_coord0 (x := (0 : EuclideanSpace ℝ (Fin 1))) hd2)
  have hdp : partialP step4ErrataF
      (0, step4ErrataPhi 0, classicalXGrad step4ErrataFrame step4ErrataPhi 0) =
      EuclideanSpace.single 0 2 := by
    rw [partialP_apply]
    have hgrad : HasGradientAt (fun r : EuclideanSpace ℝ (Fin 1) ↦
        step4ErrataF (0, step4ErrataPhi 0, r))
        (EuclideanSpace.single 0 2) (classicalXGrad step4ErrataFrame step4ErrataPhi 0) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hasFDerivAt_coord0 _).pow 2).congr_fderiv ?_
      ext v; simp [classicalXGrad_step4ErrataPhi, PiLp.inner_apply, PiLp.proj_apply]; ring
    exact hgrad.gradient
  rw [heval, hXgrad, hdp, PiLp.inner_apply, Fin.sum_univ_one]
  simp [RCLike.inner_apply]; norm_num

/-- Scalar change-of-variables function `G(s) = s + s² / 2` (`β = 1`) from line 842. -/
@[expose] noncomputable def step4ErrataG (s : ℝ) : ℝ := s + s ^ 2 / 2

lemma step4ErrataG_def (s : ℝ) : step4ErrataG s = s + s ^ 2 / 2 := rfl

@[simp, grind =]
lemma step4ErrataG_apply (s : ℝ) : step4ErrataG s = s + s ^ 2 / 2 := rfl

/-- Literal Step 4 transformed Hamiltonian `g` from line 805 with `u(0) = 0`, `q = -e₀`,
`C(0)^T · q = -e₀`, and `G(s) = s + s² / 2`. -/
@[expose] noncomputable def step4ErrataLitHamiltonian
    (q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  step4ErrataF (q.1, (-q.1 0) + step4ErrataG q.2.1,
    EuclideanSpace.single 0 (-1 + (1 + q.2.1) * q.2.2 0))

lemma step4ErrataLitHamiltonian_def
    (q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1)) :
    step4ErrataLitHamiltonian q =
      step4ErrataF (q.1, (-q.1 0) + step4ErrataG q.2.1,
        EuclideanSpace.single 0 (-1 + (1 + q.2.1) * q.2.2 0)) := rfl

@[simp, grind =]
lemma step4ErrataLitHamiltonian_apply (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 1)) :
    step4ErrataLitHamiltonian (x, s, p) = (-1 + (1 + s) * p 0) ^ 2 := by
  simp [step4ErrataLitHamiltonian_def]

/-- Transformed candidate `ū(x) = √(1 + 2 x₀) - 1` defined by `u(x) = u(0) + q · x + G(ū(x))`
at line 810. -/
@[expose] noncomputable def step4ErrataUBar (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt (1 + 2 * x 0) - 1

lemma step4ErrataUBar_def (x : EuclideanSpace ℝ (Fin 1)) :
    step4ErrataUBar x = Real.sqrt (1 + 2 * x 0) - 1 := rfl

@[simp, grind =]
lemma step4ErrataUBar_apply (x : EuclideanSpace ℝ (Fin 1)) :
    step4ErrataUBar x = Real.sqrt (1 + 2 * x 0) - 1 := rfl

/-- Transformed test function `φ̄(x) = √(1 + 2 (2 x₀ - x₀²)) - 1` defined by
`φ(x) = φ(0) + q · x + G(φ̄(x))` at line 813. -/
@[expose] noncomputable def step4ErrataPhiBar (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt (1 + 2 * (2 * x 0 - (x 0) ^ 2)) - 1

lemma step4ErrataPhiBar_def (x : EuclideanSpace ℝ (Fin 1)) :
    step4ErrataPhiBar x = Real.sqrt (1 + 2 * (2 * x 0 - (x 0) ^ 2)) - 1 := rfl

@[simp, grind =]
lemma step4ErrataPhiBar_apply (x : EuclideanSpace ℝ (Fin 1)) :
    step4ErrataPhiBar x = Real.sqrt (1 + 2 * (2 * x 0 - (x 0) ^ 2)) - 1 := rfl

/-- `step4ErrataUBar 0 = 0`. -/
lemma step4ErrataUBar_zero : step4ErrataUBar 0 = 0 := by simp

/-- `step4ErrataPhiBar 0 = 0`. -/
lemma step4ErrataPhiBar_zero : step4ErrataPhiBar 0 = 0 := by simp

/-- On `step4ErrataDomain`, `step4ErrataUBar` satisfies `u(x) = u(0) + q · x + G(ū(x))`
(line 810). -/
lemma step4ErrataU_eq_transform {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ step4ErrataDomain) :
    step4ErrataU x = step4ErrataU 0 + (-x 0) + step4ErrataG (step4ErrataUBar x) := by
  have hG : step4ErrataG (step4ErrataUBar x) = x 0 := by
    rw [step4ErrataG_apply, step4ErrataUBar_apply]
    have halg : (Real.sqrt (1 + 2 * x 0) - 1) + (Real.sqrt (1 + 2 * x 0) - 1) ^ 2 / 2 =
        ((Real.sqrt (1 + 2 * x 0)) ^ 2 - 1) / 2 := by ring
    rw [halg, Real.sq_sqrt (one_add_two_coord0_pos hx).le]
    ring
  rw [step4ErrataU_apply, step4ErrataU_apply, hG]
  ring

/-- On `step4ErrataDomain`, `step4ErrataPhiBar` satisfies `φ(x) = φ(0) + q · x + G(φ̄(x))`
(line 813). -/
lemma step4ErrataPhi_eq_transform {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ step4ErrataDomain) :
    step4ErrataPhi x = step4ErrataPhi 0 + (-x 0) + step4ErrataG (step4ErrataPhiBar x) := by
  have hG : step4ErrataG (step4ErrataPhiBar x) = 2 * x 0 - (x 0) ^ 2 := by
    rw [step4ErrataG_apply, step4ErrataPhiBar_apply]
    have halg : (Real.sqrt (1 + 2 * (2 * x 0 - (x 0) ^ 2)) - 1) +
          (Real.sqrt (1 + 2 * (2 * x 0 - (x 0) ^ 2)) - 1) ^ 2 / 2 =
        ((Real.sqrt (1 + 2 * (2 * x 0 - (x 0) ^ 2))) ^ 2 - 1) / 2 := by ring
    rw [halg, Real.sq_sqrt (step4PhiBar_radicand_pos hx).le]
    ring
  rw [step4ErrataPhi_apply, step4ErrataPhi_apply, hG]
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self,
    zero_add]
  ring

/-- `step4ErrataPhiBar` is `C²` on `step4ErrataDomain`. -/
lemma contDiffOn_step4ErrataPhiBar : ContDiffOn ℝ 2 step4ErrataPhiBar step4ErrataDomain := by
  have hrad : ContDiffOn ℝ 2
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 + 2 * (2 * x 0 - (x 0) ^ 2)) step4ErrataDomain :=
    (contDiff_const.add (contDiff_const.mul
      ((contDiff_const.mul contDiff_coord0).sub (contDiff_coord0.pow 2)))).contDiffOn
  exact (hrad.sqrt fun x hx ↦ (step4PhiBar_radicand_pos hx).ne').sub contDiffOn_const

/-- Condition `(f1)` holds for `step4ErrataLitHamiltonian` on `step4ErrataDomain`. -/
lemma conditionF1_step4ErrataLitHamiltonian :
    ConditionF1 step4ErrataDomain step4ErrataLitHamiltonian := by
  have hcd : ContDiff ℝ 2 step4ErrataLitHamiltonian := by
    have heq : step4ErrataLitHamiltonian = fun q ↦ (-1 + (1 + q.2.1) * q.2.2 0) ^ 2 := by
      ext ⟨x, s, p⟩
      simp
    rw [heq]
    exact (contDiff_const.add ((contDiff_const.add (contDiff_fst.comp contDiff_snd)).mul
      (contDiff_coord0.comp (contDiff_snd.comp contDiff_snd)))).pow 2
  exact ⟨hcd.contDiffOn, fun x _ s p ↦ by simp [sq_nonneg]⟩

/-- Condition `(f2)` holds for `step4ErrataLitHamiltonian` on `step4ErrataDomain`. -/
lemma conditionF2_step4ErrataLitHamiltonian :
    ConditionF2 step4ErrataDomain step4ErrataLitHamiltonian := fun x _ s ↦
  ConvexOn.isQuasiconvex ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ by
    simp only [step4ErrataLitHamiltonian_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hcomb : -1 + (1 + s) * (a * p₁ 0 + b * p₂ 0) =
        a * (-1 + (1 + s) * p₁ 0) + b * (-1 + (1 + s) * p₂ 0) := by
      calc -1 + (1 + s) * (a * p₁ 0 + b * p₂ 0)
          = -(a + b) + (1 + s) * (a * p₁ 0 + b * p₂ 0) := by rw [hab]
        _ = a * (-1 + (1 + s) * p₁ 0) + b * (-1 + (1 + s) * p₂ 0) := by ring
    rw [hcomb]
    exact (even_two.convexOn_pow : ConvexOn ℝ Set.univ fun t : ℝ ↦ t ^ 2).2
      (mem_univ _) (mem_univ _) ha hb hab⟩

private lemma step4ErrataLitHamiltonian_phiBar_eq {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ step4ErrataDomain) :
    step4ErrataLitHamiltonian (x, step4ErrataPhiBar x,
      classicalXGrad step4ErrataFrame step4ErrataPhiBar x) =
      (1 - 2 * (x 0) ^ 2) ^ 2 := by
  have hrad_pos := step4PhiBar_radicand_pos hx
  have hrad_ne : Real.sqrt (1 + 2 * (2 * x 0 - (x 0) ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad_pos).ne'
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 + 2 * (2 * t - t ^ 2)) (2 * (2 - 2 * x 0)) (x 0) :=
    ((((hasDerivAt_id (x 0)).const_mul 2).sub (hasDerivAt_pow 2 (x 0))).const_mul 2).const_add
      1 |>.congr_deriv (by simp)
  have hd_phi : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + 2 * (2 * t - t ^ 2)) - 1)
      (2 * (2 - 2 * x 0) / (2 * Real.sqrt (1 + 2 * (2 * x 0 - (x 0) ^ 2)))) (x 0) :=
    (hd_inner.sqrt hrad_pos.ne').sub_const 1
  have hXphi : classicalXGrad step4ErrataFrame step4ErrataPhiBar x =
      EuclideanSpace.single 0
        ((1 + x 0) * (2 * (2 - 2 * x 0) / (2 * Real.sqrt (1 + 2 * (2 * x 0 - (x 0) ^ 2))))) :=
    classicalXGrad_step4_of_hasFDerivAt (hasFDerivAt_comp_coord0 hd_phi)
  rw [step4ErrataLitHamiltonian_apply, hXphi,
    show 1 + step4ErrataPhiBar x = Real.sqrt (1 + 2 * (2 * x 0 - (x 0) ^ 2)) by
      simp [step4ErrataPhiBar_apply],
    PiLp.single_eq_same,
    show (1 + x 0) * (2 * (2 - 2 * x 0) / (2 * Real.sqrt (1 + 2 * (2 * x 0 - (x 0) ^ 2)))) =
      ((1 + x 0) * (2 - 2 * x 0)) / Real.sqrt (1 + 2 * (2 * x 0 - (x 0) ^ 2)) by ring,
    mul_div_cancel₀ _ hrad_ne]
  ring

/-- Refutation of line 823: `g(x, φ̄(x), Xφ̄(x)) ≠ f(x, φ(x), Xφ(x))` for every `x ≠ 0` in
`step4ErrataDomain`. -/
lemma step4ErrataLitHamiltonian_ne_step4ErrataF :
    ∀ x ∈ step4ErrataDomain, x ≠ 0 →
      step4ErrataLitHamiltonian (x, step4ErrataPhiBar x,
        classicalXGrad step4ErrataFrame step4ErrataPhiBar x) ≠
      step4ErrataF (x, step4ErrataPhi x, classicalXGrad step4ErrataFrame step4ErrataPhi x) := by
  intro x hx hx0
  rw [step4ErrataLitHamiltonian_phiBar_eq hx, step4ErrataF_apply, classicalXGrad_step4ErrataPhi,
    PiLp.single_eq_same]
  intro heq
  have hx0_ne : x 0 ≠ 0 := fun h ↦ hx0 (by rw [eq_smul_single0 x, h, zero_smul])
  have hdom := abs_lt.mp (mem_step4ErrataDomain_iff.mp hx)
  have hfac : ((1 - 2 * (x 0) ^ 2) - (1 + x 0) * (1 - 2 * x 0)) *
      ((1 - 2 * (x 0) ^ 2) + (1 + x 0) * (1 - 2 * x 0)) = 0 := by linarith
  have hdiff_eq : (1 - 2 * (x 0) ^ 2) - (1 + x 0) * (1 - 2 * x 0) = x 0 := by ring
  have hsum_pos : 0 < (1 - 2 * (x 0) ^ 2) + (1 + x 0) * (1 - 2 * x 0) := by
    have hsq : (x 0) ^ 2 < 1 / 64 := by nlinarith [hdom.1, hdom.2]
    linarith [show (1 - 2 * (x 0) ^ 2) + (1 + x 0) * (1 - 2 * x 0) =
      2 - x 0 - 4 * (x 0) ^ 2 by ring]
  rw [hdiff_eq] at hfac
  rcases mul_eq_zero.mp hfac with h | h
  · exact hx0_ne h
  · linarith

/-- Refutation of line 833: `A_g[φ̄](0) = 0 ≠ G'(0) A_f[φ](0)`. -/
lemma aronssonEval_step4ErrataLitHamiltonian_phiBar_zero :
    aronssonEval step4ErrataFrame step4ErrataLitHamiltonian step4ErrataPhiBar 0 = 0 ∧
      (0 : ℝ) ≠ (1 : ℝ) * aronssonEval step4ErrataFrame step4ErrataF step4ErrataPhi 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ step4ErrataDomain :=
    Metric.mem_ball_self (by norm_num)
  have hX1 : ∀ j, ContDiffOn ℝ 1 (step4ErrataFrame j) step4ErrataDomain := fun j ↦
    (conditionX2_step4ErrataFrame j).of_le one_le_two
  have heval := aronssonEval_eq_neg_inner_classicalXGrad Metric.isOpen_ball hX1
    conditionF1_step4ErrataLitHamiltonian.contDiffOn_one contDiffOn_step4ErrataPhiBar h0
  have hev : (fun y ↦ step4ErrataLitHamiltonian (y, step4ErrataPhiBar y,
      classicalXGrad step4ErrataFrame step4ErrataPhiBar y)) =ᶠ[𝓝 0]
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 - 2 * (y 0) ^ 2) ^ 2) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0) fun y hy ↦
      step4ErrataLitHamiltonian_phiBar_eq hy
  have hfd0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 - 2 * (y 0) ^ 2) ^ 2) 0 = 0 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t ^ 2) 0 (0 : ℝ) :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2)).congr_deriv (by norm_num)
    have hd : HasDerivAt (fun t : ℝ ↦ (1 - 2 * t ^ 2) ^ 2) 0 (0 : ℝ) :=
      (hd1.pow 2).congr_deriv (by norm_num)
    simpa using (hasFDerivAt_comp_coord0 (x := (0 : EuclideanSpace ℝ (Fin 1))) hd).fderiv
  have hXgrad : classicalXGrad step4ErrataFrame
      (fun y ↦ step4ErrataLitHamiltonian (y, step4ErrataPhiBar y,
        classicalXGrad step4ErrataFrame step4ErrataPhiBar y)) 0 = 0 := by
    ext j; fin_cases j
    rw [classicalXGrad_apply, hev.fderiv_eq, hfd0, zero_apply]; rfl
  have hAg0 : aronssonEval step4ErrataFrame step4ErrataLitHamiltonian step4ErrataPhiBar 0 = 0 := by
    rw [heval, hXgrad, inner_zero_left, neg_zero]
  refine ⟨hAg0, ?_⟩
  rw [aronssonEval_step4ErrataPhi_zero]; norm_num

private lemma log_sub_log_bounds {r : ℝ} (hr0 : 0 < r) (hr8 : r < 1 / 8) :
    2 * r < Real.log (1 + r) - Real.log (1 - r) ∧
      Real.log (1 + r) - Real.log (1 - r) ≤ 2 * r * (1 + 2 * r ^ 2) := by
  have hr1 : r < 1 := by linarith
  have hlog_div : Real.log ((1 + r) / (1 - r)) = Real.log (1 + r) - Real.log (1 - r) :=
    Real.log_div (by linarith) (by linarith)
  have hlow_sum := Real.sum_range_le_log_div hr0.le hr1 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hlow_sum
  have hlow : 2 * r < Real.log (1 + r) - Real.log (1 - r) := by
    have hr3 : 0 < r ^ 3 / 3 := by positivity
    rw [← hlog_div]; norm_num at hlow_sum; linarith
  have hup_sum := Real.log_div_le_sum_range_add hr0.le hr1 1
  rw [Finset.sum_range_one] at hup_sum
  have h1mr2 : (1 / 2 : ℝ) ≤ 1 - r ^ 2 := by nlinarith
  have hdiv_le : r ^ 3 / (1 - r ^ 2) ≤ 2 * r ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hr0.le 3]
  have hup : Real.log (1 + r) - Real.log (1 - r) ≤ 2 * r * (1 + 2 * r ^ 2) := by
    rw [← hlog_div]; norm_num at hup_sum; linarith
  exact ⟨hlow, hup⟩

private lemma supremalFunctional_step4ErrataUBar_ge {r : ℝ} (hr0 : 0 < r) (hr8 : r < 1 / 8) :
    ENNReal.ofReal (r ^ 2) ≤
      supremalFunctional step4ErrataFrame step4ErrataLitHamiltonian step4ErrataUBar
        (Metric.ball 0 r) := by
  let V : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 r
  have hV_sub : V ⊆ step4ErrataDomain := Metric.ball_subset_ball hr8.le
  have hu_cd : ContDiffOn ℝ 1 step4ErrataUBar V := by
    have h1 : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 + 2 * x 0) step4ErrataDomain :=
      (contDiff_const.add (contDiff_const.mul (contDiff_coord0.of_le one_le_two))).contDiffOn
    exact ((h1.sqrt fun x hx ↦ (one_add_two_coord0_pos hx).ne').sub contDiffOn_const).mono hV_sub
  have hX1 : ∀ j, ContDiffOn ℝ 1 (step4ErrataFrame j) V := fun j ↦
    ((conditionX2_step4ErrataFrame j).of_le one_le_two).mono hV_sub
  have hwg := hasWeakXGradOn_of_contDiffOn Metric.isOpen_ball hX1 hu_cd
  rw [supremalFunctional_eq_of_unique_ae hwg fun g' hg' ↦
    hasWeakXGradOn_unique_ae Metric.isOpen_ball hg' hwg]
  have hham : ∀ x ∈ V,
      step4ErrataLitHamiltonian (x, step4ErrataUBar x,
        classicalXGrad step4ErrataFrame step4ErrataUBar x) = (x 0) ^ 2 := fun x hx ↦ by
    have hpos := one_add_two_coord0_pos (hV_sub hx)
    have hsq_ne : Real.sqrt (1 + 2 * x 0) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 (x 0) :=
      ((hasDerivAt_id (x 0)).const_mul 2).const_add 1 |>.congr_deriv (by simp)
    have hd_u : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + 2 * t) - 1)
        (2 / (2 * Real.sqrt (1 + 2 * x 0))) (x 0) := (hd_inner.sqrt hpos.ne').sub_const 1
    have hXu : classicalXGrad step4ErrataFrame step4ErrataUBar x =
        EuclideanSpace.single 0 ((1 + x 0) * (2 / (2 * Real.sqrt (1 + 2 * x 0)))) :=
      classicalXGrad_step4_of_hasFDerivAt (hasFDerivAt_comp_coord0 hd_u)
    rw [step4ErrataLitHamiltonian_apply, hXu,
      show 1 + step4ErrataUBar x = Real.sqrt (1 + 2 * x 0) by simp [step4ErrataUBar_apply],
      PiLp.single_eq_same]
    field_simp [hsq_ne]; ring
  have hwith_eq : supremalFunctionalWith step4ErrataLitHamiltonian step4ErrataUBar
      (classicalXGrad step4ErrataFrame step4ErrataUBar) V =
      eLpNormEssSup (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2) (volume.restrict V) := by
    rw [supremalFunctionalWith_def]
    exact eLpNormEssSup_congr_ae ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono hham)
  rw [hwith_eq]
  by_contra hlt
  push Not at hlt
  have hfin : eLpNormEssSup (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2)
      (volume.restrict V) ≠ ⊤ := ne_top_of_lt hlt
  let c : ℝ := (eLpNormEssSup (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2)
    (volume.restrict V)).toReal
  have hc_lt : c < r ^ 2 :=
    (ENNReal.toReal_ofReal (sq_nonneg r)) ▸ ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
  have hae_le : ∀ᵐ x ∂volume.restrict V, (x 0) ^ 2 ≤ c := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2) (volume.restrict V)] with x hx
    rw [Real.eNorm_eq_ofReal (sq_nonneg (x 0))] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hx
  let f_sq : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 2
  have hf_cont : Continuous f_sq := ((EuclideanSpace.proj (0 : Fin 1)).continuous).pow 2
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x ∈ V | c < f_sq x}
  have hS_ne : S.Nonempty := by
    let s : ℝ := Real.sqrt (max c 0)
    have hs_lt : s < r := (Real.sqrt_lt' hr0).mpr (max_lt hc_lt (sq_pos_of_pos hr0))
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    let t : ℝ := (s + r) / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ht_lt : t < r := by dsimp [t]; linarith
    have hs_lt_t : s < t := by dsimp [t]; linarith
    have hsq_gt : c < t ^ 2 := by
      have hs2 : s ^ 2 = max c 0 := Real.sq_sqrt (le_max_right c 0)
      have hst2 : s ^ 2 < t ^ 2 := by nlinarith
      exact (le_max_left c 0).trans_lt (hs2 ▸ hst2)
    refine ⟨t • EuclideanSpace.single 0 1, ?_, by simp [f_sq, hsq_gt]⟩
    rw [Metric.mem_ball, dist_zero_right, norm_eq_abs_coord0]
    simp [abs_of_pos ht_pos, ht_lt]
  have hS_pos : 0 < volume S :=
    (Metric.isOpen_ball.inter (isOpen_lt continuous_const hf_cont)).measure_pos volume hS_ne
  have hS_zero : volume S = 0 := by
    rw [show S = V ∩ {x : EuclideanSpace ℝ (Fin 1) | c < f_sq x} from rfl, inter_comm,
      ← Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
    rw [ae_iff] at hae_le
    simpa only [not_le] using hae_le
  exact hS_pos.ne' hS_zero

/-- Refutation of line 816: for every open neighborhood `W ⊆ step4ErrataDomain` of `0`,
`step4ErrataUBar` fails to be an absolute minimizer for `step4ErrataLitHamiltonian` on `W`. -/
lemma not_isAbsoluteMinimizer_step4ErrataUBar :
    ∀ W ⊆ step4ErrataDomain, IsOpen W → (0 : EuclideanSpace ℝ (Fin 1)) ∈ W →
      ¬ IsAbsoluteMinimizer step4ErrataFrame W step4ErrataLitHamiltonian step4ErrataUBar := by
  intro W hW_sub hW_open hW0 hmin
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hW_open 0 hW0
  let r : ℝ := min (r₀ / 2) (1 / 16)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (by norm_num)
  have hr_lt8 : r < 1 / 8 := (min_le_right _ _).trans_lt (by norm_num)
  have hball_W : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r ⊆ W :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₀))).trans hr₀_sub
  let V : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 r
  have hV_ccW : CompactlyContained V W := CompactlyContained.ball_of_closedBall_subset hball_W
  have hV_ccDom : CompactlyContained V step4ErrataDomain := hV_ccW.mono_right hW_sub
  let D : ℝ := Real.log (1 + r) - Real.log (1 - r)
  obtain ⟨hD_low, hD_up⟩ := log_sub_log_bounds hr_pos hr_lt8
  have hD_pos : 0 < D := by linarith
  let A : ℝ := 2 * r / D
  have hA_pos : 0 < A := div_pos (by positivity) hD_pos
  have hA_lt1 : A < 1 := (div_lt_one hD_pos).mpr hD_low
  have hA_sq_lt : (A - 1) ^ 2 < r ^ 2 := by
    have hA_lb : 1 / (1 + 2 * r ^ 2) ≤ A := by
      rw [div_le_div_iff₀ (by positivity) hD_pos, one_mul]; exact hD_up
    have h1mA_ub : 1 - A ≤ 2 * r ^ 2 := by
      have h1 : 1 - A ≤ 1 - 1 / (1 + 2 * r ^ 2) := sub_le_sub_left hA_lb 1
      have h2 : 1 - 1 / (1 + 2 * r ^ 2) = 2 * r ^ 2 / (1 + 2 * r ^ 2) := by field_simp; ring
      exact h1.trans (h2 ▸ div_le_self (by positivity) (by linarith [sq_nonneg r]))
    have h1mA_nonneg : 0 ≤ 1 - A := sub_nonneg.mpr hA_lt1.le
    have h4r2 : 4 * r ^ 2 < 1 := by nlinarith [hr_pos, hr_lt8]
    nlinarith [sq_pos_of_pos hr_pos]
  let rad : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ 1 + 2 * (A * (Real.log (1 + x 0) - Real.log (1 - r)) - r)
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sqrt (rad x) - 1
  have hrad_pos : ∀ x ∈ step4ErrataDomain, 0 < rad x := fun x hx ↦ by
    have hx_add : 7 / 8 < 1 + x 0 := by linarith [(abs_lt.mp (mem_step4ErrataDomain_iff.mp hx)).1]
    have hlog_1mr_neg : Real.log (1 - r) < 0 := Real.log_neg (by linarith) (by linarith)
    have hlog_78 : -1 / 7 ≤ Real.log (7 / 8) := by
      linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 7 / 8 by norm_num)]
    have hlog_lb : -1 / 7 < Real.log (1 + x 0) - Real.log (1 - r) := by
      linarith [Real.log_lt_log (by norm_num) hx_add]
    by_cases hnonneg : 0 ≤ Real.log (1 + x 0) - Real.log (1 - r)
    · have := mul_nonneg hA_pos.le hnonneg; dsimp [rad]; linarith
    · push Not at hnonneg
      have := show Real.log (1 + x 0) - Real.log (1 - r) ≤
        A * (Real.log (1 + x 0) - Real.log (1 - r)) by nlinarith [hA_lt1]
      dsimp [rad]; linarith
  have hv_cd : ContDiffOn ℝ 1 v step4ErrataDomain := by
    have hlog : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.log (1 + x 0))
        step4ErrataDomain :=
      (contDiff_const.add (contDiff_coord0.of_le one_le_two)).contDiffOn.log
        fun x hx ↦ (one_add_coord0_pos hx).ne'
    have hrad_cd : ContDiffOn ℝ 1 rad step4ErrataDomain :=
      contDiffOn_const.add (contDiffOn_const.mul
        ((contDiffOn_const.mul (hlog.sub contDiffOn_const)).sub contDiffOn_const))
    exact (hrad_cd.sqrt fun x hx ↦ (hrad_pos x hx).ne').sub contDiffOn_const
  have hX1_dom : ∀ j, ContDiffOn ℝ 1 (step4ErrataFrame j) step4ErrataDomain := fun j ↦
    (conditionX2_step4ErrataFrame j).of_le one_le_two
  have hv_bd : Set.EqOn v step4ErrataUBar (frontier V) := fun x hx ↦ by
    have hsphere : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) r :=
      Metric.frontier_ball_subset_sphere hx
    rw [Metric.mem_sphere, dist_zero_right, norm_eq_abs_coord0] at hsphere
    rcases abs_eq hr_pos.le |>.mp hsphere with hxr | hxr
    · have hrad_eq : rad x = 1 + 2 * x 0 := by
        dsimp [rad]
        rw [hxr, show Real.log (1 + r) - Real.log (1 - r) = D from rfl,
          div_mul_cancel₀ _ hD_pos.ne']
        ring
      simp [v, step4ErrataUBar_apply, hrad_eq]
    · have hlog_eq : Real.log (1 + x 0) - Real.log (1 - r) = 0 := by
        rw [hxr, ← sub_eq_add_neg, sub_self]
      have hrad_eq : rad x = 1 + 2 * x 0 := by dsimp [rad]; rw [hlog_eq, hxr]; ring
      simp [v, step4ErrataUBar_apply, hrad_eq]
  have hv_wg : HasWeakXGradOn step4ErrataFrame V v (classicalXGrad step4ErrataFrame v) :=
    hasWeakXGradOn_of_contDiffOn hV_ccDom.isOpen
      (fun j ↦ (hX1_dom j).mono hV_ccDom.subset) (hv_cd.mono hV_ccDom.subset)
  have hv_ham : ∀ x ∈ V,
      step4ErrataLitHamiltonian (x, v x, classicalXGrad step4ErrataFrame v x) =
        (A - 1) ^ 2 := fun x hx ↦ by
    have hx_dom := hV_ccDom.subset hx
    have hrp := hrad_pos x hx_dom
    have h1x : 1 + x 0 ≠ 0 := (one_add_coord0_pos hx_dom).ne'
    have hsq_ne : Real.sqrt (rad x) ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x 0)⁻¹) (x 0) :=
      (((hasDerivAt_id (x 0)).const_add 1).log h1x).congr_deriv (by simp)
    have hd_rad : HasDerivAt
        (fun t : ℝ ↦ 1 + 2 * (A * (Real.log (1 + t) - Real.log (1 - r)) - r))
        (2 * (A * (1 + x 0)⁻¹)) (x 0) :=
      ((((hd_log.sub_const (Real.log (1 - r))).const_mul A).sub_const r).const_mul 2).const_add 1
    have hd_v : HasDerivAt
        (fun t : ℝ ↦ Real.sqrt (1 + 2 * (A * (Real.log (1 + t) - Real.log (1 - r)) - r)) - 1)
        (2 * (A * (1 + x 0)⁻¹) / (2 * Real.sqrt (rad x))) (x 0) :=
      (hd_rad.sqrt hrp.ne').sub_const 1
    have hXv : classicalXGrad step4ErrataFrame v x =
        EuclideanSpace.single 0
          ((1 + x 0) * (2 * (A * (1 + x 0)⁻¹) / (2 * Real.sqrt (rad x)))) :=
      classicalXGrad_step4_of_hasFDerivAt (hasFDerivAt_comp_coord0 hd_v)
    rw [step4ErrataLitHamiltonian_apply, hXv, show 1 + v x = Real.sqrt (rad x) by simp [v],
      PiLp.single_eq_same]
    field_simp [h1x, hsq_ne]; ring
  have hFv_ub : supremalFunctional step4ErrataFrame step4ErrataLitHamiltonian v V ≤
      ENNReal.ofReal ((A - 1) ^ 2) :=
    (supremalFunctional_le_of_hasWeakXGradOn hv_wg).trans <| supremalFunctionalWith_le_of_ae_le
      ((ae_restrict_mem hV_ccDom.isOpen.measurableSet).mono fun x hx ↦
        (hv_ham x hx).symm ▸ sq_nonneg _)
      ((ae_restrict_mem hV_ccDom.isOpen.measurableSet).mono fun x hx ↦ (hv_ham x hx).le)
  have hmin_ineq := hmin.2.2 V hV_ccW v (hv_cd.continuousOn.mono hV_ccDom.closure_subset)
    (memWX1p_of_contDiffOn_of_compactlyContained Metric.isOpen_ball hX1_dom hV_ccDom hv_cd ⊤) hv_bd
  have hstrict : ENNReal.ofReal ((A - 1) ^ 2) < ENNReal.ofReal (r ^ 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hr_pos)).mpr hA_sq_lt
  exact ((supremalFunctional_step4ErrataUBar_ge hr_pos hr_lt8).trans
    (hmin_ineq.trans hFv_ub)).not_gt hstrict

/-- Complete witness for the Step 4 change-of-variables discrepancy (lines 803–858): all
standing hypotheses `(X1)`, `(X2)`, `(f1)`, `(f2)` hold for `(step4ErrataFrame, step4ErrataF)` on
`step4ErrataDomain`, `step4ErrataU` is an absolute minimizer, `step4ErrataPhi` satisfies
`A_f[φ](0) = 4 > 0`, and the literal transformed objects `(step4ErrataLitHamiltonian,
step4ErrataUBar, step4ErrataPhiBar)` satisfy `(f1)`, `(f2)`, `C²` regularity, and lines 810/813,
while refuting lines 816, 823, and 833. -/
theorem errata_step4_counterexample :
    ConditionX1 step4ErrataFrame step4ErrataDomain ∧
    ConditionX2 step4ErrataFrame step4ErrataDomain ∧
    ConditionF1 step4ErrataDomain step4ErrataF ∧
    ConditionF2 step4ErrataDomain step4ErrataF ∧
    IsAbsoluteMinimizer step4ErrataFrame step4ErrataDomain step4ErrataF step4ErrataU ∧
    ContDiffOn ℝ 2 step4ErrataPhi step4ErrataDomain ∧
    aronssonEval step4ErrataFrame step4ErrataF step4ErrataPhi 0 = 4 ∧
    ConditionF1 step4ErrataDomain step4ErrataLitHamiltonian ∧
    ConditionF2 step4ErrataDomain step4ErrataLitHamiltonian ∧
    ContDiffOn ℝ 2 step4ErrataPhiBar step4ErrataDomain ∧
    step4ErrataUBar 0 = 0 ∧
    step4ErrataPhiBar 0 = 0 ∧
    (∀ x ∈ step4ErrataDomain,
      step4ErrataU x = step4ErrataU 0 + (-x 0) + step4ErrataG (step4ErrataUBar x)) ∧
    (∀ x ∈ step4ErrataDomain,
      step4ErrataPhi x = step4ErrataPhi 0 + (-x 0) + step4ErrataG (step4ErrataPhiBar x)) ∧
    (∀ x ∈ step4ErrataDomain, x ≠ 0 →
      step4ErrataLitHamiltonian (x, step4ErrataPhiBar x,
        classicalXGrad step4ErrataFrame step4ErrataPhiBar x) ≠
      step4ErrataF (x, step4ErrataPhi x, classicalXGrad step4ErrataFrame step4ErrataPhi x)) ∧
    (aronssonEval step4ErrataFrame step4ErrataLitHamiltonian step4ErrataPhiBar 0 = 0 ∧
      (0 : ℝ) ≠ (1 : ℝ) * aronssonEval step4ErrataFrame step4ErrataF step4ErrataPhi 0) ∧
    (∀ W ⊆ step4ErrataDomain, IsOpen W → (0 : EuclideanSpace ℝ (Fin 1)) ∈ W →
      ¬ IsAbsoluteMinimizer step4ErrataFrame W step4ErrataLitHamiltonian step4ErrataUBar) :=
  ⟨conditionX1_step4ErrataFrame, conditionX2_step4ErrataFrame, conditionF1_step4ErrataF,
   conditionF2_step4ErrataF, isAbsoluteMinimizer_step4ErrataU, contDiffOn_step4ErrataPhi,
   aronssonEval_step4ErrataPhi_zero, conditionF1_step4ErrataLitHamiltonian,
   conditionF2_step4ErrataLitHamiltonian, contDiffOn_step4ErrataPhiBar, step4ErrataUBar_zero,
   step4ErrataPhiBar_zero, fun _ hx ↦ step4ErrataU_eq_transform hx,
   fun _ hx ↦ step4ErrataPhi_eq_transform hx, step4ErrataLitHamiltonian_ne_step4ErrataF,
   aronssonEval_step4ErrataLitHamiltonian_phiBar_zero, not_isAbsoluteMinimizer_step4ErrataUBar⟩

end Step4Discrepancy

end Papers.arxiv_2202_14008
