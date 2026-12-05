module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.LargeDeviations.Varadhan
public import Papers.arxiv_2205_09291.LaplaceUpper
public import Papers.arxiv_2205_09291.LowerBound
public import Papers.arxiv_2205_09291.RateGoodness
public import Papers.arxiv_2205_09291.ReinforcedModel
public import TauCeti.Probability.LargeDeviations.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Large Deviation Principle for Empirical Measures of Reinforced Chains on Finite Spaces

This module assembles the main results of Budhiraja and Waterbury (`arXiv:2205.09291v1`),
combining the Laplace principle upper bound (`laplace_upper_bound`), the Laplace principle lower
bound (`laplace_lower_bound`), and compactness of sublevel sets
(`isGoodRateFunction_rateFunENNReal`) via Bryc's inverse Varadhan theorem
(`TauCeti.Probability.hasLDP_brycRate_of_compactSpace`) to establish the full Large Deviation
Principle (`thm:ldp1`) for `{L^{n+1}}`:

1. **Full Laplace principle** (`tendsto_laplace_principle_ereal`, `tendsto_laplace_principle`,
   `liminf_laplace_principle_eq`): for every bounded continuous
   `F : ProbabilityMeasure (Fin d) →ᵇ ℝ`,
   `-n⁻¹ log E[exp(-n F(L^{n+1}))] → inf_{m} (F(m) + I(m))` as `n → ∞`.
2. **Bryc variational duality** (`laplaceDual`, `brycRate_laplaceDual_eq`): identification of
   `TauCeti.Probability.brycRate (laplaceDual A hA)` with `rateFunENNReal A hA`.
3. **Large Deviation Principle (`thm:ldp1`)** (`reinforcedChain_hasLDP`,
   `reinforcedChain_ldp_upper_closed`, `reinforcedChain_ldp_lower_open`): `rateFunENNReal A hA` is
   a good rate function and `n ↦ P.map (empiricalSeq X n)` satisfies `TauCeti.Probability.HasLDP`
   at speed `n ↦ (n : ℝ≥0)⁻¹`, together with explicit closed-set upper and open-set lower bounds.
4. **Source statement discrepancy witness and non-i.i.d. reinforced benchmark**
   (`not_unlogged_closed_upper_bound`, `posLowerBound_le_of_rateFun_eq_zero`,
   `nonIidTwoMatrix`, `exists_nonIid_reinforcedChain_hasLDP`):
   a genuine-carrier counterexample showing that the literal unlogged closed-set display in
    (`ldppath.tex:212`) fails on a nonempty closed singleton unless `\log` is
   restored, plus a state-dependent reinforced chain witness on `Fin 2`.

## Main declarations

- `Papers.arxiv_2205_09291.tendsto_laplace_principle_ereal`,
  `Papers.arxiv_2205_09291.tendsto_laplace_principle`,
  `Papers.arxiv_2205_09291.liminf_laplace_principle_eq`
- `Papers.arxiv_2205_09291.laplaceDual`,
  `Papers.arxiv_2205_09291.brycRate_laplaceDual_eq`
- `Papers.arxiv_2205_09291.reinforcedChain_hasLDP`,
  `Papers.arxiv_2205_09291.reinforcedChain_ldp_upper_closed`,
  `Papers.arxiv_2205_09291.reinforcedChain_ldp_lower_open`
- `Papers.arxiv_2205_09291.not_unlogged_closed_upper_bound`,
  `Papers.arxiv_2205_09291.posLowerBound_le_of_rateFun_eq_zero`,
  `Papers.arxiv_2205_09291.nonIidTwoMatrix`,
  `Papers.arxiv_2205_09291.exists_nonIid_reinforcedChain_hasLDP`

## Source correspondence

- Section 1.3 (Theorem 2, , lines 209–227): `tendsto_laplace_principle`,
  `liminf_laplace_principle_eq`, `brycRate_laplaceDual_eq`, `reinforcedChain_hasLDP`,
  `reinforcedChain_ldp_upper_closed`, `reinforcedChain_ldp_lower_open`.

## Formalization Notes

- In `arXiv:2205.09291v1`, Theorem 2 (, `ldppath.tex:212,216`), the prose states
  that `{L^{n+1}, n ∈ ℕ}` satisfies an LDP with rate function `I`, while the two displayed
  inequalities omit `\log` before `P(L^{n+1} ∈ F)` and `P(L^{n+1} ∈ G)`. Without `\log`, the
  closed-set display fails on the nonempty closed singleton `F = {δ_0}` on `Fin 2`
  (`not_unlogged_closed_upper_bound`); `reinforcedChain_hasLDP`,
  `reinforcedChain_ldp_upper_closed`, and `reinforcedChain_ldp_lower_open` establish the standard
  logarithmic LDP bounds matching the prose statement and proof via Laplace asymptotics.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2205_09291

local instance instBorelSpaceProbFinMain {d : ℕ} :
    BorelSpace (ProbabilityMeasure (Fin d)) :=
  TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace

/-! ### 1. Full Laplace Principle (`thm:laplaceupperbound1` + `thm:lowbd`) -/

section LaplacePrinciple

variable {d : ℕ}

/-- Full Laplace principle in `EReal`: for any reinforced chain `(P, X)` driven by a strictly
positive stochastic matrix `A` and any bounded continuous `F : ProbabilityMeasure (Fin d) →ᵇ ℝ`,
`-n⁻¹ log E[exp(-n F(L^{n+1}))]` converges in `EReal` to `inf_{m} (F(m) + I(m))`. -/
theorem tendsto_laplace_principle_ereal [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P X)
    (F : ProbabilityMeasure (Fin d) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦
        ((-(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (-(n : ℝ) * F (empiricalSeq X n ω)) ∂P) : ℝ) :
          EReal))
      atTop
      (𝓝 ((sInf (Set.range fun m : ProbabilityMeasure (Fin d) ↦ F m + rateFun A hA m) : ℝ) :
        EReal)) :=
  tendsto_of_le_liminf_of_limsup_le
    (laplace_upper_bound hA hX F) (laplace_lower_bound hA hX F)

/-- Full real-valued Laplace principle: for every `F : ProbabilityMeasure (Fin d) →ᵇ ℝ`,
`-n⁻¹ log E[exp(-n F(L^{n+1}))] → inf_{m} (F(m) + I(m))` in `ℝ` as `n → ∞`. -/
theorem tendsto_laplace_principle [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P X)
    (F : ProbabilityMeasure (Fin d) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦
        -(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (-(n : ℝ) * F (empiricalSeq X n ω)) ∂P))
      atTop
      (𝓝 (sInf (Set.range fun m : ProbabilityMeasure (Fin d) ↦ F m + rateFun A hA m))) :=
  EReal.tendsto_coe.mp (tendsto_laplace_principle_ereal hA hX F)

/-- Exact `liminf` identity for the scaled log-moment generating functional of the empirical
measure sequence `L^{n+1}`. -/
theorem liminf_laplace_principle_eq [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P X)
    (F : ProbabilityMeasure (Fin d) →ᵇ ℝ) :
    liminf (fun n : ℕ ↦
        ((-(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (-(n : ℝ) * F (empiricalSeq X n ω)) ∂P) : ℝ) :
          EReal))
      atTop =
      ((sInf (Set.range fun m : ProbabilityMeasure (Fin d) ↦ F m + rateFun A hA m) : ℝ) :
        EReal) :=
  (tendsto_laplace_principle_ereal hA hX F).liminf_eq

end LaplacePrinciple

/-! ### 2. Bryc Variational Duality and Identification with `rateFunENNReal` -/

section BrycIdentification

variable {d : ℕ}

/-- Log-moment generating dual functional `Λ(f) = -inf_{m} (-f(m) + I(m))` associated with the
rate function `rateFun A hA` on `ProbabilityMeasure (Fin d) →ᵇ ℝ`. -/
noncomputable def laplaceDual (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (f : ProbabilityMeasure (Fin d) →ᵇ ℝ) : ℝ :=
  -sInf (Set.range fun m : ProbabilityMeasure (Fin d) ↦ -f m + rateFun A hA m)

/-- Unfolding formula for `laplaceDual`. -/
lemma laplaceDual_def (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (f : ProbabilityMeasure (Fin d) →ᵇ ℝ) :
    laplaceDual A hA f =
      -sInf (Set.range fun m : ProbabilityMeasure (Fin d) ↦ -f m + rateFun A hA m) := by rfl

private lemma bddBelow_neg_add_rateFun (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (f : ProbabilityMeasure (Fin d) →ᵇ ℝ) :
    BddBelow (Set.range fun m : ProbabilityMeasure (Fin d) ↦ -f m + rateFun A hA m) := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hf : |f m| ≤ ‖f‖ := by
    rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm m
  have h1 := (abs_le.mp hf).2
  have h2 := rateFun_nonneg A hA m
  linarith

private lemma sub_laplaceDual_le_rateFun (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (f : ProbabilityMeasure (Fin d) →ᵇ ℝ)
    (m : ProbabilityMeasure (Fin d)) :
    f m - laplaceDual A hA f ≤ rateFun A hA m := by
  rw [laplaceDual_def]
  have hle : sInf (Set.range fun y : ProbabilityMeasure (Fin d) ↦ -f y + rateFun A hA y) ≤
      -f m + rateFun A hA m :=
    csInf_le (bddBelow_neg_add_rateFun A hA f) ⟨m, rfl⟩
  linarith

/-- **Identification of Bryc's variational rate with `rateFunENNReal`**: on the compact metric
space `ProbabilityMeasure (Fin d)`, `brycRate (laplaceDual A hA) = rateFunENNReal A hA`. -/
theorem brycRate_laplaceDual_eq (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) :
    TauCeti.Probability.brycRate (laplaceDual A hA) = rateFunENNReal A hA := by
  ext m
  refine le_antisymm ?_ ?_
  · rw [TauCeti.Probability.brycRate_apply, sSup_le_iff]
    rintro _ ⟨f, -, rfl⟩
    rw [rateFunENNReal_def]
    exact ENNReal.ofReal_le_ofReal (sub_laplaceDual_le_rateFun A hA f m)
  · rw [rateFunENNReal_def]
    rcases (rateFun_nonneg A hA m).eq_or_lt with hm0 | hm_pos
    · rw [← hm0, ENNReal.ofReal_zero]; exact bot_le
    · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      by_cases hδ_ge : rateFun A hA m ≤ (δ : ℝ)
      · exact (ENNReal.ofReal_le_ofReal hδ_ge).trans
          (by rw [ENNReal.ofReal_coe_nnreal]; exact le_add_self)
      · push Not at hδ_ge
        set r : ℝ := rateFun A hA m - (δ : ℝ)
        have hr_pos : 0 < r := by dsimp only [r]; linarith
        have hr_lt : r < rateFun A hA m := by
          dsimp only [r]; linarith [show (0 : ℝ) < (δ : ℝ) by exact_mod_cast hδ]
        let U : Set (ProbabilityMeasure (Fin d)) := {y | r < rateFun A hA y}
        have hU_open : IsOpen U := lowerSemicontinuous_rateFun A hA |>.isOpen_preimage r
        have hmU : m ∈ U := hr_lt
        obtain ⟨ψ, hψ_cont, hψ_m, hψ_Uc⟩ :=
          CompletelyRegularSpace.completely_regular_isOpen m U hU_open hmU
        let f : ProbabilityMeasure (Fin d) →ᵇ ℝ :=
          BoundedContinuousFunction.mkOfBound
            ⟨fun y ↦ r * (1 - (ψ y : ℝ)),
              continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp hψ_cont))⟩
            r fun x y ↦ by
              change |r * (1 - (ψ x : ℝ)) - r * (1 - (ψ y : ℝ))| ≤ r
              rw [abs_le]
              exact ⟨by nlinarith [(ψ x).2.1, (ψ x).2.2, (ψ y).2.1, (ψ y).2.2, hr_pos],
                by nlinarith [(ψ x).2.1, (ψ x).2.2, (ψ y).2.1, (ψ y).2.2, hr_pos]⟩
        have hfm : f m = r := by
          change r * (1 - (ψ m : ℝ)) = r
          rw [hψ_m]; simp
        have hnonneg : ∀ y : ProbabilityMeasure (Fin d), 0 ≤ -f y + rateFun A hA y := by
          intro y
          by_cases hyU : y ∈ U
          · have hfy_le : f y ≤ r := by
              change r * (1 - (ψ y : ℝ)) ≤ r
              nlinarith [(ψ y).2.1, hr_pos]
            have hy_gt : r < rateFun A hA y := hyU
            linarith
          · have hfy_zero : f y = 0 := by
              change r * (1 - (ψ y : ℝ)) = 0
              rw [show ψ y = 1 from hψ_Uc hyU]; simp
            rw [hfy_zero, neg_zero, zero_add]
            exact rateFun_nonneg A hA y
        have hdual_nonpos : laplaceDual A hA f ≤ 0 := by
          rw [laplaceDual_def, neg_nonpos]
          refine Real.sInf_nonneg ?_
          rintro _ ⟨y, rfl⟩
          exact hnonneg y
        have hr_le : ENNReal.ofReal r ≤ TauCeti.Probability.brycRate (laplaceDual A hA) m := by
          rw [TauCeti.Probability.brycRate_apply]
          refine (ENNReal.ofReal_le_ofReal (show r ≤ f m - laplaceDual A hA f by
            linarith [hfm, hdual_nonpos])).trans ?_
          exact le_sSup ⟨f, Set.mem_univ f, rfl⟩
        have hdecomp : rateFun A hA m = r + (δ : ℝ) := by dsimp only [r]; ring
        rw [hdecomp, ENNReal.ofReal_add hr_pos.le (NNReal.coe_nonneg δ), ENNReal.ofReal_coe_nnreal]
        exact add_le_add_left hr_le (δ : ℝ≥0∞)

end BrycIdentification

/-! ### 3. Theorem 2 (`thm:ldp1`): Empirical Measure Large Deviation Principle -/

section MainLDP

variable {d : ℕ}

private lemma tendsto_scaled_log_mgf [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P X)
    (f : ProbabilityMeasure (Fin d) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (∫⁻ m, ENNReal.ofReal (Real.exp (f m / (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)))
          ∂(P.map (empiricalSeq X n))))
      atTop (𝓝 (laplaceDual A hA f : EReal)) := by
  have hProb : IsProbabilityMeasure P := hX.1
  have hlap := tendsto_laplace_principle hA hX (-f)
  have hneg_lap : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (-(n : ℝ) * (-f) (empiricalSeq X n ω)) ∂P))
      atTop (𝓝 (laplaceDual A hA f)) := by
    rw [laplaceDual_def]
    simpa only [FunLike.coe_neg, Pi.neg_apply, neg_mul, neg_neg] using hlap.neg
  have htarget : Tendsto (fun n : ℕ ↦
      (((n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (-(n : ℝ) * (-f) (empiricalSeq X n ω)) ∂P) : ℝ) :
        EReal))
      atTop (𝓝 (laplaceDual A hA f : EReal)) :=
    EReal.tendsto_coe.mpr hneg_lap
  refine htarget.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hcoe_inv : (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (n : ℝ)⁻¹ := by simp
  have hmeas_emp : Measurable (empiricalSeq X n) := measurable_empiricalSeq hX.2.1 n
  have hmeas_int : Measurable (fun m : ProbabilityMeasure (Fin d) ↦
      ENNReal.ofReal (Real.exp (f m / (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)))) :=
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (f.continuous.div_const _))).measurable
  rw [lintegral_map hmeas_int hmeas_emp, hcoe_inv]
  have hdiv_eq (ω : Ω) :
      f (empiricalSeq X n ω) / (n : ℝ)⁻¹ = -(n : ℝ) * (-f) (empiricalSeq X n ω) := by
    simp [div_inv_eq_mul, mul_comm]
  simp_rw [hdiv_eq]
  have hint : Integrable (fun ω ↦ Real.exp (-(n : ℝ) * (-f) (empiricalSeq X n ω))) P := by
    refine Integrable.of_bound
      ((Real.continuous_exp.comp (continuous_const.mul (-f).continuous)).measurable.comp
        hmeas_emp).aestronglyMeasurable
      (Real.exp ((n : ℝ) * ‖f‖)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hf_le : |f (empiricalSeq X n ω)| ≤ ‖f‖ := by
      rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
    simp only [FunLike.coe_neg, Pi.neg_apply, neg_mul, mul_neg, neg_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mp hf_le).2 hn_pos.le
  have hnn : 0 ≤ᵐ[P] fun ω ↦ Real.exp (-(n : ℝ) * (-f) (empiricalSeq X n ω)) :=
    Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hint_pos : 0 < ∫ ω, Real.exp (-(n : ℝ) * (-f) (empiricalSeq X n ω)) ∂P := by
    have hlow : ∀ ω, Real.exp (-(n : ℝ) * ‖f‖) ≤
        Real.exp (-(n : ℝ) * (-f) (empiricalSeq X n ω)) := by
      intro ω
      refine Real.exp_le_exp.mpr ?_
      have hf_le : |f (empiricalSeq X n ω)| ≤ ‖f‖ := by
        rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
      simp only [FunLike.coe_neg, Pi.neg_apply, neg_mul, mul_neg, neg_neg]
      have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hf_le).1 hn_pos.le
      linarith
    have hconst_le : Real.exp (-(n : ℝ) * ‖f‖) ≤
        ∫ ω, Real.exp (-(n : ℝ) * (-f) (empiricalSeq X n ω)) ∂P := by
      calc
        Real.exp (-(n : ℝ) * ‖f‖)
            = ∫ _ : Ω, Real.exp (-(n : ℝ) * ‖f‖) ∂P := by simp
        _ ≤ ∫ ω, Real.exp (-(n : ℝ) * (-f) (empiricalSeq X n ω)) ∂P :=
            integral_mono (integrable_const _) hint hlow
    exact (Real.exp_pos _).trans_le hconst_le
  rw [ENNReal.log_ofReal_of_pos hint_pos, ← EReal.coe_mul]

/-- For any reinforced chain `(P, X)` on `Fin d` driven by a strictly positive stochastic matrix
`A`, `rateFunENNReal A hA` is a good rate function and the empirical-measure laws
`n ↦ P.map (empiricalSeq X n)` (`L^{n+1}`) satisfy the Large Deviation Principle at speed
`n ↦ (n : ℝ≥0)⁻¹` with rate function `rateFunENNReal A hA`. -/
theorem reinforcedChain_hasLDP [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P X) :
    TauCeti.Probability.IsGoodRateFunction (rateFunENNReal A hA) ∧
      TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
        (fun n ↦ P.map (empiricalSeq X n)) (rateFunENNReal A hA) := by
  have : CompactSpace (ProbabilityMeasure (Fin d)) := compactSpace_probabilityMeasure_fin
  have hProbP : IsProbabilityMeasure P := hX.1
  have hProbMap : ∀ n : ℕ, IsProbabilityMeasure (P.map (empiricalSeq X n)) := fun n ↦
    ⟨by rw [Measure.map_apply (measurable_empiricalSeq hX.2.1 n) MeasurableSet.univ]; simp⟩
  have hε_tend : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)⁻¹) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simpa only [Function.comp_def, NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_zero] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ≥0)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact inv_pos.mpr (by exact_mod_cast Nat.succ_le_iff.mp hn)
  have hbryc := TauCeti.Probability.hasLDP_brycRate_of_compactSpace hε_tend hε_pos
    (μ := fun n ↦ P.map (empiricalSeq X n))
    (tendsto_scaled_log_mgf hA hX)
  rw [brycRate_laplaceDual_eq A hA] at hbryc
  exact ⟨isGoodRateFunction_rateFunENNReal A hA, hbryc.1⟩

/-- Explicit closed-set LDP upper bound: for every closed set `F ⊆ ProbabilityMeasure (Fin d)`,
`limsup_{n → ∞} n⁻¹ log P(L^{n+1} ∈ F) ≤ -inf_{m ∈ F} I(m)`. -/
theorem reinforcedChain_ldp_upper_closed [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P X)
    {F : Set (ProbabilityMeasure (Fin d))} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P {ω | empiricalSeq X n ω ∈ F})) atTop ≤
      -((⨅ m ∈ F, rateFunENNReal A hA m : ℝ≥0∞) : EReal) := by
  have hub := (reinforcedChain_hasLDP hA hX).2.upper_bound F hF
  refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)).trans hub
  rw [Measure.map_apply (measurable_empiricalSeq hX.2.1 n) hF.measurableSet]
  simp only [NNReal.coe_inv, NNReal.coe_natCast]
  exact le_rfl

/-- Explicit open-set LDP lower bound: for every open set `G ⊆ ProbabilityMeasure (Fin d)`,
`-inf_{m ∈ G} I(m) ≤ liminf_{n → ∞} n⁻¹ log P(L^{n+1} ∈ G)`. -/
theorem reinforcedChain_ldp_lower_open [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P X)
    {G : Set (ProbabilityMeasure (Fin d))} (hG : IsOpen G) :
    -((⨅ m ∈ G, rateFunENNReal A hA m : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P {ω | empiricalSeq X n ω ∈ G})) atTop := by
  refine ((reinforcedChain_hasLDP hA hX).2.lower_bound G hG).trans
    (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
  rw [Measure.map_apply (measurable_empiricalSeq hX.2.1 n) hG.measurableSet]
  simp only [NNReal.coe_inv, NNReal.coe_natCast]
  exact le_rfl

end MainLDP

/-! ### 4. Source Discrepancy Counterexample and Non-i.i.d. Reinforced Witness -/

section ErrataAndWitnesses

/-- Uniform `2 × 2` strictly positive stochastic matrix `A_{x,y} = 1/2`. -/
noncomputable def unifTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ) / 2

/-- `unifTwoMatrix` is a strictly positive stochastic matrix (`IsPosStochasticMatrix`). -/
theorem isPosStochasticMatrix_unifTwoMatrix : IsPosStochasticMatrix unifTwoMatrix := by
  refine ⟨fun _ _ ↦ by simp [unifTwoMatrix], fun x ↦ ?_⟩
  simp [unifTwoMatrix]

/-- Dirac probability measure `δ_0` on `Fin 2`. -/
noncomputable def diracZeroTwo : ProbabilityMeasure (Fin 2) :=
  ⟨Measure.dirac 0, inferInstance⟩

private lemma rateFun_unifTwoMatrix_diracZeroTwo :
    rateFun unifTwoMatrix isPosStochasticMatrix_unifTwoMatrix diracZeroTwo = Real.log 2 := by
  have hp : IsProbDist (fun _ : Fin 2 ↦ (1 : ℝ) / 2) :=
    ⟨fun _ ↦ by norm_num, by simp⟩
  let p : ProbabilityMeasure (Fin 2) := ofProbDist hp
  have hrows : ∀ x y : Fin 2, unifTwoMatrix x y = probVec p y := by
    intro x y; simp [unifTwoMatrix, p, probVec_ofProbDist]
  rw [rateFun_eq_relEnt_of_const_rows isPosStochasticMatrix_unifTwoMatrix hrows diracZeroTwo]
  have hp_pos : ∀ y : Fin 2, 0 < probVec p y := fun y ↦ by simp [p, probVec_ofProbDist]
  rw [relEnt_eq_sum hp_pos, Fin.sum_univ_two]
  have hd0 : probVec diracZeroTwo 0 = 1 := by simp [diracZeroTwo, probVec_dirac]
  have hd1 : probVec diracZeroTwo 1 = 0 := by simp [diracZeroTwo, probVec_dirac]
  have hp0 : probVec p 0 = (1 : ℝ) / 2 := by simp [p, probVec_ofProbDist]
  rw [hd0, hd1, hp0]
  norm_num

/-- Counterexample to the unlogged closed-set upper-bound inequality: for the canonical reinforced
chain driven by `unifTwoMatrix` on `Fin 2` and the nonempty closed singleton `F = {diracZeroTwo}`,
the inequality `limsup_{n → ∞} n⁻¹ P(L^{n+1} ∈ F) ≤ -inf_{m ∈ F} I(m)` without `log` is false
(`0 ≤ -log 2`). -/
theorem not_unlogged_closed_upper_bound :
    IsClosed ({diracZeroTwo} : Set (ProbabilityMeasure (Fin 2))) ∧
    ({diracZeroTwo} : Set (ProbabilityMeasure (Fin 2))).Nonempty ∧
    IsReinforcedChain unifTwoMatrix isPosStochasticMatrix_unifTwoMatrix 0
      (canonicalReinforcedLaw unifTwoMatrix isPosStochasticMatrix_unifTwoMatrix 0)
      (fun n ω ↦ ω n) ∧
    ¬ (limsup (fun n : ℕ ↦
          (((n : ℝ)⁻¹ *
              (canonicalReinforcedLaw unifTwoMatrix isPosStochasticMatrix_unifTwoMatrix 0).real
                {ω | empiricalSeq (fun k v ↦ v k) n ω ∈
                  ({diracZeroTwo} : Set (ProbabilityMeasure (Fin 2)))} : ℝ) : EReal))
          atTop ≤
        -((sInf (rateFun unifTwoMatrix isPosStochasticMatrix_unifTwoMatrix ''
            ({diracZeroTwo} : Set (ProbabilityMeasure (Fin 2)))) : ℝ) : EReal)) := by
  refine ⟨isClosed_singleton, Set.singleton_nonempty _,
    isReinforcedChain_canonical unifTwoMatrix isPosStochasticMatrix_unifTwoMatrix 0, ?_⟩
  intro hle
  let P := canonicalReinforcedLaw unifTwoMatrix isPosStochasticMatrix_unifTwoMatrix 0
  have hProb : IsProbabilityMeasure P := inferInstance
  have htend0 : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * P.real {ω | empiricalSeq (fun k v ↦ v k) n ω ∈
        ({diracZeroTwo} : Set (ProbabilityMeasure (Fin 2)))}) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ mul_nonneg (by positivity) measureReal_nonneg)
      (fun n ↦ ?_) (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hle1 : P.real {ω | empiricalSeq (fun k v ↦ v k) n ω ∈
        ({diracZeroTwo} : Set (ProbabilityMeasure (Fin 2)))} ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    exact mul_le_of_le_one_right (by positivity) hle1
  have hlimsup0 :
      limsup (fun n : ℕ ↦
        (((n : ℝ)⁻¹ * P.real {ω | empiricalSeq (fun k v ↦ v k) n ω ∈
          ({diracZeroTwo} : Set (ProbabilityMeasure (Fin 2)))} : ℝ) : EReal)) atTop =
        (0 : EReal) :=
    (EReal.tendsto_coe.mpr htend0).limsup_eq
  rw [hlimsup0, Set.image_singleton, csInf_singleton,
    rateFun_unifTwoMatrix_diracZeroTwo, ← EReal.coe_neg] at hle
  have hreal : (0 : ℝ) ≤ -Real.log 2 := EReal.coe_le_coe_iff.mp hle
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Any zero of `rateFun A hA` places mass at least `posLowerBound A` on every state `x : Fin d`. -/
theorem posLowerBound_le_of_rateFun_eq_zero {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {m : ProbabilityMeasure (Fin d)}
    (hm : rateFun A hA m = 0) (x : Fin d) :
    posLowerBound A ≤ probVec m x := by
  obtain ⟨η, M, hsol, hcost⟩ := exists_optimal_control_rateFun A hA m
  rw [hm] at hcost
  have hint := integrableOn_controlCost_integrand A hA hsol.1 M
  have hae0 : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Real.exp (-s) * relEnt (η s) (kernelMap A hA (M s.toNNReal)) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (relEnt_nonneg _ _))
      hint).mp hcost
  have hae_ge : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Real.exp (-s) * posLowerBound A ≤ Real.exp (-s) * probVec (η s) x := by
    filter_upwards [hae0] with s hs
    have hrel0 : relEnt (η s) (kernelMap A hA (M s.toNNReal)) = 0 :=
      (mul_eq_zero.mp hs).resolve_left (Real.exp_pos _).ne'
    have hη_eq : η s = kernelMap A hA (M s.toNNReal) :=
      (relEnt_eq_zero_iff (probVec_kernelMap_pos A hA (M s.toNNReal))).mp hrel0
    rw [hη_eq]
    exact mul_le_mul_of_nonneg_left
      (posLowerBound_le_probVec_kernelMap A hA _ x) (Real.exp_pos _).le
  have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi (0 : ℝ)) volume := by
    simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hint_u : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * probVec (η s) x)
      (Set.Ioi (0 : ℝ)) volume :=
    hexp.mono'
      (((Real.continuous_exp.comp continuous_neg).measurable.mul
        ((measurable_probVec x).comp hsol.1)).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
          abs_of_nonneg (probVec_nonneg _ _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (probVec_le_one _ _))
  calc
    posLowerBound A
        = (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s)) * posLowerBound A := by
          rw [integral_exp_neg_Ioi_zero, one_mul]
    _ = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * posLowerBound A := (integral_mul_const _ _).symm
    _ ≤ ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * probVec (η s) x :=
        integral_mono_ae (hexp.mul_const _) hint_u hae_ge
    _ = probVec m x := hsol.integral_exp_neg_probVec x

/-- Concrete state-dependent (non-i.i.d.) `2 × 2` reinforcement matrix `A_{x,y} = 3/4` if `x = y`
and `1/4` if `x ≠ y`. -/
noncomputable def nonIidTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun x y ↦ if x = y then (3 : ℝ) / 4 else 1 / 4

/-- `nonIidTwoMatrix` is a strictly positive stochastic matrix (`IsPosStochasticMatrix`). -/
theorem isPosStochasticMatrix_nonIidTwoMatrix : IsPosStochasticMatrix nonIidTwoMatrix := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · dsimp [nonIidTwoMatrix]; split_ifs <;> norm_num
  · fin_cases x <;> simp [nonIidTwoMatrix] <;> norm_num

/-- `nonIidTwoMatrix` has distinct rows, so the reinforced chain is genuinely history-dependent
(non-i.i.d.). -/
theorem nonIidTwoMatrix_rows_ne : nonIidTwoMatrix 0 ≠ nonIidTwoMatrix 1 := by
  intro h
  have h00 := congrFun h 0
  simp [nonIidTwoMatrix] at h00
  norm_num at h00

/-- Non-vacuity and intended-domain witness: on `Fin 2`, `nonIidTwoMatrix` has distinct rows,
is a strictly positive stochastic matrix, admits a canonical reinforced chain satisfying the full
LDP with good rate function `rateFunENNReal`, vanishes at `stationaryDist`, and takes strictly
positive value at `diracZeroTwo`. -/
theorem exists_nonIid_reinforcedChain_hasLDP :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsPosStochasticMatrix A),
      A 0 ≠ A 1 ∧
      rateFun A hA (stationaryDist A hA) = 0 ∧
      0 < rateFun A hA diracZeroTwo ∧
      TauCeti.Probability.IsGoodRateFunction (rateFunENNReal A hA) ∧
      TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
        (fun n ↦ (canonicalReinforcedLaw A hA 0).map (empiricalSeq (fun k ω ↦ ω k) n))
        (rateFunENNReal A hA) := by
  refine ⟨nonIidTwoMatrix, isPosStochasticMatrix_nonIidTwoMatrix, nonIidTwoMatrix_rows_ne,
    rateFun_stationaryDist_eq_zero _ _, ?_, ?_⟩
  · refine lt_of_le_of_ne (rateFun_nonneg _ _ _) fun h0 ↦ ?_
    have hle := posLowerBound_le_of_rateFun_eq_zero isPosStochasticMatrix_nonIidTwoMatrix h0.symm 1
    have hd1 : probVec diracZeroTwo 1 = 0 := by simp [diracZeroTwo, probVec_dirac]
    have hpos := isPosStochasticMatrix_nonIidTwoMatrix.posLowerBound_pos
    linarith
  · exact reinforcedChain_hasLDP isPosStochasticMatrix_nonIidTwoMatrix
      (isReinforcedChain_canonical nonIidTwoMatrix isPosStochasticMatrix_nonIidTwoMatrix 0)

end ErrataAndWitnesses

end Papers.arxiv_2205_09291
