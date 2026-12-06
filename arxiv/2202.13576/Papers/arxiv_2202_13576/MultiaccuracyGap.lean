module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
   formalization) from: Parikshit Gopalan, Nina Narodytska, Omer Reingold,
   Vatsal Sharan, and Udi Wieder, "KL Divergence Estimation with Multi-group
   Attribution", arXiv:2202.13576 (v1), https://arxiv.org/abs/2202.13576.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2202_13576.Defs
public import Papers.arxiv_2202_13576.GibbsDualityBase

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Gibbs Distributions (`a = 0` Closure & Support Cases) and the Multiaccuracy Attribution Gap

This module complements `Papers.arxiv_2202_13576.GibbsDualityBase` for Section 5 of Parikshit
Gopalan, Nina Narodytska, Omer Reingold, Vatsal Sharan, and Udi Wieder, *"KL Divergence
Estimation with Multi-group Attribution"* (`arXiv:2202.13576v1`):

1. **Zero-regularization (`a = 0`) primal–dual equivalence and boundary behavior**
   (Lemma 5.2, `multiacc.tex`, lines 29–38):
   `Papers.arxiv_2202_13576.exists_gibbs_closure_primal_dual_minimizer_zero` (`a = 0`, closure of
   `gibbsFamily`), `Papers.arxiv_2202_13576.exists_gibbs_primal_dual_minimizer_of_pos_target`
   (`a ≥ 0` under full-support `R`), and
   `Papers.arxiv_2202_13576.gibbs_zero_not_attained_counterexample`.
2. **Failure of multi-group attribution under `0`-multiaccuracy** (Theorem 5.3,
   `multiacc.tex`, lines 49–76): explicit product-Bernoulli counterexample on `{0, 1}^2`
   (`Papers.arxiv_2202_13576.twoBitUniform`, `Papers.arxiv_2202_13576.twoBitTarget`,
   `twoBitMaxEnt`), proved to be the unique `0`-multiaccurate MaxEnt/LL-KLIEP
   solution while violating `(\alpha, \beta)`-attribution for all `\beta < d(3/4, 1/2)`.

(The shared `gibbsLogPotential`, `gibbsTilt`, `gibbsFamily`, `gibbsL1Norm`,
`gibbs_primal_dual_identity`, `gibbs_weak_duality`,
`gibbs_optimality_of_complementary_slackness`, and `exists_gibbs_primal_dual_minimizer` for
`a > 0` are re-exported via `public import Papers.arxiv_2202_13576.GibbsDualityBase`.)

## Source correspondence

* `multiacc.tex`: Eq. `(26)` (lines 7–15),
  Lemma 5.2 (lines 29–38), Theorem 5.3 (lines 49–76).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Function Filter Topology InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2202_13576

/-! ### Zero-regularization (`a = 0`) Gibbs closure & full-support duality (Lemma 5.2) -/

section GibbsZeroAndClosure

variable {α : Type*} [MeasurableSpace α]

private noncomputable def gibbsPartitionFn [Fintype α]
    (P : Measure α) (Cfin : Finset (Set α)) (lam : Cfin → ℝ) : ℝ :=
  ∑ x : α, P.real {x} * Real.exp (gibbsLogPotential Cfin lam x)

private lemma gibbsPartitionFn_pos [Fintype α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] (Cfin : Finset (Set α)) (lam : Cfin → ℝ) :
    0 < gibbsPartitionFn P Cfin lam := by
  have hex : ∃ x : α, 0 < P.real {x} := by
    by_contra! hle
    have hsum : ∑ x : α, P.real {x} = 0 :=
      Finset.sum_eq_zero fun x _ ↦ le_antisymm (hle x) measureReal_nonneg
    have huniv : ∑ x : α, P.real {x} = 1 := by
      rw [← measureReal_biUnion_finset (μ := P) (s := (Finset.univ : Finset α))
        (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun x _ ↦ measurableSet_singleton x)]
      simp [Set.iUnion_of_singleton, probReal_univ]
    linarith
  obtain ⟨x₀, hx₀⟩ := hex
  refine lt_of_lt_of_le (mul_pos hx₀ (Real.exp_pos (gibbsLogPotential Cfin lam x₀))) ?_
  exact Finset.single_le_sum (f := fun x : α ↦ P.real {x} * Real.exp (gibbsLogPotential Cfin lam x))
    (fun x _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le) (Finset.mem_univ x₀)

private lemma measure_eq_of_real_singleton_eq {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : β, μ.real {x} = ν.real {x}) : μ = ν := by
  ext s _
  have hunion : (⋃ x ∈ s.toFinite.toFinset, ({x} : Set β)) = s := by ext x; simp
  rw [← hunion, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x),
    measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := congrArg ENNReal.ofReal (h x)
  rwa [Measure.real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ {x}),
    ENNReal.ofReal_toReal (measure_ne_top ν {x})] at hx

private lemma measure_real_eq_sum_singleton {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure β) [IsFiniteMeasure μ] (C : Set β) :
    μ.real C = ∑ x ∈ C.toFinite.toFinset, μ.real {x} := by
  have hunion : (⋃ x ∈ C.toFinite.toFinset, ({x} : Set β)) = C := by ext x; simp
  conv_lhs => rw [← hunion]
  exact measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x)

private lemma klDivReal_eq_sum_of_forall_pos_imp {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (R Q : Measure β) [IsProbabilityMeasure R]
    [IsProbabilityMeasure Q] (hRQ : ∀ x : β, 0 < R.real {x} → 0 < Q.real {x}) :
    klDiv R Q ≠ ∞ ∧
      klDivReal R Q = ∑ x : β, R.real {x} * Real.log (R.real {x} / Q.real {x}) := by
  have hac : R ≪ Q := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have hs0 : ∀ x ∈ s, R {x} = 0 := fun x hx ↦ by
      have hQx : Q {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) hs
      by_contra hRx
      have hRpos : 0 < R.real {x} := by
        rw [Measure.real, ENNReal.toReal_pos_iff]
        exact ⟨pos_iff_ne_zero.mpr hRx, lt_top_iff_ne_top.mpr (measure_ne_top R {x})⟩
      have hQpos := hRQ x hRpos
      simp [Measure.real, hQx] at hQpos
    have hunion : (⋃ x ∈ s.toFinite.toFinset, ({x} : Set β)) = s := by ext x; simp
    rw [← hunion, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
    exact Finset.sum_eq_zero fun x hx ↦ hs0 x (s.toFinite.mem_toFinset.mp hx)
  refine ⟨klDiv_ne_top hac Integrable.of_finite, ?_⟩
  rw [klDivReal_def, toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (μ := R) Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hRx : R.real {x} = 0
  · simp [hRx]
  · have hRpos : 0 < R.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hRx)
    have hQpos : 0 < Q.real {x} := hRQ x hRpos
    have hQne : Q {x} ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hQpos
    rw [smul_eq_mul, Measure.llr_eq_log_real_div_real_singleton R Q x hQne (measure_ne_top Q {x})]

private lemma tendsto_finset_sum' {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {f : ι → ℕ → β} {g : ι → β} (s : Finset ι)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma exists_gibbs_closure_seq [Finite α] [MeasurableSingletonClass α]
    (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hP : ∀ x : α, 0 < P.real {x}) (Cfin : Finset (Set α)) :
    ∃ (lam : ℕ → Cfin → ℝ) (φ : ℕ → ℕ) (wstar : α → ℝ) (Qstar : ProbabilityMeasure α),
      StrictMono φ ∧
      (∀ x : α, 0 ≤ wstar x) ∧
      (∀ x : α, (Qstar : Measure α).real {x} = wstar x) ∧
      (∀ x : α, Tendsto (fun k ↦ (gibbsTilt P Cfin (lam (φ k))).real {x})
        atTop (𝓝 (wstar x))) ∧
      (∀ x : α, 0 < R.real {x} → 0 < wstar x) ∧
      (∀ k : ℕ,
        (⟨gibbsTilt P Cfin (lam k), isProbabilityMeasure_gibbsTilt P Cfin (lam k)⟩ :
          ProbabilityMeasure α) ∈
          multiaccuracyPolytope (1 / ((k : ℝ) + 1)) R (Cfin : Set (Set α)) ∧
        (∀ Q ∈ multiaccuracyPolytope (1 / ((k : ℝ) + 1)) R (Cfin : Set (Set α)),
          klDivReal (gibbsTilt P Cfin (lam k)) P ≤ klDivReal (Q : Measure α) P) ∧
        (∀ lam' : Cfin → ℝ,
          klDivReal R (gibbsTilt P Cfin (lam k)) +
            (1 / ((k : ℝ) + 1)) * gibbsL1Norm (lam k) ≤
            klDivReal R (gibbsTilt P Cfin lam') + (1 / ((k : ℝ) + 1)) * gibbsL1Norm lam') ∧
        (klDivReal R P =
          klDivReal R (gibbsTilt P Cfin (lam k)) + klDivReal (gibbsTilt P Cfin (lam k)) P +
            (1 / ((k : ℝ) + 1)) * gibbsL1Norm (lam k))) := by
  classical
  cases nonempty_fintype α
  let aSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have haSeq : ∀ k : ℕ, 0 < aSeq k := fun k ↦ by dsimp [aSeq]; positivity
  have hex : ∀ k : ℕ, ∃ lam : Cfin → ℝ,
      (⟨gibbsTilt P Cfin lam, isProbabilityMeasure_gibbsTilt P Cfin lam⟩ :
        ProbabilityMeasure α) ∈ multiaccuracyPolytope (aSeq k) R (Cfin : Set (Set α)) ∧
      (∀ Q ∈ multiaccuracyPolytope (aSeq k) R (Cfin : Set (Set α)),
        klDivReal (gibbsTilt P Cfin lam) P ≤ klDivReal (Q : Measure α) P) ∧
      (∀ lam' : Cfin → ℝ,
        klDivReal R (gibbsTilt P Cfin lam) + aSeq k * gibbsL1Norm lam ≤
          klDivReal R (gibbsTilt P Cfin lam') + aSeq k * gibbsL1Norm lam') ∧
      (klDivReal R P =
        klDivReal R (gibbsTilt P Cfin lam) + klDivReal (gibbsTilt P Cfin lam) P +
          aSeq k * gibbsL1Norm lam) :=
    fun k ↦ exists_gibbs_primal_dual_minimizer P R hP Cfin (haSeq k)
  choose lam hspec using hex
  let w : ℕ → α → ℝ := fun k x ↦ (gibbsTilt P Cfin (lam k)).real {x}
  let K : Set (α → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hw_mem : ∀ k : ℕ, w k ∈ K := fun k x _ ↦ by
    have : IsProbabilityMeasure (gibbsTilt P Cfin (lam k)) :=
      isProbabilityMeasure_gibbsTilt P Cfin (lam k)
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨wstar, hwstar_mem, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hw_mem
  have hwstar_nn : ∀ x : α, 0 ≤ wstar x := fun x ↦ (hwstar_mem x (Set.mem_univ x)).1
  have hlim_pt : ∀ x : α, Tendsto (fun k ↦ w (φ k) x) atTop (𝓝 (wstar x)) :=
    fun x ↦ (tendsto_pi_nhds.mp hφ_lim) x
  have hwstar_sum : ∑ x : α, wstar x = 1 := by
    have hsum_k : ∀ k : ℕ, ∑ x : α, w (φ k) x = 1 := fun k ↦ by
      have : IsProbabilityMeasure (gibbsTilt P Cfin (lam (φ k))) :=
        isProbabilityMeasure_gibbsTilt P Cfin (lam (φ k))
      rw [← measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x)]
      simp [Set.iUnion_of_singleton, probReal_univ]
    have hsum_lim : Tendsto (fun k ↦ ∑ x : α, w (φ k) x) atTop (𝓝 (∑ x : α, wstar x)) :=
      tendsto_finset_sum' _ fun x _ ↦ hlim_pt x
    have hconst_lim : Tendsto (fun k ↦ ∑ x : α, w (φ k) x) atTop (𝓝 1) := by
      simp_rw [hsum_k]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hsum_lim hconst_lim
  let Qm : Measure α := Measure.count.withDensity fun x ↦ ENNReal.ofReal (wstar x)
  have hQm_sing : ∀ x : α, Qm {x} = ENNReal.ofReal (wstar x) := fun x ↦ by
    dsimp [Qm]
    rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
      Measure.count_singleton, mul_one]
  have hQm_real : ∀ x : α, Qm.real {x} = wstar x := fun x ↦ by
    simp [Measure.real, hQm_sing, ENNReal.toReal_ofReal (hwstar_nn x)]
  have hQm_prob : IsProbabilityMeasure Qm :=
    { measure_univ := by
        dsimp [Qm]
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_fintype]
        simp only [Measure.count_singleton, mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hwstar_nn x), hwstar_sum,
          ENNReal.ofReal_one] }
  have hwstar_pos : ∀ x : α, 0 < R.real {x} → 0 < wstar x := fun x hRx ↦ by
    let B : ℝ := klDivReal R P + (Fintype.card α : ℝ)
    let c : ℝ := R.real {x} * Real.exp (-(B / R.real {x}))
    have hc_pos : 0 < c := mul_pos hRx (Real.exp_pos _)
    have hlow : ∀ k : ℕ, c ≤ w (φ k) x := fun k ↦ by
      have hQprob : IsProbabilityMeasure (gibbsTilt P Cfin (lam (φ k))) :=
        isProbabilityMeasure_gibbsTilt P Cfin (lam (φ k))
      have hQ_pos : ∀ y : α, 0 < w (φ k) y :=
        fun y ↦ gibbsTilt_pos_of_pos P hP Cfin (lam (φ k)) y
      have hQ_ne : ∀ y : α, gibbsTilt P Cfin (lam (φ k)) {y} ≠ 0 := fun y h0 ↦ by
        have h := hQ_pos y; dsimp [w] at h; simp [Measure.real, h0] at h
      have hkl_sum := klDivReal_eq_sum_log_singleton R (gibbsTilt P Cfin (lam (φ k))) hQ_ne
      have hterm_ge : ∀ y : α, -1 ≤ R.real {y} * Real.log (R.real {y} / w (φ k) y) := fun y ↦ by
        by_cases hRy : R.real {y} = 0
        · simp [hRy]
        · have hRy_pos : 0 < R.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hRy)
          have hlog := Real.log_le_sub_one_of_pos (div_pos (hQ_pos y) hRy_pos)
          have hinv : Real.log (R.real {y} / w (φ k) y) = -Real.log (w (φ k) y / R.real {y}) := by
            rw [← Real.log_inv, inv_div]
          rw [hinv]
          have hmul : R.real {y} * (-Real.log (w (φ k) y / R.real {y})) ≥
              R.real {y} * (1 - w (φ k) y / R.real {y}) := by
            nlinarith
          have hsimp : R.real {y} * (1 - w (φ k) y / R.real {y}) = R.real {y} - w (φ k) y := by
            field_simp [hRy_pos.ne']
          have hwy_le : w (φ k) y ≤ 1 := (hw_mem (φ k) y (Set.mem_univ y)).2
          linarith [measureReal_nonneg (μ := R) (s := {y})]
      have hkl_le : klDivReal R (gibbsTilt P Cfin (lam (φ k))) ≤ klDivReal R P := by
        have hpy := (hspec (φ k)).2.2.2
        have h1 : 0 ≤ klDivReal (gibbsTilt P Cfin (lam (φ k))) P := klDivReal_nonneg _ _
        have h2 : 0 ≤ aSeq (φ k) * gibbsL1Norm (lam (φ k)) :=
          mul_nonneg (haSeq (φ k)).le (gibbsL1Norm_nonneg _)
        linarith
      have hsum_rest : (-(Fintype.card α : ℝ)) +
          R.real {x} * Real.log (R.real {x} / w (φ k) x) ≤
          ∑ y : α, R.real {y} * Real.log (R.real {y} / w (φ k) y) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
        have hge : ∑ y ∈ Finset.univ.erase x, (-1 : ℝ) ≤
            ∑ y ∈ Finset.univ.erase x, R.real {y} * Real.log (R.real {y} / w (φ k) y) :=
          Finset.sum_le_sum fun y _ ↦ hterm_ge y
        have hcard : ∑ _y ∈ Finset.univ.erase x, (-1 : ℝ) = -((Fintype.card α - 1 : ℕ) : ℝ) := by
          simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x)]
        have hcard2 : -((Fintype.card α : ℝ)) ≤ -((Fintype.card α - 1 : ℕ) : ℝ) := by
          have : ((Fintype.card α - 1 : ℕ) : ℝ) ≤ (Fintype.card α : ℝ) := by
            exact_mod_cast Nat.sub_le (Fintype.card α) 1
          linarith
        linarith
      have hlog_le : Real.log (R.real {x} / w (φ k) x) ≤ B / R.real {x} := by
        rw [le_div_iff₀ hRx]
        dsimp [B]
        linarith [hkl_sum]
      have hexp_le : R.real {x} / w (φ k) x ≤ Real.exp (B / R.real {x}) := by
        rw [← Real.exp_log (div_pos hRx (hQ_pos x))]
        exact Real.exp_le_exp.mpr hlog_le
      rw [div_le_iff₀ (hQ_pos x)] at hexp_le
      dsimp [c]
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), mul_comm] at *
      linarith
    have hlow' : ∀ k : ℕ, c ≤ (gibbsTilt P Cfin (lam (φ k))).real {x} := hlow
    have hlim_ge : c ≤ wstar x :=
      ge_of_tendsto (hlim_pt x) (Filter.Eventually.of_forall hlow')
    linarith
  exact ⟨lam, φ, wstar, ⟨Qm, hQm_prob⟩, hφ_mono, hwstar_nn, hQm_real, hlim_pt, hwstar_pos, hspec⟩

/-- **Closure primal–dual equivalence at `a = 0`** (Lemma 5.2, `multiacc.tex`,
lines 29–38): on a finite discrete space with full-support `P`, there exists a probability
measure `Qstar ∈ multiaccuracyPolytope 0 R (Cfin : Set (Set α))` lying in the closure of
`gibbsFamily P Cfin` (approximated arbitrarily closely pointwise by Gibbs distributions) that
minimizes `klDivReal Q P` over `multiaccuracyPolytope 0 R (Cfin : Set (Set α))`, minimizes
`klDivReal R Q` over `gibbsFamily P Cfin`, and satisfies the exact Pythagorean identity
`klDivReal R P = klDivReal R Qstar + klDivReal Qstar P`. -/
theorem exists_gibbs_closure_primal_dual_minimizer_zero [Finite α] [MeasurableSingletonClass α]
    (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hP : ∀ x : α, 0 < P.real {x}) (Cfin : Finset (Set α)) :
    ∃ Qstar : ProbabilityMeasure α,
      Qstar ∈ multiaccuracyPolytope 0 R (Cfin : Set (Set α)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ Q ∈ gibbsFamily P Cfin,
        ∀ x : α, |Q.real {x} - (Qstar : Measure α).real {x}| < ε) ∧
      (∀ Q ∈ multiaccuracyPolytope 0 R (Cfin : Set (Set α)),
        klDivReal (Qstar : Measure α) P ≤ klDivReal (Q : Measure α) P) ∧
      (∀ lam' : Cfin → ℝ,
        klDivReal R (Qstar : Measure α) ≤ klDivReal R (gibbsTilt P Cfin lam')) ∧
      (klDivReal R P =
        klDivReal R (Qstar : Measure α) + klDivReal (Qstar : Measure α) P) := by
  cases nonempty_fintype α
  obtain ⟨lam, φ, wstar, Qstar, hφ_mono, _, hQstar_real, hlim_pt, hwstar_pos, hspec⟩ :=
    exists_gibbs_closure_seq P R hP Cfin
  have hQstar_feas : Qstar ∈ multiaccuracyPolytope 0 R (Cfin : Set (Set α)) := by
    rw [mem_multiaccuracyPolytope_iff]
    intro C hC
    have hC_lim : Tendsto (fun k ↦ (gibbsTilt P Cfin (lam (φ k))).real C)
        atTop (𝓝 ((Qstar : Measure α).real C)) := by
      have h1 : ∀ k : ℕ, (gibbsTilt P Cfin (lam (φ k))).real C =
          ∑ x ∈ C.toFinite.toFinset, (gibbsTilt P Cfin (lam (φ k))).real {x} := fun k ↦ by
        have := isProbabilityMeasure_gibbsTilt P Cfin (lam (φ k))
        exact measure_real_eq_sum_singleton _ C
      have h2 : (Qstar : Measure α).real C =
          ∑ x ∈ C.toFinite.toFinset, wstar x := by
        simp_rw [← hQstar_real]
        exact measure_real_eq_sum_singleton _ C
      simp_rw [h1, h2]
      exact tendsto_finset_sum' _ fun x _ ↦ hlim_pt x
    have hbound : ∀ k : ℕ,
        |(gibbsTilt P Cfin (lam (φ k))).real C - R.real C| ≤ 1 / ((φ k : ℝ) + 1) := fun k ↦
      (mem_multiaccuracyPolytope_iff _ _ _ _).mp (hspec (φ k)).1 C hC
    have hdiff_lim : Tendsto (fun k ↦ |(gibbsTilt P Cfin (lam (φ k))).real C - R.real C|)
        atTop (𝓝 |(Qstar : Measure α).real C - R.real C|) :=
      (hC_lim.sub tendsto_const_nhds).abs
    have hzero_lim : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto hdiff_lim hzero_lim (Filter.Eventually.of_forall hbound)
  have hQstar_clos : ∀ ε : ℝ, 0 < ε → ∃ Q ∈ gibbsFamily P Cfin,
      ∀ x : α, |Q.real {x} - (Qstar : Measure α).real {x}| < ε := fun ε hε ↦ by
    have hev : ∀ x : α, ∀ᶠ k in atTop,
        |(gibbsTilt P Cfin (lam (φ k))).real {x} - (Qstar : Measure α).real {x}| < ε := fun x ↦ by
      rw [hQstar_real x]
      exact Filter.Eventually.mono
        (tendsto_iff_dist_tendsto_zero.mp (hlim_pt x) (Metric.ball_mem_nhds 0 hε))
        fun k hk ↦ by simpa [Real.dist_eq] using hk
    obtain ⟨k, hk⟩ := (Filter.eventually_all.mpr hev).exists
    exact ⟨gibbsTilt P Cfin (lam (φ k)), (mem_gibbsFamily_iff _ _ _).mpr ⟨lam (φ k), rfl⟩, hk⟩
  have hP_ne : ∀ x : α, P {x} ≠ 0 := fun x h0 ↦ by
    have := hP x; simp [Measure.real, h0] at this
  have hklQP_lim : Tendsto (fun k ↦ klDivReal (gibbsTilt P Cfin (lam (φ k))) P)
      atTop (𝓝 (klDivReal (Qstar : Measure α) P)) := by
    have hterm : ∀ x : α, Tendsto
        (fun k ↦ (gibbsTilt P Cfin (lam (φ k))).real {x} *
          Real.log ((gibbsTilt P Cfin (lam (φ k))).real {x} / P.real {x}))
        atTop (𝓝 (wstar x * Real.log (wstar x / P.real {x}))) := fun x ↦ by
      have hcont : Continuous fun u : ℝ ↦ u * Real.log u - u * Real.log (P.real {x}) :=
        Real.continuous_mul_log.sub (continuous_id.mul continuous_const)
      have heq_fn : ∀ u : ℝ,
          u * Real.log (u / P.real {x}) = u * Real.log u - u * Real.log (P.real {x}) := by
        intro u
        by_cases hu : u = 0
        · simp [hu]
        · rw [Real.log_div hu (hP x).ne']; ring
      simp_rw [heq_fn]
      exact (hcont.tendsto (wstar x)).comp (hlim_pt x)
    have hsum_lim : Tendsto
        (fun k ↦ ∑ x : α, (gibbsTilt P Cfin (lam (φ k))).real {x} *
          Real.log ((gibbsTilt P Cfin (lam (φ k))).real {x} / P.real {x}))
        atTop (𝓝 (∑ x : α, wstar x * Real.log (wstar x / P.real {x}))) :=
      tendsto_finset_sum' _ fun x _ ↦ hterm x
    have hlhs : ∀ k : ℕ,
        klDivReal (gibbsTilt P Cfin (lam (φ k))) P =
          ∑ x : α, (gibbsTilt P Cfin (lam (φ k))).real {x} *
            Real.log ((gibbsTilt P Cfin (lam (φ k))).real {x} / P.real {x}) := fun k ↦ by
      have := isProbabilityMeasure_gibbsTilt P Cfin (lam (φ k))
      exact klDivReal_eq_sum_log_singleton _ P hP_ne
    have hrhs : klDivReal (Qstar : Measure α) P =
        ∑ x : α, wstar x * Real.log (wstar x / P.real {x}) := by
      simp_rw [← hQstar_real]
      exact klDivReal_eq_sum_log_singleton _ P hP_ne
    simpa only [hlhs, hrhs] using hsum_lim
  have hklRQ_lim : Tendsto (fun k ↦ klDivReal R (gibbsTilt P Cfin (lam (φ k))))
      atTop (𝓝 (klDivReal R (Qstar : Measure α))) := by
    have hRQ_star : ∀ x : α, 0 < R.real {x} → 0 < (Qstar : Measure α).real {x} := fun x hRx ↦ by
      rw [hQstar_real x]; exact hwstar_pos x hRx
    have hterm : ∀ x : α, Tendsto
        (fun k ↦ R.real {x} * Real.log (R.real {x} / (gibbsTilt P Cfin (lam (φ k))).real {x}))
        atTop (𝓝 (R.real {x} * Real.log (R.real {x} / (Qstar : Measure α).real {x}))) := fun x ↦ by
      by_cases hRx : R.real {x} = 0
      · simp [hRx]
      · have hRpos : 0 < R.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hRx)
        have hQpos : 0 < wstar x := hwstar_pos x hRpos
        rw [hQstar_real x]
        exact tendsto_const_nhds.mul
          (((tendsto_const_nhds.div (hlim_pt x) hQpos.ne').log
            (div_pos hRpos hQpos).ne'))
    have hsum_lim : Tendsto
        (fun k ↦ ∑ x : α,
          R.real {x} * Real.log (R.real {x} / (gibbsTilt P Cfin (lam (φ k))).real {x}))
        atTop
        (𝓝 (∑ x : α, R.real {x} * Real.log (R.real {x} / (Qstar : Measure α).real {x}))) :=
      tendsto_finset_sum' _ fun x _ ↦ hterm x
    have hlhs : ∀ k : ℕ,
        klDivReal R (gibbsTilt P Cfin (lam (φ k))) =
          ∑ x : α, R.real {x} *
            Real.log (R.real {x} / (gibbsTilt P Cfin (lam (φ k))).real {x}) := fun k ↦ by
      have := isProbabilityMeasure_gibbsTilt P Cfin (lam (φ k))
      have hQne : ∀ x : α, gibbsTilt P Cfin (lam (φ k)) {x} ≠ 0 := fun x h0 ↦ by
        have := gibbsTilt_pos_of_pos P hP Cfin (lam (φ k)) x
        simp [Measure.real, h0] at this
      exact klDivReal_eq_sum_log_singleton R _ hQne
    have hrhs : klDivReal R (Qstar : Measure α) =
        ∑ x : α, R.real {x} * Real.log (R.real {x} / (Qstar : Measure α).real {x}) :=
      (klDivReal_eq_sum_of_forall_pos_imp R (Qstar : Measure α) hRQ_star).2
    simpa only [hlhs, hrhs] using hsum_lim
  have hprimal : ∀ Q ∈ multiaccuracyPolytope 0 R (Cfin : Set (Set α)),
      klDivReal (Qstar : Measure α) P ≤ klDivReal (Q : Measure α) P := fun Q hQ ↦ by
    have hsub : ∀ k : ℕ,
        klDivReal (gibbsTilt P Cfin (lam (φ k))) P ≤ klDivReal (Q : Measure α) P := fun k ↦ by
      refine (hspec (φ k)).2.1 Q ?_
      rw [mem_multiaccuracyPolytope_iff] at hQ ⊢
      intro C hC
      have := hQ C hC
      linarith [show (0 : ℝ) ≤ 1 / ((φ k : ℝ) + 1) by positivity]
    exact le_of_tendsto hklQP_lim (Filter.Eventually.of_forall hsub)
  have hdual : ∀ lam' : Cfin → ℝ,
      klDivReal R (Qstar : Measure α) ≤ klDivReal R (gibbsTilt P Cfin lam') := fun lam' ↦ by
    have hsub : ∀ k : ℕ,
        klDivReal R (gibbsTilt P Cfin (lam (φ k))) ≤
          klDivReal R (gibbsTilt P Cfin lam') + (1 / ((φ k : ℝ) + 1)) * gibbsL1Norm lam' :=
      fun k ↦ by
        have hd := (hspec (φ k)).2.2.1 lam'
        have hnn : 0 ≤ (1 / ((φ k : ℝ) + 1)) * gibbsL1Norm (lam (φ k)) :=
          mul_nonneg (by positivity) (gibbsL1Norm_nonneg _)
        linarith
    have hrhs_lim : Tendsto
        (fun k ↦ klDivReal R (gibbsTilt P Cfin lam') + (1 / ((φ k : ℝ) + 1)) * gibbsL1Norm lam')
        atTop (𝓝 (klDivReal R (gibbsTilt P Cfin lam'))) := by
      have hzero : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add (hzero.mul_const (gibbsL1Norm lam'))
    exact le_of_tendsto_of_tendsto hklRQ_lim hrhs_lim (Filter.Eventually.of_forall hsub)
  have hpyth_le :
      klDivReal R (Qstar : Measure α) + klDivReal (Qstar : Measure α) P ≤ klDivReal R P := by
    have hsub : ∀ k : ℕ,
        klDivReal R (gibbsTilt P Cfin (lam (φ k))) +
          klDivReal (gibbsTilt P Cfin (lam (φ k))) P ≤ klDivReal R P := fun k ↦ by
      have hpy := (hspec (φ k)).2.2.2
      have hnn : 0 ≤ (1 / ((φ k : ℝ) + 1)) * gibbsL1Norm (lam (φ k)) :=
        mul_nonneg (by positivity) (gibbsL1Norm_nonneg _)
      linarith
    exact le_of_tendsto (hklRQ_lim.add hklQP_lim) (Filter.Eventually.of_forall hsub)
  have hpyth_ge :
      klDivReal R P ≤ klDivReal R (Qstar : Measure α) + klDivReal (Qstar : Measure α) P := by
    have hsub : ∀ k : ℕ,
        klDivReal R P ≤
          klDivReal (Qstar : Measure α) P + klDivReal R (gibbsTilt P Cfin (lam (φ k))) :=
      fun k ↦ by
        simpa using gibbs_weak_duality P R hP Cfin 0 hQstar_feas (lam (φ k))
    have hlim := ge_of_tendsto (tendsto_const_nhds.add hklRQ_lim) (Filter.Eventually.of_forall hsub)
    linarith
  exact ⟨Qstar, hQstar_feas, hQstar_clos, hprimal, hdual, le_antisymm hpyth_ge hpyth_le⟩

/-- **Primal–dual existence for all `a ≥ 0` under full-support target `R`** (Lemma 5.2,
`multiacc.tex`, lines 29–37): when both `P` and `R` charge every singleton positively, a finite
Gibbs parameter vector `lam : Cfin → ℝ` attaining both the MaxEnt primal and `ℓ₁`-regularized
LL-KLIEP dual exists for every `a ≥ 0` (including `a = 0`). -/
theorem exists_gibbs_primal_dual_minimizer_of_pos_target [Finite α] [MeasurableSingletonClass α]
    (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hP : ∀ x : α, 0 < P.real {x}) (hR : ∀ x : α, 0 < R.real {x})
    (Cfin : Finset (Set α)) {a : ℝ} (ha : 0 ≤ a) :
    ∃ lam : Cfin → ℝ,
      (⟨gibbsTilt P Cfin lam, isProbabilityMeasure_gibbsTilt P Cfin lam⟩ :
        ProbabilityMeasure α) ∈ multiaccuracyPolytope a R (Cfin : Set (Set α)) ∧
      (∀ Q ∈ multiaccuracyPolytope a R (Cfin : Set (Set α)),
        klDivReal (gibbsTilt P Cfin lam) P ≤ klDivReal (Q : Measure α) P) ∧
      (∀ lam' : Cfin → ℝ,
        klDivReal R (gibbsTilt P Cfin lam) + a * gibbsL1Norm lam ≤
          klDivReal R (gibbsTilt P Cfin lam') + a * gibbsL1Norm lam') ∧
      (klDivReal R P =
        klDivReal R (gibbsTilt P Cfin lam) + klDivReal (gibbsTilt P Cfin lam) P +
          a * gibbsL1Norm lam) := by
  rcases lt_or_eq_of_le ha with ha_pos | rfl
  · exact exists_gibbs_primal_dual_minimizer P R hP Cfin ha_pos
  · cases nonempty_fintype α
    obtain ⟨lam, φ, wstar, Qstar, hφ_mono, _, hQstar_real, hlim_pt, hwstar_pos, hspec⟩ :=
      exists_gibbs_closure_seq P R hP Cfin
    have hwstar_all_pos : ∀ x : α, 0 < wstar x := fun x ↦ hwstar_pos x (hR x)
    let T : ((Cfin → ℝ) × ℝ) →ₗ[ℝ] (α → ℝ) :=
      { toFun := fun p x ↦ gibbsLogPotential Cfin p.1 x + p.2
        map_add' := fun p q ↦ by
          ext x
          simp only [gibbsLogPotential_def, Pi.add_apply, Prod.fst_add, Prod.snd_add]
          have hadd : ∀ C : Cfin,
              (C.1).indicator (fun _ ↦ p.1 C + q.1 C) x =
                (C.1).indicator (fun _ ↦ p.1 C) x + (C.1).indicator (fun _ ↦ q.1 C) x :=
            fun C ↦ by by_cases hx : x ∈ C.1 <;> simp [hx]
          simp_rw [hadd, Finset.sum_add_distrib]
          ring
        map_smul' := fun r p ↦ by
          ext x
          simp only [gibbsLogPotential_def, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, RingHom.id_apply]
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          by_cases hx : x ∈ C.1 <;> simp [hx] }
    let V : Submodule ℝ (α → ℝ) := LinearMap.range T
    have hV_closed : IsClosed (V : Set (α → ℝ)) := V.isClosed_of_finiteDimensional
    let gSeq : ℕ → (α → ℝ) := fun k x ↦
      Real.log ((gibbsTilt P Cfin (lam (φ k))).real {x} / P.real {x})
    let gstar : α → ℝ := fun x ↦ Real.log (wstar x / P.real {x})
    have hgSeq_mem : ∀ k : ℕ, gSeq k ∈ V := fun k ↦ by
      refine ⟨(lam (φ k), -Real.log (gibbsPartitionFn P Cfin (lam (φ k)))), ?_⟩
      ext x
      have hsing := gibbsTilt_real_singleton P Cfin (lam (φ k)) x
      have hZ_pos : 0 < gibbsPartitionFn P Cfin (lam (φ k)) :=
        gibbsPartitionFn_pos P Cfin (lam (φ k))
      have hratio : (gibbsTilt P Cfin (lam (φ k))).real {x} / P.real {x} =
          Real.exp (gibbsLogPotential Cfin (lam (φ k)) x) /
            gibbsPartitionFn P Cfin (lam (φ k)) := by
        rw [hsing]
        dsimp [gibbsPartitionFn]
        field_simp [(hP x).ne', hZ_pos.ne']
      simp only [gSeq, T, LinearMap.coe_mk, AddHom.coe_mk, hratio,
        Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
      ring
    have hgSeq_lim : Tendsto gSeq atTop (𝓝 gstar) := by
      rw [tendsto_pi_nhds]
      intro x
      have hdiv_lim : Tendsto (fun k ↦ (gibbsTilt P Cfin (lam (φ k))).real {x} / P.real {x})
          atTop (𝓝 (wstar x / P.real {x})) := (hlim_pt x).div_const _
      exact hdiv_lim.log (div_pos (hwstar_all_pos x) (hP x)).ne'
    have hgstar_mem : gstar ∈ V :=
      hV_closed.mem_of_tendsto hgSeq_lim (Filter.Eventually.of_forall hgSeq_mem)
    obtain ⟨⟨lamstar, c⟩, hc_eq⟩ := hgstar_mem
    have hQstar_eq_gibbs : (Qstar : Measure α) = gibbsTilt P Cfin lamstar := by
      have : IsProbabilityMeasure (gibbsTilt P Cfin lamstar) :=
        isProbabilityMeasure_gibbsTilt P Cfin lamstar
      refine measure_eq_of_real_singleton_eq _ _ fun x ↦ ?_
      have hx_log : Real.log (wstar x / P.real {x}) = gibbsLogPotential Cfin lamstar x + c := by
        simpa [T, gstar] using (congrFun hc_eq x).symm
      have hx_w :
          wstar x = P.real {x} * Real.exp c * Real.exp (gibbsLogPotential Cfin lamstar x) := by
        have hexp := congrArg Real.exp hx_log
        rw [Real.exp_log (div_pos (hwstar_all_pos x) (hP x)), Real.exp_add] at hexp
        have hmul := congrArg (P.real {x} * ·) hexp
        rw [mul_div_cancel₀ _ (hP x).ne'] at hmul
        linarith [hmul]
      have hsum_w : ∑ y : α, wstar y = 1 := by
        simp_rw [← hQstar_real]
        rw [← measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
          (fun x _ ↦ measurableSet_singleton x)]
        simp [Set.iUnion_of_singleton, probReal_univ]
      have hZ_eq : Real.exp c * gibbsPartitionFn P Cfin lamstar = 1 := by
        dsimp [gibbsPartitionFn]
        rw [Finset.mul_sum]
        calc ∑ y : α,
                Real.exp c * (P.real {y} * Real.exp (gibbsLogPotential Cfin lamstar y))
            = ∑ y : α,
                P.real {y} * Real.exp c * Real.exp (gibbsLogPotential Cfin lamstar y) := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_; ring
          _ = ∑ y : α, wstar y := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                have hy_log : Real.log (wstar y / P.real {y}) =
                    gibbsLogPotential Cfin lamstar y + c := by
                  simpa [T, gstar] using (congrFun hc_eq y).symm
                have hexp := congrArg Real.exp hy_log
                rw [Real.exp_log (div_pos (hwstar_all_pos y) (hP y)), Real.exp_add] at hexp
                have hmul := congrArg (P.real {y} * ·) hexp
                rw [mul_div_cancel₀ _ (hP y).ne'] at hmul
                linarith [hmul]
          _ = 1 := hsum_w
      have hZ_pos : 0 < gibbsPartitionFn P Cfin lamstar := gibbsPartitionFn_pos P Cfin lamstar
      have hexp_c : Real.exp c = 1 / gibbsPartitionFn P Cfin lamstar := by
        field_simp [hZ_pos.ne']
        linarith
      rw [hQstar_real x, hx_w, hexp_c, gibbsTilt_real_singleton]
      dsimp [gibbsPartitionFn]
      ring
    have hfeas_Qstar : Qstar ∈ multiaccuracyPolytope 0 R (Cfin : Set (Set α)) := by
      rw [mem_multiaccuracyPolytope_iff]
      intro C hC
      have hC_lim : Tendsto (fun k ↦ (gibbsTilt P Cfin (lam (φ k))).real C)
          atTop (𝓝 ((Qstar : Measure α).real C)) := by
        have h1 : ∀ k : ℕ, (gibbsTilt P Cfin (lam (φ k))).real C =
            ∑ x ∈ C.toFinite.toFinset, (gibbsTilt P Cfin (lam (φ k))).real {x} := fun k ↦ by
          have := isProbabilityMeasure_gibbsTilt P Cfin (lam (φ k))
          exact measure_real_eq_sum_singleton _ C
        have h2 : (Qstar : Measure α).real C = ∑ x ∈ C.toFinite.toFinset, wstar x := by
          simp_rw [← hQstar_real]; exact measure_real_eq_sum_singleton _ C
        simp_rw [h1, h2]
        exact tendsto_finset_sum' _ fun x _ ↦ hlim_pt x
      have hbound : ∀ k : ℕ,
          |(gibbsTilt P Cfin (lam (φ k))).real C - R.real C| ≤ 1 / ((φ k : ℝ) + 1) := fun k ↦
        (mem_multiaccuracyPolytope_iff _ _ _ _).mp (hspec (φ k)).1 C hC
      have hzero : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto ((hC_lim.sub tendsto_const_nhds).abs) hzero
        (Filter.Eventually.of_forall hbound)
    have hfeas : (⟨gibbsTilt P Cfin lamstar, isProbabilityMeasure_gibbsTilt P Cfin lamstar⟩ :
        ProbabilityMeasure α) ∈ multiaccuracyPolytope 0 R (Cfin : Set (Set α)) := by
      refine (mem_multiaccuracyPolytope_iff 0 R (Cfin : Set (Set α)) _).mpr fun C hC ↦ ?_
      simpa [hQstar_eq_gibbs] using
        (mem_multiaccuracyPolytope_iff 0 R (Cfin : Set (Set α)) Qstar).mp hfeas_Qstar C hC
    have hcs : ∀ C : Cfin,
        lamstar C * ((gibbsTilt P Cfin lamstar).real C.1 - R.real C.1) + 0 * |lamstar C| = 0 :=
      fun C ↦ by
        have hacc := (mem_multiaccuracyPolytope_iff _ _ _ _).mp hfeas C.1 (Finset.mem_coe.mpr C.2)
        have heq : (gibbsTilt P Cfin lamstar).real C.1 - R.real C.1 = 0 :=
          abs_nonpos_iff.mp hacc
        simp [heq]
    obtain ⟨hprimal, _, hdual, hpyth⟩ :=
      gibbs_optimality_of_complementary_slackness P R hP Cfin 0 lamstar hfeas hcs
    exact ⟨lamstar, hfeas, hprimal, hdual, hpyth⟩

/-- **Boundary counterexample at `a = 0` without full-support `R`** (`multiacc.tex`, line 38):
on `Bool`, for uniform `P`, Dirac target `R = δ_{true}`, and `Cfin = {{true}}`, `K^0(R, Cfin)`
has the unique element `R`, which lies in the closure of `gibbsFamily P Cfin` but does not belong
to `gibbsFamily P Cfin` itself (`R.real {false} = 0`, whereas every `Q ∈ gibbsFamily P Cfin`
charges `{false}` positively). -/
theorem gibbs_zero_not_attained_counterexample :
    let P : Measure Bool :=
      Measure.count.withDensity fun b ↦ ENNReal.ofReal (if b then 1 / 2 else 1 / 2)
    let R : Measure Bool := Measure.dirac true
    let Cfin : Finset (Set Bool) := {{true}}
    IsProbabilityMeasure P ∧
    IsProbabilityMeasure R ∧
    (∀ x : Bool, 0 < P.real {x}) ∧
    (⟨R, inferInstance⟩ : ProbabilityMeasure Bool) ∈
      multiaccuracyPolytope 0 R (Cfin : Set (Set Bool)) ∧
    (∀ Q ∈ multiaccuracyPolytope 0 R (Cfin : Set (Set Bool)), (Q : Measure Bool) = R) ∧
    R ∉ gibbsFamily P Cfin := by
  intro P R Cfin
  have hP_sing : ∀ x : Bool, P {x} = ENNReal.ofReal (1 / 2) := fun x ↦ by
    dsimp [P]
    rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
      Measure.count_singleton, mul_one]
    cases x <;> simp
  have hP_prob : IsProbabilityMeasure P :=
    { measure_univ := by
        have huniv : ({false} : Set Bool) ∪ {true} = Set.univ := by ext b; cases b <;> simp
        have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
        rw [← huniv, measure_union hdisj (measurableSet_singleton true), hP_sing false,
          hP_sing true, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num }
  have hP_pos : ∀ x : Bool, 0 < P.real {x} := fun x ↦ by
    rw [Measure.real, hP_sing x, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hR_prob : IsProbabilityMeasure R := Measure.dirac.isProbabilityMeasure
  have hfeas : (⟨R, hR_prob⟩ : ProbabilityMeasure Bool) ∈
      multiaccuracyPolytope 0 R (Cfin : Set (Set Bool)) :=
    (mem_multiaccuracyPolytope_iff 0 R (Cfin : Set (Set Bool)) ⟨R, hR_prob⟩).mpr fun _ _ ↦ by
      simp
  have huniq : ∀ Q ∈ multiaccuracyPolytope 0 R (Cfin : Set (Set Bool)),
      (Q : Measure Bool) = R := fun Q hQ ↦ by
    have htrue_mem : ({true} : Set Bool) ∈ (Cfin : Set (Set Bool)) := by simp [Cfin]
    have hacc := (mem_multiaccuracyPolytope_iff 0 R (Cfin : Set (Set Bool)) Q).mp hQ
      {true} htrue_mem
    have hQ_true : (Q : Measure Bool).real {true} = 1 := by
      have hR_true : R.real {true} = 1 := by simp [R, Measure.real]
      linarith [abs_nonpos_iff.mp hacc]
    have hQ_sum : (Q : Measure Bool).real {false} + (Q : Measure Bool).real {true} = 1 := by
      have huniv : ({false} : Set Bool) ∪ {true} = Set.univ := by ext b; cases b <;> simp
      have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
      rw [← measureReal_union hdisj (measurableSet_singleton true), huniv, probReal_univ]
    have hQ_false : (Q : Measure Bool).real {false} = 0 := by linarith
    refine measure_eq_of_real_singleton_eq (Q : Measure Bool) R fun b ↦ ?_
    cases b
    · rw [hQ_false]; simp [R, Measure.real]
    · rw [hQ_true]; simp [R, Measure.real]
  have hnot : R ∉ gibbsFamily P Cfin := by
    intro hmem
    obtain ⟨lam, hlam⟩ := (mem_gibbsFamily_iff P Cfin R).mp hmem
    have hpos := gibbsTilt_pos_of_pos P hP_pos Cfin lam false
    rw [hlam] at hpos
    have h0 : R.real {false} = 0 := by simp [R, Measure.real]
    linarith
  exact ⟨hP_prob, hR_prob, hP_pos, hfeas, huniq, hnot⟩

end GibbsZeroAndClosure

/-! ### Failure of multi-group attribution under `0`-multiaccuracy (Theorem 5.3) -/

section MultiaccuracyAttributionGap

private noncomputable def twoBitMeasure (w : Bool × Bool → ℝ) : Measure (Bool × Bool) :=
  Measure.count.withDensity fun x ↦ ENNReal.ofReal (w x)

private lemma twoBitMeasure_singleton (w : Bool × Bool → ℝ) (x : Bool × Bool) :
    twoBitMeasure w {x} = ENNReal.ofReal (w x) := by
  rw [twoBitMeasure, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, Measure.count_singleton, mul_one]

private lemma twoBitMeasure_real_singleton (w : Bool × Bool → ℝ) (hw : ∀ x, 0 ≤ w x)
    (x : Bool × Bool) :
    (twoBitMeasure w).real {x} = w x := by
  simp [Measure.real, twoBitMeasure_singleton, ENNReal.toReal_ofReal (hw x)]

private lemma isProbabilityMeasure_twoBitMeasure (w : Bool × Bool → ℝ)
    (hw_nn : ∀ x, 0 ≤ w x) (hw_sum : ∑ x : Bool × Bool, w x = 1) :
    IsProbabilityMeasure (twoBitMeasure w) where
  measure_univ := by
    rw [twoBitMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_fintype]
    simp only [Measure.count_singleton, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw_nn x), hw_sum, ENNReal.ofReal_one]

private lemma twoBitMeasure_real_set (w : Bool × Bool → ℝ) (hw : ∀ x, 0 ≤ w x)
    (s : Set (Bool × Bool)) :
    (twoBitMeasure w).real s = ∑ x ∈ s.toFinite.toFinset, w x := by
  have hunion : (⋃ x ∈ s.toFinite.toFinset, ({x} : Set (Bool × Bool))) = s := by ext x; simp
  conv_lhs => rw [← hunion]
  rw [measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x)
    (fun x _ ↦ by rw [twoBitMeasure_singleton]; exact ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun x _ ↦ twoBitMeasure_real_singleton w hw x

private noncomputable def twoBitUniformWeight : Bool × Bool → ℝ
  | _ => 1 / 4

private noncomputable def twoBitTargetWeight : Bool × Bool → ℝ
  | (false, false) => 1 / 4
  | (false, true) => 1 / 4
  | (true, false) => 0
  | (true, true) => 1 / 2

private noncomputable def twoBitMaxEntWeight : Bool × Bool → ℝ
  | (false, false) => 1 / 8
  | (false, true) => 3 / 8
  | (true, false) => 1 / 8
  | (true, true) => 3 / 8

private lemma twoBitUniformWeight_nonneg (x : Bool × Bool) : 0 ≤ twoBitUniformWeight x := by
  fin_cases x <;> norm_num [twoBitUniformWeight]

private lemma twoBitTargetWeight_nonneg (x : Bool × Bool) : 0 ≤ twoBitTargetWeight x := by
  fin_cases x <;> norm_num [twoBitTargetWeight]

private lemma twoBitMaxEntWeight_nonneg (x : Bool × Bool) : 0 ≤ twoBitMaxEntWeight x := by
  fin_cases x <;> norm_num [twoBitMaxEntWeight]

/-- Uniform distribution `P` on `{0, 1}^2` (`multiacc.tex`, line 60). -/
noncomputable def twoBitUniform : Measure (Bool × Bool) :=
  twoBitMeasure twoBitUniformWeight

/-- Target distribution `R` on `{0, 1}^2` with `R(00) = R(01) = 1/4, R(10) = 0, R(11) = 1/2`
(`multiacc.tex`, line 61). -/
noncomputable def twoBitTarget : Measure (Bool × Bool) :=
  twoBitMeasure twoBitTargetWeight

/-- `0`-multiaccurate MaxEnt / LL-KLIEP distribution `Q^0 = B(1/2) × B(3/4)` on `{0, 1}^2`
(`multiacc.tex`, line 64). -/
noncomputable def twoBitMaxEnt : Measure (Bool × Bool) :=
  twoBitMeasure twoBitMaxEntWeight

/-- Collection `C` of all `1`-dimensional subcubes `{x : {0, 1}^2 | x_i = a}`
(`multiacc.tex`, line 62). -/
noncomputable def twoBitSubcubes : Finset (Set (Bool × Bool)) :=
  {{x | x.1 = false}, {x | x.1 = true}, {x | x.2 = false}, {x | x.2 = true}}

/-- Definitional unfolding of `twoBitSubcubes`. -/
theorem twoBitSubcubes_def :
    twoBitSubcubes =
      ({{x | x.1 = false}, {x | x.1 = true}, {x | x.2 = false}, {x | x.2 = true}} :
        Finset (Set (Bool × Bool))) := by
  rfl

/-- `twoBitUniform` is a probability measure. -/
instance isProbabilityMeasure_twoBitUniform : IsProbabilityMeasure twoBitUniform :=
  isProbabilityMeasure_twoBitMeasure twoBitUniformWeight twoBitUniformWeight_nonneg (by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [twoBitUniformWeight])

/-- `twoBitTarget` is a probability measure. -/
instance isProbabilityMeasure_twoBitTarget : IsProbabilityMeasure twoBitTarget :=
  isProbabilityMeasure_twoBitMeasure twoBitTargetWeight twoBitTargetWeight_nonneg (by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [twoBitTargetWeight])

/-- `twoBitMaxEnt` is a probability measure. -/
instance isProbabilityMeasure_twoBitMaxEnt : IsProbabilityMeasure twoBitMaxEnt :=
  isProbabilityMeasure_twoBitMeasure twoBitMaxEntWeight twoBitMaxEntWeight_nonneg (by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [twoBitMaxEntWeight])

/-- Singleton probability of `twoBitUniform` (`1/4` at every point). -/
theorem twoBitUniform_real_singleton (x : Bool × Bool) :
    twoBitUniform.real {x} = 1 / 4 := by
  rw [twoBitUniform, twoBitMeasure_real_singleton _ twoBitUniformWeight_nonneg]
  fin_cases x <;> norm_num [twoBitUniformWeight]

/-- Singleton probability of `twoBitTarget`. -/
theorem twoBitTarget_real_singleton (x : Bool × Bool) :
    twoBitTarget.real {x} =
      match x with
      | (false, false) => 1 / 4
      | (false, true) => 1 / 4
      | (true, false) => 0
      | (true, true) => 1 / 2 := by
  rw [twoBitTarget, twoBitMeasure_real_singleton _ twoBitTargetWeight_nonneg]
  fin_cases x <;> norm_num [twoBitTargetWeight]

/-- Singleton probability of `twoBitMaxEnt`. -/
theorem twoBitMaxEnt_real_singleton (x : Bool × Bool) :
    twoBitMaxEnt.real {x} =
      match x with
      | (false, false) => 1 / 8
      | (false, true) => 3 / 8
      | (true, false) => 1 / 8
      | (true, true) => 3 / 8 := by
  rw [twoBitMaxEnt, twoBitMeasure_real_singleton _ twoBitMaxEntWeight_nonneg]
  fin_cases x <;> norm_num [twoBitMaxEntWeight]

private lemma twoBitMaxEnt_isMultiaccurate :
    IsMultiaccurate 0 twoBitTarget twoBitMaxEnt (twoBitSubcubes : Set (Set (Bool × Bool))) := by
  rw [isMultiaccurate_iff]
  intro C hC
  have hmem : C ∈ twoBitSubcubes := Finset.mem_coe.mp hC
  simp only [twoBitSubcubes, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · have hQ : twoBitMaxEnt.real {x : Bool × Bool | x.1 = false} = 1 / 2 := by
      rw [twoBitMaxEnt, twoBitMeasure_real_set _ twoBitMaxEntWeight_nonneg]
      have hset : ({x : Bool × Bool | x.1 = false} : Set (Bool × Bool)).toFinite.toFinset =
          {(false, false), (false, true)} := by ext ⟨a, b⟩; cases a <;> cases b <;> simp
      rw [hset, Finset.sum_pair (by decide)]
      norm_num [twoBitMaxEntWeight]
    have hR : twoBitTarget.real {x : Bool × Bool | x.1 = false} = 1 / 2 := by
      rw [twoBitTarget, twoBitMeasure_real_set _ twoBitTargetWeight_nonneg]
      have hset : ({x : Bool × Bool | x.1 = false} : Set (Bool × Bool)).toFinite.toFinset =
          {(false, false), (false, true)} := by ext ⟨a, b⟩; cases a <;> cases b <;> simp
      rw [hset, Finset.sum_pair (by decide)]
      norm_num [twoBitTargetWeight]
    rw [hQ, hR]; norm_num
  · have hQ : twoBitMaxEnt.real {x : Bool × Bool | x.1 = true} = 1 / 2 := by
      rw [twoBitMaxEnt, twoBitMeasure_real_set _ twoBitMaxEntWeight_nonneg]
      have hset : ({x : Bool × Bool | x.1 = true} : Set (Bool × Bool)).toFinite.toFinset =
          {(true, false), (true, true)} := by ext ⟨a, b⟩; cases a <;> cases b <;> simp
      rw [hset, Finset.sum_pair (by decide)]
      norm_num [twoBitMaxEntWeight]
    have hR : twoBitTarget.real {x : Bool × Bool | x.1 = true} = 1 / 2 := by
      rw [twoBitTarget, twoBitMeasure_real_set _ twoBitTargetWeight_nonneg]
      have hset : ({x : Bool × Bool | x.1 = true} : Set (Bool × Bool)).toFinite.toFinset =
          {(true, false), (true, true)} := by ext ⟨a, b⟩; cases a <;> cases b <;> simp
      rw [hset, Finset.sum_pair (by decide)]
      norm_num [twoBitTargetWeight]
    rw [hQ, hR]; norm_num
  · have hQ : twoBitMaxEnt.real {x : Bool × Bool | x.2 = false} = 1 / 4 := by
      rw [twoBitMaxEnt, twoBitMeasure_real_set _ twoBitMaxEntWeight_nonneg]
      have hset : ({x : Bool × Bool | x.2 = false} : Set (Bool × Bool)).toFinite.toFinset =
          {(false, false), (true, false)} := by ext ⟨a, b⟩; cases a <;> cases b <;> simp
      rw [hset, Finset.sum_pair (by decide)]
      norm_num [twoBitMaxEntWeight]
    have hR : twoBitTarget.real {x : Bool × Bool | x.2 = false} = 1 / 4 := by
      rw [twoBitTarget, twoBitMeasure_real_set _ twoBitTargetWeight_nonneg]
      have hset : ({x : Bool × Bool | x.2 = false} : Set (Bool × Bool)).toFinite.toFinset =
          {(false, false), (true, false)} := by ext ⟨a, b⟩; cases a <;> cases b <;> simp
      rw [hset, Finset.sum_pair (by decide)]
      norm_num [twoBitTargetWeight]
    rw [hQ, hR]; norm_num
  · have hQ : twoBitMaxEnt.real {x : Bool × Bool | x.2 = true} = 3 / 4 := by
      rw [twoBitMaxEnt, twoBitMeasure_real_set _ twoBitMaxEntWeight_nonneg]
      have hset : ({x : Bool × Bool | x.2 = true} : Set (Bool × Bool)).toFinite.toFinset =
          {(false, true), (true, true)} := by ext ⟨a, b⟩; cases a <;> cases b <;> simp
      rw [hset, Finset.sum_pair (by decide)]
      norm_num [twoBitMaxEntWeight]
    have hR : twoBitTarget.real {x : Bool × Bool | x.2 = true} = 3 / 4 := by
      rw [twoBitTarget, twoBitMeasure_real_set _ twoBitTargetWeight_nonneg]
      have hset : ({x : Bool × Bool | x.2 = true} : Set (Bool × Bool)).toFinite.toFinset =
          {(false, true), (true, true)} := by ext ⟨a, b⟩; cases a <;> cases b <;> simp
      rw [hset, Finset.sum_pair (by decide)]
      norm_num [twoBitTargetWeight]
    rw [hQ, hR]; norm_num

private lemma twoBitMaxEnt_eq_gibbsTilt :
    ∃ lam : twoBitSubcubes → ℝ, gibbsTilt twoBitUniform twoBitSubcubes lam = twoBitMaxEnt := by
  classical
  let C11 : Set (Bool × Bool) := {x | x.2 = true}
  have hC11 : C11 ∈ twoBitSubcubes := by simp [C11, twoBitSubcubes]
  let lam : twoBitSubcubes → ℝ := fun C ↦ if C.1 = C11 then Real.log 3 else 0
  have : IsProbabilityMeasure (gibbsTilt twoBitUniform twoBitSubcubes lam) :=
    isProbabilityMeasure_gibbsTilt twoBitUniform twoBitSubcubes lam
  refine ⟨lam, measure_eq_of_real_singleton_eq _ _ fun x ↦ ?_⟩
  have hpot : ∀ y : Bool × Bool,
      gibbsLogPotential twoBitSubcubes lam y = if y.2 = true then Real.log 3 else 0 := fun y ↦ by
    rw [gibbsLogPotential_def, Finset.sum_eq_single ⟨C11, hC11⟩]
    · by_cases hy : y.2 = true
      · have hyC : y ∈ C11 := hy
        simp [lam, hy, hyC]
      · have hyC : y ∉ C11 := hy
        simp [lam, hy, hyC]
    · intro C _ hC
      have hne : C.1 ≠ C11 := fun h ↦ hC (Subtype.ext h)
      by_cases hy : y ∈ C.1 <;> simp [lam, hne, hy]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hZ : (∑ y : Bool × Bool, twoBitUniform.real {y} *
      Real.exp (gibbsLogPotential twoBitSubcubes lam y)) = 2 := by
    simp_rw [hpot, twoBitUniform_real_singleton]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num
  rw [gibbsTilt_real_singleton, hZ, hpot, twoBitUniform_real_singleton, twoBitMaxEnt_real_singleton]
  fin_cases x <;>
    simp only [↓reduceIte, Bool.false_eq_true, Real.exp_zero,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)] <;>
    norm_num

/-- **Primal–dual optimality of `twoBitMaxEnt` (`Q^0`)** (`multiacc.tex`, lines 64–67):
`twoBitMaxEnt` is the unique `0`-multiaccurate distribution minimizing `klDivReal Q twoBitUniform`,
and simultaneously minimizes `klDivReal twoBitTarget Q` over the Gibbs family `gibbsFamily`. -/
theorem twoBitMaxEnt_is_primal_dual_minimizer :
    (⟨twoBitMaxEnt, isProbabilityMeasure_twoBitMaxEnt⟩ : ProbabilityMeasure (Bool × Bool)) ∈
      multiaccuracyPolytope 0 twoBitTarget (twoBitSubcubes : Set (Set (Bool × Bool))) ∧
    (∀ Q ∈ multiaccuracyPolytope 0 twoBitTarget (twoBitSubcubes : Set (Set (Bool × Bool))),
      klDivReal twoBitMaxEnt twoBitUniform ≤ klDivReal (Q : Measure (Bool × Bool)) twoBitUniform) ∧
    (∀ Q ∈ multiaccuracyPolytope 0 twoBitTarget (twoBitSubcubes : Set (Set (Bool × Bool))),
      klDivReal (Q : Measure (Bool × Bool)) twoBitUniform =
        klDivReal twoBitMaxEnt twoBitUniform →
        (Q : Measure (Bool × Bool)) = twoBitMaxEnt) ∧
    (∃ lam : twoBitSubcubes → ℝ,
      gibbsTilt twoBitUniform twoBitSubcubes lam = twoBitMaxEnt ∧
      ∀ lam' : twoBitSubcubes → ℝ,
        klDivReal twoBitTarget twoBitMaxEnt ≤
          klDivReal twoBitTarget (gibbsTilt twoBitUniform twoBitSubcubes lam')) := by
  obtain ⟨lam, hlam_eq⟩ := twoBitMaxEnt_eq_gibbsTilt
  have hP_pos : ∀ x : Bool × Bool, 0 < twoBitUniform.real {x} := fun x ↦ by
    rw [twoBitUniform_real_singleton]; norm_num
  have hfeas : (⟨gibbsTilt twoBitUniform twoBitSubcubes lam,
      isProbabilityMeasure_gibbsTilt twoBitUniform twoBitSubcubes lam⟩ :
      ProbabilityMeasure (Bool × Bool)) ∈
      multiaccuracyPolytope 0 twoBitTarget (twoBitSubcubes : Set (Set (Bool × Bool))) := by
    refine (mem_multiaccuracyPolytope_iff 0 twoBitTarget _ _).mpr fun C hC ↦ ?_
    simpa [hlam_eq] using (isMultiaccurate_iff _ _ _ _).mp twoBitMaxEnt_isMultiaccurate C hC
  have hcs : ∀ C : twoBitSubcubes,
      lam C * ((gibbsTilt twoBitUniform twoBitSubcubes lam).real C.1 - twoBitTarget.real C.1) +
        0 * |lam C| = 0 := fun C ↦ by
    have hacc : |(gibbsTilt twoBitUniform twoBitSubcubes lam).real C.1 - twoBitTarget.real C.1| ≤
        0 := by
      simpa [hlam_eq] using
        (isMultiaccurate_iff _ _ _ _).mp twoBitMaxEnt_isMultiaccurate C.1 (Finset.mem_coe.mpr C.2)
    have heq : (gibbsTilt twoBitUniform twoBitSubcubes lam).real C.1 - twoBitTarget.real C.1 =
        0 := abs_nonpos_iff.mp hacc
    simp [heq]
  obtain ⟨hprimal, hunique, hdual, _⟩ :=
    gibbs_optimality_of_complementary_slackness twoBitUniform twoBitTarget hP_pos twoBitSubcubes 0
      lam hfeas hcs
  have hfeas' : (⟨twoBitMaxEnt, isProbabilityMeasure_twoBitMaxEnt⟩ :
      ProbabilityMeasure (Bool × Bool)) ∈
      multiaccuracyPolytope 0 twoBitTarget (twoBitSubcubes : Set (Set (Bool × Bool))) :=
    (mem_multiaccuracyPolytope_iff 0 twoBitTarget _ _).mpr
      ((isMultiaccurate_iff _ _ _ _).mp twoBitMaxEnt_isMultiaccurate)
  refine ⟨hfeas', fun Q hQ ↦ ?_, fun Q hQ heq ↦ ?_, ⟨lam, hlam_eq, fun lam' ↦ ?_⟩⟩
  · simpa [hlam_eq] using hprimal Q hQ
  · have h := hunique Q hQ (by simpa [hlam_eq] using heq)
    simpa [hlam_eq] using h
  · simpa [hlam_eq] using hdual lam'

/-- **Conditional KL divergence values on `C = {x | x.1 = false}`** (Theorem 5.3,
`multiacc.tex`, lines 52–55 & 69–70):
* `R.real C = 1/2`,
* `klDivReal (R[|C]) (P[|C]) = 0`,
* `klDivReal (Q^0[|C]) (P[|C]) = d(3/4, 1/2)`,
* `klDivReal (R[|C]) (Q^0[|C]) = d(1/2, 3/4)`. -/
theorem twoBit_cond_klDivReal_values :
    let C : Set (Bool × Bool) := {x | x.1 = false}
    C ∈ (twoBitSubcubes : Set (Set (Bool × Bool))) ∧
    twoBitTarget.real C = 1 / 2 ∧
    klDivReal (twoBitTarget[|C]) (twoBitUniform[|C]) = 0 ∧
    klDivReal (twoBitMaxEnt[|C]) (twoBitUniform[|C]) =
      binaryKLReal ⟨3 / 4, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ ∧
    klDivReal (twoBitTarget[|C]) (twoBitMaxEnt[|C]) =
      binaryKLReal ⟨1 / 2, by norm_num, by norm_num⟩ ⟨3 / 4, by norm_num, by norm_num⟩ := by
  intro C
  have hC_mem : C ∈ (twoBitSubcubes : Set (Set (Bool × Bool))) := by simp [C, twoBitSubcubes]
  have hCm : MeasurableSet C := C.toFinite.measurableSet
  have hC_set : C.toFinite.toFinset = {(false, false), (false, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp [C]
  have hRC : twoBitTarget.real C = 1 / 2 := by
    rw [twoBitTarget, twoBitMeasure_real_set _ twoBitTargetWeight_nonneg, hC_set,
      Finset.sum_pair (by decide)]
    norm_num [twoBitTargetWeight]
  have hPC : twoBitUniform.real C = 1 / 2 := by
    rw [twoBitUniform, twoBitMeasure_real_set _ twoBitUniformWeight_nonneg, hC_set,
      Finset.sum_pair (by decide)]
    norm_num [twoBitUniformWeight]
  have hQC : twoBitMaxEnt.real C = 1 / 2 := by
    rw [twoBitMaxEnt, twoBitMeasure_real_set _ twoBitMaxEntWeight_nonneg, hC_set,
      Finset.sum_pair (by decide)]
    norm_num [twoBitMaxEntWeight]
  have hRC_ne : twoBitTarget C ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hRC; norm_num at hRC
  have hPC_ne : twoBitUniform C ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hPC; norm_num at hPC
  have hQC_ne : twoBitMaxEnt C ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hQC; norm_num at hQC
  have : IsProbabilityMeasure (twoBitTarget[|C]) := cond_isProbabilityMeasure hRC_ne
  have : IsProbabilityMeasure (twoBitUniform[|C]) := cond_isProbabilityMeasure hPC_ne
  have : IsProbabilityMeasure (twoBitMaxEnt[|C]) := cond_isProbabilityMeasure hQC_ne
  have hcond_real : ∀ (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ] (x : Bool × Bool),
      (μ[|C]).real {x} = if x.1 = false then μ.real {x} / μ.real C else 0 := fun μ _ x ↦ by
    by_cases hx : x.1 = false
    · have hxC : x ∈ C := hx
      simp only [hx, ↓reduceIte, Measure.real, cond_apply hCm,
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxC), ENNReal.toReal_mul,
        ENNReal.toReal_inv, div_eq_inv_mul]
    · have hxC : x ∉ C := hx
      have hinter : C ∩ {x} = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦
        hxC (hy.2 ▸ hy.1)
      simp [hx, Measure.real, cond_apply hCm, hinter]
  have hRP_eq : twoBitTarget[|C] = twoBitUniform[|C] := by
    refine measure_eq_of_real_singleton_eq _ _ fun x ↦ ?_
    rw [hcond_real twoBitTarget x, hcond_real twoBitUniform x, hRC, hPC,
      twoBitTarget_real_singleton, twoBitUniform_real_singleton]
    fin_cases x <;> norm_num
  have hP_pos_all : ∀ x : Bool × Bool, 0 < twoBitUniform.real {x} := fun x ↦ by
    rw [twoBitUniform_real_singleton]; norm_num
  have hQ_pos_all : ∀ x : Bool × Bool, 0 < twoBitMaxEnt.real {x} := fun x ↦ by
    rw [twoBitMaxEnt_real_singleton]; fin_cases x <;> norm_num
  have hQP_fin : klDiv (twoBitMaxEnt[|C]) (twoBitUniform[|C]) ≠ ∞ := by
    have hac : twoBitMaxEnt[|C] ≪ twoBitUniform[|C] :=
      Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
        rw [cond_apply hCm, mul_eq_zero] at hs
        rcases hs with hinv | hPs
        · exact absurd hinv (ENNReal.inv_ne_zero.mpr (measure_ne_top twoBitUniform C))
        · have hCs : C ∩ s = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
            have hPx : twoBitUniform {x} = 0 :=
              measure_mono_null (Set.singleton_subset_iff.mpr hx) hPs
            have hpos := hP_pos_all x
            simp [Measure.real, hPx] at hpos
          rw [cond_apply hCm, hCs, measure_empty, mul_zero]
    exact klDiv_ne_top hac Integrable.of_finite
  have hRQ_fin : klDiv (twoBitTarget[|C]) (twoBitMaxEnt[|C]) ≠ ∞ := by
    have hac : twoBitTarget[|C] ≪ twoBitMaxEnt[|C] :=
      Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
        rw [cond_apply hCm, mul_eq_zero] at hs
        rcases hs with hinv | hQs
        · exact absurd hinv (ENNReal.inv_ne_zero.mpr (measure_ne_top twoBitMaxEnt C))
        · have hCs : C ∩ s = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
            have hQx : twoBitMaxEnt {x} = 0 :=
              measure_mono_null (Set.singleton_subset_iff.mpr hx) hQs
            have hpos := hQ_pos_all x
            simp [Measure.real, hQx] at hpos
          rw [cond_apply hCm, hCs, measure_empty, mul_zero]
    exact klDiv_ne_top hac Integrable.of_finite
  have hQP_val : klDivReal (twoBitMaxEnt[|C]) (twoBitUniform[|C]) =
      binaryKLReal ⟨3 / 4, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ := by
    rw [klDivReal_def, toReal_klDiv_of_measure_eq
      (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
        rw [cond_apply hCm, mul_eq_zero] at hs
        rcases hs with hinv | hPs
        · exact absurd hinv (ENNReal.inv_ne_zero.mpr (measure_ne_top twoBitUniform C))
        · have hCs : C ∩ s = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
            have hPx : twoBitUniform {x} = 0 :=
              measure_mono_null (Set.singleton_subset_iff.mpr hx) hPs
            have hpos := hP_pos_all x
            simp [Measure.real, hPx] at hpos
          rw [cond_apply hCm, hCs, measure_empty, mul_zero]) (by simp),
      integral_fintype (f := llr (twoBitMaxEnt[|C]) (twoBitUniform[|C]))
        (μ := twoBitMaxEnt[|C]) Integrable.of_finite,
      binaryKLReal_of_pos_of_lt_one _ (by norm_num) (by norm_num)]
    dsimp only
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul]
    have h00 : (twoBitUniform[|C]) {(false, false)} ≠ 0 := by
      intro h0
      have hr : (twoBitUniform[|C]).real {(false, false)} = 0 := by simp [Measure.real, h0]
      rw [hcond_real, hPC, twoBitUniform_real_singleton] at hr
      norm_num at hr
    have h01 : (twoBitUniform[|C]) {(false, true)} ≠ 0 := by
      intro h0
      have hr : (twoBitUniform[|C]).real {(false, true)} = 0 := by simp [Measure.real, h0]
      rw [hcond_real, hPC, twoBitUniform_real_singleton] at hr
      norm_num at hr
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ (false, false) h00 (measure_ne_top _ _),
      Measure.llr_eq_log_real_div_real_singleton _ _ (false, true) h01 (measure_ne_top _ _),
      hcond_real twoBitMaxEnt (false, false), hcond_real twoBitMaxEnt (false, true),
      hcond_real twoBitMaxEnt (true, false), hcond_real twoBitMaxEnt (true, true),
      hcond_real twoBitUniform (false, false), hcond_real twoBitUniform (false, true),
      hQC, hPC, twoBitMaxEnt_real_singleton, twoBitMaxEnt_real_singleton,
      twoBitMaxEnt_real_singleton, twoBitMaxEnt_real_singleton,
      twoBitUniform_real_singleton, twoBitUniform_real_singleton]
    norm_num
  have hRQ_val : klDivReal (twoBitTarget[|C]) (twoBitMaxEnt[|C]) =
      binaryKLReal ⟨1 / 2, by norm_num, by norm_num⟩ ⟨3 / 4, by norm_num, by norm_num⟩ := by
    rw [klDivReal_def, toReal_klDiv_of_measure_eq
      (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
        rw [cond_apply hCm, mul_eq_zero] at hs
        rcases hs with hinv | hQs
        · exact absurd hinv (ENNReal.inv_ne_zero.mpr (measure_ne_top twoBitMaxEnt C))
        · have hCs : C ∩ s = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
            have hQx : twoBitMaxEnt {x} = 0 :=
              measure_mono_null (Set.singleton_subset_iff.mpr hx) hQs
            have hpos := hQ_pos_all x
            simp [Measure.real, hQx] at hpos
          rw [cond_apply hCm, hCs, measure_empty, mul_zero]) (by simp),
      integral_fintype (f := llr (twoBitTarget[|C]) (twoBitMaxEnt[|C]))
        (μ := twoBitTarget[|C]) Integrable.of_finite,
      binaryKLReal_of_pos_of_lt_one _ (by norm_num) (by norm_num)]
    dsimp only
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul]
    have h00 : (twoBitMaxEnt[|C]) {(false, false)} ≠ 0 := by
      intro h0
      have hr : (twoBitMaxEnt[|C]).real {(false, false)} = 0 := by simp [Measure.real, h0]
      rw [hcond_real, hQC, twoBitMaxEnt_real_singleton] at hr
      norm_num at hr
    have h01 : (twoBitMaxEnt[|C]) {(false, true)} ≠ 0 := by
      intro h0
      have hr : (twoBitMaxEnt[|C]).real {(false, true)} = 0 := by simp [Measure.real, h0]
      rw [hcond_real, hQC, twoBitMaxEnt_real_singleton] at hr
      norm_num at hr
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ (false, false) h00 (measure_ne_top _ _),
      Measure.llr_eq_log_real_div_real_singleton _ _ (false, true) h01 (measure_ne_top _ _),
      hcond_real twoBitTarget (false, false), hcond_real twoBitTarget (false, true),
      hcond_real twoBitTarget (true, false), hcond_real twoBitTarget (true, true),
      hcond_real twoBitMaxEnt (false, false), hcond_real twoBitMaxEnt (false, true),
      hRC, hQC, twoBitTarget_real_singleton, twoBitTarget_real_singleton,
      twoBitTarget_real_singleton, twoBitTarget_real_singleton,
      twoBitMaxEnt_real_singleton, twoBitMaxEnt_real_singleton]
    norm_num
  exact ⟨hC_mem, hRC, by rw [hRP_eq, klDivReal_self], hQP_val, hRQ_val⟩

/-- Strict asymmetry `d(3/4, 1/2) < d(1/2, 3/4)` (`243 < 256` implies `(3/4) log 3 - log 2 <
(1/2) log(4/3)`), correcting the stated equality `D(R|_C ‖ Q^0|_C) = D(Q^0|_C ‖ P|_C) = d(3/4, 1/2)`
in `multiacc.tex` lines 54 and 70 (Theorem 5.3). -/
theorem twoBit_binaryKLReal_lt :
    binaryKLReal ⟨3 / 4, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ <
      binaryKLReal ⟨1 / 2, by norm_num, by norm_num⟩ ⟨3 / 4, by norm_num, by norm_num⟩ := by
  rw [binaryKLReal_of_pos_of_lt_one _ (by norm_num) (by norm_num),
    binaryKLReal_of_pos_of_lt_one _ (by norm_num) (by norm_num)]
  dsimp only
  have h1 : (3 / 4 : ℝ) / (1 / 2) = 3 / 2 := by norm_num
  have h2 : (1 - (3 / 4 : ℝ)) / (1 - 1 / 2) = 2⁻¹ := by norm_num
  have h3 : (1 / 2 : ℝ) / (3 / 4) = 2 / 3 := by norm_num
  have h4 : (1 - (1 / 2 : ℝ)) / (1 - 3 / 4) = 2 := by norm_num
  rw [h1, h2, h3, h4,
    Real.log_div (by norm_num) (by norm_num),
    Real.log_inv,
    Real.log_div (by norm_num) (by norm_num)]
  have hlog243 : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog243
  push_cast at hlog243
  linarith

/-- **Failure of multi-group attribution under `0`-multiaccuracy** (Theorem 5.3,
`multiacc.tex`, lines 49–76): for any `a : ℝ` and any `b < d(3/4, 1/2)`, `twoBitMaxEnt` (`Q^0`)
does not satisfy `(a, b)` multi-group attribution for `(twoBitUniform, twoBitTarget,
twoBitSubcubes)`. -/
theorem twoBitMaxEnt_not_approx_attribution (a b : ℝ)
    (hb : b < binaryKLReal ⟨3 / 4, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩) :
    ¬ IsApproxMultiGroupAttribution a b twoBitUniform twoBitTarget twoBitMaxEnt
      (twoBitSubcubes : Set (Set (Bool × Bool))) := by
  intro hattr
  obtain ⟨hC_mem, hRC, hRP, hQP, hRQ⟩ := twoBit_cond_klDivReal_values
  have hRC_pos : 0 < twoBitTarget.real {x : Bool × Bool | x.1 = false} := by linarith
  have hpyth :=
    ((isApproxMultiGroupAttribution_iff a b twoBitUniform twoBitTarget twoBitMaxEnt
      (twoBitSubcubes : Set (Set (Bool × Bool)))).mp hattr _ hC_mem).2 hRC_pos |>.2.2
  rw [hRC, hRP, hQP, hRQ, sub_zero] at hpyth
  have hnonneg :
      0 ≤ binaryKLReal ⟨1 / 2, by norm_num, by norm_num⟩ ⟨3 / 4, by norm_num, by norm_num⟩ +
        binaryKLReal ⟨3 / 4, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ :=
    add_nonneg (binaryKLReal_nonneg _ _) (binaryKLReal_nonneg _ _)
  rw [abs_of_nonneg hnonneg] at hpyth
  have hlt := twoBit_binaryKLReal_lt
  have hdiv : b / (1 / 2 : ℝ) = 2 * b := by ring
  linarith

end MultiaccuracyAttributionGap

end Papers.arxiv_2202_13576
