module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck and Carl Wagner,
   "A Further Look at the Bayes Blind Spot", arXiv:2206.02068 (v1),
   https://arxiv.org/abs/2206.02068. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2206_02068.JeffreyConditioning

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Measure-Theoretic Analysis of the Bayes Blind Spot (`arXiv:2206.02068v1`, Section 5)

This module formalizes Section 5 ("A measure-theoretic analysis of $BS(p)$", lines 169–196) of
Mark Shattuck and Carl Wagner, *A Further Look at the Bayes Blind Spot* (`arXiv:2206.02068v1`)
for countably infinite state spaces.

Using an independent sequence $(U_n)_{n \ge 0}$ of $\mathrm{Uniform}[0, 1]$ random variables
under the infinite product measure `stickBreakingBaseMeasure` on $\mathbb{N} \to I$:

1. We define the recursive stick-breaking remainders $R_n(\omega) = \prod_{k < n} (1 - U_k(\omega))$
   and weights $X_n(\omega) = R_n(\omega) U_n(\omega)$, prove the telescoping identity
   $\sum_{n < N} X_n(\omega) + R_N(\omega) = 1$, and establish by Tonelli's theorem that
   $\mathbb{E}[R_N] = 2^{-N}$, so $\sum_{n = 0}^\infty X_n(\omega) = 1$ and $X_n(\omega) > 0$
   for all $n$ almost surely (`ae_hasSum_stickWeight`, `ae_forall_stickWeight_pos`).
2. For any $a < b$ and $c > 0$, conditioning on all coordinates except $U_a$ via `lmarginal` and
   using the atomlessness of Lebesgue measure on $[0, 1]$ yields
   $\mathbb{P}(X_a = c X_b) = 0$ (`stickBreakingBaseMeasure_stickWeight_eq_mul_eq_zero`).
3. Pushing forward along the measurable stick-breaking map into `l1ProbSimplex ℕ` and transferring
   along any enumeration `ℕ ≃ X` yields a Borel probability measure `stickBreakingMeasure` on
   `l1ProbSimplex X` for every countably infinite `X` such that:
   - `stickBreakingMeasure (simplexBlindSpot p) = 1` for every strictly positive prior `p`
     (Theorem 5.1, );
   - `stickBreakingMeasure (simplexBlindSpotFamily P) = 1` for every countable family `P` of
     strictly positive priors (Section 5 Discussion);
   - finitely supported distributions have measure `0`
     (`stickBreakingMeasure_finitelySupported_eq_zero`), and `stickBreakingMeasure` is atomless
     (`NullSingletonClass`).
4. Transporting `stickBreakingMeasure` along `l1ProbSimplexEquivPMF` and
   `l1ProbSimplexEquivMeasure` establishes the corresponding measure-one theorems on `PMF X` and
   `Measure X`.

## Main declarations

- **Stick-breaking process on `ℕ → I`**:
  - `stickBreakingBaseMeasure`, `stickRemainder`, `stickRemainder_zero`,
    `stickRemainder_succ`, `stickRemainder_nonneg`, `stickRemainder_le_one`,
    `stickRemainder_antitone`, `measurable_stickRemainder`, `stickWeight`,
    `stickWeight_def`, `stickWeight_nonneg`, `stickWeight_le_one`,
    `sum_stickWeight_add_stickRemainder`, `measurable_stickWeight`.
  - `lintegral_stickRemainder`, `ae_hasSum_stickWeight`, `ae_forall_stickWeight_pos`,
    `stickBreakingBaseMeasure_stickWeight_eq_mul_eq_zero`.
- **Borel probability measure on `l1ProbSimplex X` and main theorems**:
  - `stickBreakingNatFun`, `measurable_stickBreakingNatFun`, `stickBreakingNatMeasure`,
    `l1ProbSimplexCongr`, `l1ProbSimplexCongr_apply`, `l1ProbSimplexCongr_symm_apply`,
    `natEquivOfCountableInfinite`, `stickBreakingMeasure`,
    `instIsProbabilityMeasureStickBreakingMeasure`,
    `instNullSingletonClassStickBreakingMeasure`,
    `stickBreakingMeasure_finitelySupported_eq_zero`,
    `stickBreakingMeasure_simplexBlindSpot_eq_one`,
    `stickBreakingMeasure_simplexBlindSpotFamily_eq_one`.
- **Transport to `PMF X` and `Measure X`**:
  - `pmfStickBreakingMeasure`, `pmfStickBreakingMeasure_pmfBlindSpot_eq_one`,
    `pmfStickBreakingMeasure_pmfBlindSpotFamily_eq_one`,
    `measureStickBreakingMeasure`, `measureStickBreakingMeasure_bayesBlindSpot_eq_one`,
    `measureStickBreakingMeasure_bayesBlindSpotFamily_eq_one`.

## Source correspondence

- **Stick-breaking random variables and a.s. convergence** (`main.tex`, lines 176–178):
  `stickBreakingBaseMeasure`, `stickRemainder`, `stickWeight`,
  `sum_stickWeight_add_stickRemainder`, `ae_hasSum_stickWeight`,
  `stickBreakingMeasure_finitelySupported_eq_zero`.
- **Conditional zero-probability of ratio collisions $\mathbb{P}(X_a = c X_b) = 0$**
  (`main.tex`, lines 179–186): `stickBreakingBaseMeasure_stickWeight_eq_mul_eq_zero`.
- **Theorem 5.1** (, `main.tex`, lines 173–187):
  `stickBreakingMeasure_simplexBlindSpot_eq_one`,
  `pmfStickBreakingMeasure_pmfBlindSpot_eq_one`,
  `measureStickBreakingMeasure_bayesBlindSpot_eq_one`.
- **Countable prior family extension** (`main.tex`, lines 189–190):
  `stickBreakingMeasure_simplexBlindSpotFamily_eq_one`,
  `pmfStickBreakingMeasure_pmfBlindSpotFamily_eq_one`,
  `measureStickBreakingMeasure_bayesBlindSpotFamily_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Filtration Set TopologicalSpace
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2206_02068

open ProbabilityTheory

/-! ### 1. Stick-Breaking Process on `ℕ → I` -/

section StickBreakingProcess

/-- The canonical infinite product of $\mathrm{Uniform}[0, 1]$ probability measures on `ℕ → I`. -/
def stickBreakingBaseMeasure : Measure (ℕ → I) :=
  Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)

/-- `stickBreakingBaseMeasure` is a probability measure. -/
instance instIsProbabilityMeasureStickBreakingBaseMeasure :
    IsProbabilityMeasure stickBreakingBaseMeasure := by
  unfold stickBreakingBaseMeasure
  infer_instance

/-- The remaining stick length $R_n(\omega) = \prod_{k < n} (1 - \omega_k)$ after $n$ recursive
uniform splits. -/
def stickRemainder (ω : ℕ → I) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (1 - (ω k : ℝ))

/-- Unfolding equation for `stickRemainder`. -/
theorem stickRemainder_def (ω : ℕ → I) (n : ℕ) :
    stickRemainder ω n = ∏ k ∈ Finset.range n, (1 - (ω k : ℝ)) :=
  rfl

@[simp]
theorem stickRemainder_zero (ω : ℕ → I) : stickRemainder ω 0 = 1 := by
  simp [stickRemainder]

@[simp]
theorem stickRemainder_succ (ω : ℕ → I) (n : ℕ) :
    stickRemainder ω (n + 1) = stickRemainder ω n * (1 - (ω n : ℝ)) := by
  simp [stickRemainder, Finset.prod_range_succ]

/-- Every stick remainder $R_n(\omega)$ is nonnegative. -/
theorem stickRemainder_nonneg (ω : ℕ → I) (n : ℕ) : 0 ≤ stickRemainder ω n := by
  refine Finset.prod_nonneg fun k _ ↦ ?_
  linarith [(ω k).2.2]

/-- Every stick remainder $R_n(\omega)$ is at most `1`. -/
theorem stickRemainder_le_one (ω : ℕ → I) (n : ℕ) : stickRemainder ω n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stickRemainder_succ]
    have h1 : 0 ≤ 1 - (ω n : ℝ) := by linarith [(ω n).2.2]
    have h2 : 1 - (ω n : ℝ) ≤ 1 := by linarith [(ω n).2.1]
    nlinarith [stickRemainder_nonneg ω n]

/-- The sequence of stick remainders $n \mapsto R_n(\omega)$ is antitone. -/
theorem stickRemainder_antitone (ω : ℕ → I) : Antitone (stickRemainder ω) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [stickRemainder_succ]
  have h1 : 1 - (ω n : ℝ) ≤ 1 := by linarith [(ω n).2.1]
  nlinarith [stickRemainder_nonneg ω n]

/-- The $n$-th stick remainder $\omega \mapsto R_n(\omega)$ is Borel-measurable. -/
theorem measurable_stickRemainder (n : ℕ) : Measurable (fun ω : ℕ → I ↦ stickRemainder ω n) := by
  unfold stickRemainder
  fun_prop

private lemma measurable_piFinset_eval {s : Finset ℕ} {k : ℕ} (hk : k ∈ s) :
    Measurable[piFinset s] (fun ω : ℕ → I ↦ ω k) :=
  fun _ hS ↦ ⟨(fun f : s → I ↦ f ⟨k, hk⟩) ⁻¹' _, measurable_pi_apply (⟨k, hk⟩ : s) hS, rfl⟩

private lemma measurable_stickRemainder_piFinset (n : ℕ) :
    Measurable[piFinset (Finset.range n)] (fun ω : ℕ → I ↦ stickRemainder ω n) := by
  unfold stickRemainder
  refine Finset.measurable_prod (Finset.range n) fun k hk ↦ ?_
  exact measurable_const.sub (measurable_subtype_coe.comp (measurable_piFinset_eval hk))

private lemma stickRemainder_eq_zero_iff (ω : ℕ → I) (n : ℕ) :
    stickRemainder ω n = 0 ↔ ∃ k < n, (ω k : ℝ) = 1 := by
  simp only [stickRemainder, Finset.prod_eq_zero_iff, Finset.mem_range, sub_eq_zero]
  exact exists_congr fun k ↦ and_congr_right fun _ ↦ eq_comm

/-- The $n$-th stick-breaking weight $X_n(\omega) = R_n(\omega) \omega_n$. -/
def stickWeight (ω : ℕ → I) (n : ℕ) : ℝ :=
  stickRemainder ω n * (ω n : ℝ)

/-- Unfolding equation for `stickWeight`. -/
theorem stickWeight_def (ω : ℕ → I) (n : ℕ) :
    stickWeight ω n = stickRemainder ω n * (ω n : ℝ) :=
  rfl

/-- Every stick-breaking weight $X_n(\omega)$ is nonnegative. -/
theorem stickWeight_nonneg (ω : ℕ → I) (n : ℕ) : 0 ≤ stickWeight ω n :=
  mul_nonneg (stickRemainder_nonneg ω n) (ω n).2.1

/-- Every stick-breaking weight $X_n(\omega)$ is at most `1`. -/
theorem stickWeight_le_one (ω : ℕ → I) (n : ℕ) : stickWeight ω n ≤ 1 := by
  unfold stickWeight
  nlinarith [stickRemainder_nonneg ω n, stickRemainder_le_one ω n, (ω n).2.1, (ω n).2.2]

/-- Telescoping identity: the first $N$ stick-breaking weights plus the $N$-th remainder sum to
`1`. -/
theorem sum_stickWeight_add_stickRemainder (ω : ℕ → I) (N : ℕ) :
    (∑ n ∈ Finset.range N, stickWeight ω n) + stickRemainder ω N = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, stickRemainder_succ, stickWeight_def]
    linarith

/-- The $n$-th stick-breaking weight $\omega \mapsto X_n(\omega)$ is Borel-measurable. -/
theorem measurable_stickWeight (n : ℕ) : Measurable (fun ω : ℕ → I ↦ stickWeight ω n) :=
  (measurable_stickRemainder n).mul (measurable_subtype_coe.comp (measurable_pi_apply n))

private lemma measurable_stickWeight_piFinset {n m : ℕ} (hnm : n < m) :
    Measurable[piFinset (Finset.range m)] (fun ω : ℕ → I ↦ stickWeight ω n) := by
  unfold stickWeight stickRemainder
  refine Measurable.mul ?_ ?_
  · refine Finset.measurable_prod (Finset.range n) fun k hk ↦ ?_
    have hkm : k ∈ Finset.range m :=
      Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans hnm)
    exact measurable_const.sub (measurable_subtype_coe.comp (measurable_piFinset_eval hkm))
  · exact measurable_subtype_coe.comp (measurable_piFinset_eval (Finset.mem_range.mpr hnm))

private lemma lintegral_unitInterval_one_sub :
    ∫⁻ t : I, ENNReal.ofReal (1 - (t : ℝ)) ∂volume = 1 / 2 := by
  have hsymm :
      (∫⁻ t : I, ENNReal.ofReal (1 - (t : ℝ)) ∂volume) =
        ∫⁻ t : I, ENNReal.ofReal (t : ℝ) ∂volume := by
    have hmp := unitInterval.measurePreserving_symm
    conv_rhs => rw [← hmp.map_eq]
    rw [lintegral_map (f := fun t : I ↦ ENNReal.ofReal (t : ℝ))
      (ENNReal.measurable_ofReal.comp measurable_subtype_coe) unitInterval.measurable_symm]
    rfl
  have hsum :
      (∫⁻ t : I, ENNReal.ofReal (1 - (t : ℝ)) ∂volume) +
        (∫⁻ t : I, ENNReal.ofReal (t : ℝ) ∂volume) = 1 := by
    rw [← lintegral_add_left (f := fun t : I ↦ ENNReal.ofReal (1 - (t : ℝ)))
      (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_subtype_coe))]
    have hconst :
        (fun t : I ↦ ENNReal.ofReal (1 - (t : ℝ)) + ENNReal.ofReal (t : ℝ)) = fun _ ↦ 1 := by
      ext t
      rw [← ENNReal.ofReal_add (by linarith [t.2.2]) t.2.1]
      simp
    simp [hconst]
  rw [hsymm, ← two_mul] at hsum
  have hhalf : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [one_div]
    exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hlin : (2 : ℝ≥0∞) * ∫⁻ t : I, ENNReal.ofReal (t : ℝ) ∂volume = (2 : ℝ≥0∞) * (1 / 2) :=
    hsum.trans hhalf.symm
  rw [hsymm]
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp hlin

/-- The expected value of the $N$-th stick remainder under `stickBreakingBaseMeasure` is
$2^{-N}$. -/
theorem lintegral_stickRemainder (N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (stickRemainder ω N) ∂stickBreakingBaseMeasure = (1 / 2 : ℝ≥0∞) ^ N := by
  let ω₀ : ℕ → I := fun _ ↦ 0
  have hmeas (k : ℕ) : Measurable (fun ω : ℕ → I ↦ ENNReal.ofReal (stickRemainder ω k)) :=
    ENNReal.measurable_ofReal.comp (measurable_stickRemainder k)
  have hmarg : ∀ k : ℕ,
      (∫⋯∫⁻_(Finset.range k),
        (fun ω : ℕ → I ↦ ENNReal.ofReal (stickRemainder ω k))
        ∂fun _ : ℕ ↦ (volume : Measure I)) ω₀ = (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.range_add_one, lmarginal_insert' _ (hmeas (k + 1)) Finset.notMem_range_self]
      have hinner :
          (fun ω : ℕ → I ↦
            ∫⁻ t : I, ENNReal.ofReal (stickRemainder (Function.update ω k t) (k + 1)) ∂volume) =
            fun ω : ℕ → I ↦ ENNReal.ofReal (stickRemainder ω k) * (1 / 2) := by
        ext ω
        have hrem : ∀ t : I,
            stickRemainder (Function.update ω k t) (k + 1) =
              stickRemainder ω k * (1 - (t : ℝ)) := by
          intro t
          rw [stickRemainder_succ, Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjk : j ≠ k := ne_of_lt (Finset.mem_range.mp hj)
          simp [Function.update_of_ne hjk]
        simp_rw [hrem, ENNReal.ofReal_mul (stickRemainder_nonneg ω k)]
        rw [lintegral_const_mul (ENNReal.ofReal (stickRemainder ω k))
          (f := fun t : I ↦ ENNReal.ofReal (1 - (t : ℝ)))
          (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_subtype_coe)),
          lintegral_unitInterval_one_sub]
      rw [hinner]
      have hmul :
          (∫⋯∫⁻_(Finset.range k),
            (fun ω : ℕ → I ↦ ENNReal.ofReal (stickRemainder ω k) * (1 / 2))
            ∂fun _ : ℕ ↦ (volume : Measure I)) ω₀ =
          (∫⋯∫⁻_(Finset.range k),
            (fun ω : ℕ → I ↦ ENNReal.ofReal (stickRemainder ω k))
            ∂fun _ : ℕ ↦ (volume : Measure I)) ω₀ * (1 / 2) := by
        simp only [lmarginal]
        exact lintegral_mul_const _ ((hmeas k).comp measurable_updateFinset)
      rw [hmul, ih, pow_succ]
  rw [stickBreakingBaseMeasure,
    lintegral_infinitePi_of_piFinset (μ := fun _ : ℕ ↦ (volume : Measure I))
      (f := fun ω : ℕ → I ↦ ENNReal.ofReal (stickRemainder ω N))
      (ENNReal.measurable_ofReal.comp (measurable_stickRemainder_piFinset N)) ω₀,
    hmarg N]

/-- Almost surely under `stickBreakingBaseMeasure`, the stick-breaking weights sum to `1`. -/
theorem ae_hasSum_stickWeight :
    ∀ᵐ ω ∂stickBreakingBaseMeasure, HasSum (stickWeight ω) 1 := by
  have hm (N : ℕ) :
      AEMeasurable (fun ω : ℕ → I ↦ ENNReal.ofReal (stickRemainder ω N)) stickBreakingBaseMeasure :=
    (ENNReal.measurable_ofReal.comp (measurable_stickRemainder N)).aemeasurable
  have hsum_lint :
      ∫⁻ ω, ∑' N : ℕ, ENNReal.ofReal (stickRemainder ω N) ∂stickBreakingBaseMeasure = 2 := by
    rw [lintegral_tsum (f := fun N (ω : ℕ → I) ↦ ENNReal.ofReal (stickRemainder ω N)) hm]
    simp_rw [lintegral_stickRemainder]
    simp [one_div]
  have hae_lt :
      ∀ᵐ ω ∂stickBreakingBaseMeasure, ∑' N : ℕ, ENNReal.ofReal (stickRemainder ω N) < ⊤ :=
    ae_lt_top (Measurable.tsum fun N ↦
      ENNReal.measurable_ofReal.comp (measurable_stickRemainder N)) (hsum_lint ▸ by norm_num)
  filter_upwards [hae_lt] with ω hω
  have hsummable : Summable (stickRemainder ω) := by
    let g : ℕ → ℝ≥0 := fun N ↦ ⟨stickRemainder ω N, stickRemainder_nonneg ω N⟩
    have hcoe : (fun N : ℕ ↦ ENNReal.ofReal (stickRemainder ω N)) = fun N : ℕ ↦ (g N : ℝ≥0∞) := by
      ext N; exact ENNReal.ofReal_eq_coe_nnreal (stickRemainder_nonneg ω N)
    rw [hcoe] at hω
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne)
  have htendsto : Tendsto (stickRemainder ω) atTop (𝓝 0) := hsummable.tendsto_atTop_zero
  have hpart : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, stickWeight ω n) atTop (𝓝 1) := by
    have h1 : (fun N ↦ ∑ n ∈ Finset.range N, stickWeight ω n) =
        fun N ↦ 1 - stickRemainder ω N := by
      ext N
      linarith [sum_stickWeight_add_stickRemainder ω N]
    rw [h1]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htendsto
  exact hasSum_iff_tendsto_nat_of_nonneg (stickWeight_nonneg ω) 1 |>.mpr hpart

private lemma stickBreakingBaseMeasure_eval_eq_zero (k : ℕ) (t : I) :
    stickBreakingBaseMeasure ((fun ω : ℕ → I ↦ ω k) ⁻¹' ({t} : Set I)) = 0 := by
  have hmp : MeasurePreserving (fun ω : ℕ → I ↦ ω k) stickBreakingBaseMeasure
      (volume : Measure I) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure I)) k
  rw [hmp.measure_preimage (measurableSet_singleton t).nullMeasurableSet]
  exact measure_singleton t

/-- Almost surely under `stickBreakingBaseMeasure`, every stick-breaking weight $X_n(\omega)$ is
strictly positive. -/
theorem ae_forall_stickWeight_pos :
    ∀ᵐ ω ∂stickBreakingBaseMeasure, ∀ n : ℕ, 0 < stickWeight ω n := by
  have hzero : ∀ k : ℕ, ∀ᵐ ω ∂stickBreakingBaseMeasure, (ω k : ℝ) ≠ 0 := by
    intro k
    rw [ae_iff]
    push Not
    have hset : {ω : ℕ → I | (ω k : ℝ) = 0} = (fun ω : ℕ → I ↦ ω k) ⁻¹' ({0} : Set I) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    rw [hset]
    exact stickBreakingBaseMeasure_eval_eq_zero k 0
  have hone : ∀ k : ℕ, ∀ᵐ ω ∂stickBreakingBaseMeasure, (ω k : ℝ) ≠ 1 := by
    intro k
    rw [ae_iff]
    push Not
    have hset : {ω : ℕ → I | (ω k : ℝ) = 1} = (fun ω : ℕ → I ↦ ω k) ⁻¹' ({1} : Set I) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    rw [hset]
    exact stickBreakingBaseMeasure_eval_eq_zero k 1
  filter_upwards [ae_all_iff.mpr hzero, ae_all_iff.mpr hone] with ω h0 h1 n
  unfold stickWeight
  refine mul_pos ?_ ?_
  · refine Finset.prod_pos fun k _ ↦ ?_
    have hle : (ω k : ℝ) ≤ 1 := (ω k).2.2
    have hne : (ω k : ℝ) ≠ 1 := h1 k
    linarith [lt_of_le_of_ne hle hne]
  · exact lt_of_le_of_ne (ω n).2.1 (Ne.symm (h0 n))

private def intermediateTailFactor (ω : ℕ → I) (a b : ℕ) : ℝ :=
  (∏ k ∈ Finset.Ioo a b, (1 - (ω k : ℝ))) * (ω b : ℝ)

private lemma intermediateTailFactor_nonneg (ω : ℕ → I) (a b : ℕ) :
    0 ≤ intermediateTailFactor ω a b := by
  refine mul_nonneg (Finset.prod_nonneg fun k _ ↦ ?_) (ω b).2.1
  linarith [(ω k).2.2]

private lemma stickWeight_eq_remainder_mul_tail {ω : ℕ → I} {a b : ℕ} (hab : a < b) :
    stickWeight ω b =
      stickRemainder ω a * (1 - (ω a : ℝ)) * intermediateTailFactor ω a b := by
  have hsplit : Finset.range b = insert a (Finset.range a ∪ Finset.Ioo a b) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
    omega
  have hnotmem : a ∉ Finset.range a ∪ Finset.Ioo a b := by simp
  have hdisj : Disjoint (Finset.range a) (Finset.Ioo a b) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range] at hk1
    simp only [Finset.mem_Ioo] at hk2
    omega
  unfold stickWeight stickRemainder intermediateTailFactor
  rw [hsplit, Finset.prod_insert hnotmem, Finset.prod_union hdisj]
  ring

private lemma update_stickRemainder_self (ω : ℕ → I) (a : ℕ) (t : I) :
    stickRemainder (Function.update ω a t) a = stickRemainder ω a := by
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hka : k ≠ a := ne_of_lt (Finset.mem_range.mp hk)
  simp [Function.update_of_ne hka]

private lemma update_intermediateTailFactor_of_lt {ω : ℕ → I} {a b : ℕ} (hab : a < b) (t : I) :
    intermediateTailFactor (Function.update ω a t) a b = intermediateTailFactor ω a b := by
  unfold intermediateTailFactor
  congr 1
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hka : k ≠ a := ne_of_gt (Finset.mem_Ioo.mp hk).1
    simp [Function.update_of_ne hka]
  · simp [Function.update_of_ne (ne_of_gt hab)]

/-- For any indices `a < b` and any positive scalar `c > 0`, the ratio-collision event
`{ω | stickWeight ω a = c * stickWeight ω b}` has probability `0` under
`stickBreakingBaseMeasure`. -/
theorem stickBreakingBaseMeasure_stickWeight_eq_mul_eq_zero {a b : ℕ} (hab : a < b)
    {c : ℝ} (hc : 0 < c) :
    stickBreakingBaseMeasure {ω : ℕ → I | stickWeight ω a = c * stickWeight ω b} = 0 := by
  let E₀ : Set (ℕ → I) := {ω | stickRemainder ω a = 0}
  let E₁ : Set (ℕ → I) := {ω | stickRemainder ω a ≠ 0 ∧ stickWeight ω a = c * stickWeight ω b}
  have hsub : {ω : ℕ → I | stickWeight ω a = c * stickWeight ω b} ⊆ E₀ ∪ E₁ := by
    intro ω hω
    by_cases hr : stickRemainder ω a = 0
    · exact Or.inl hr
    · exact Or.inr ⟨hr, hω⟩
  have hE₀ : stickBreakingBaseMeasure E₀ = 0 := by
    have hE₀_eq : E₀ = ⋃ k : Fin a, (fun ω : ℕ → I ↦ ω k.1) ⁻¹' ({1} : Set I) := by
      ext ω
      simp only [E₀, Set.mem_ofPred_eq, stickRemainder_eq_zero_iff, Set.mem_iUnion,
        Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨k, hka, hk1⟩ ↦ ⟨⟨k, hka⟩, Subtype.ext hk1⟩,
        fun ⟨k, hk1⟩ ↦ ⟨k.1, k.2, congrArg Subtype.val hk1⟩⟩
    rw [hE₀_eq, measure_iUnion_null fun k : Fin a ↦ stickBreakingBaseMeasure_eval_eq_zero k.1 1]
  have hE₁_meas_pi : MeasurableSet[piFinset (Finset.range (b + 1))] E₁ := by
    have ha_lt : a < b + 1 := hab.trans (Nat.lt_succ_self b)
    have hb_lt : b < b + 1 := Nat.lt_succ_self b
    have hrem_m :
        Measurable[piFinset (Finset.range (b + 1))] (fun ω : ℕ → I ↦ stickRemainder ω a) :=
      (measurable_stickRemainder_piFinset a).mono
        ((piFinset (X := fun _ : ℕ ↦ I)).mono (Finset.range_mono ha_lt.le)) le_rfl
    have hwa_m := measurable_stickWeight_piFinset ha_lt
    have hwb_m := measurable_stickWeight_piFinset hb_lt
    exact (hrem_m (measurableSet_singleton 0)).compl.inter
      (measurableSet_eq_fun hwa_m (measurable_const.mul hwb_m))
  have hE₁_meas : MeasurableSet E₁ :=
    (piFinset (X := fun _ : ℕ ↦ I)).le (Finset.range (b + 1)) E₁ hE₁_meas_pi
  have hE₁ : stickBreakingBaseMeasure E₁ = 0 := by
    let f : (ℕ → I) → ℝ≥0∞ := E₁.indicator (fun _ ↦ 1)
    have hf_pi : Measurable[piFinset (Finset.range (b + 1))] f :=
      Measurable.indicator (m := piFinset (Finset.range (b + 1)))
        (measurable_const (a := (1 : ℝ≥0∞))) hE₁_meas_pi
    have hf : Measurable f := measurable_const.indicator hE₁_meas
    have ha_mem : a ∈ Finset.range (b + 1) :=
      Finset.mem_range.mpr (hab.trans (Nat.lt_succ_self b))
    let ω₀ : ℕ → I := fun _ ↦ 0
    have hslice : ∀ ω : ℕ → I, ∫⁻ t : I, f (Function.update ω a t) ∂volume = 0 := by
      intro ω
      by_cases hr : stickRemainder ω a = 0
      · have hzero : ∀ t : I, f (Function.update ω a t) = 0 := by
          intro t
          apply Set.indicator_of_notMem
          simp [E₁, update_stickRemainder_self, hr]
        simp [hzero]
      · let w : ℝ := intermediateTailFactor ω a b
        have hw : 0 ≤ w := intermediateTailFactor_nonneg ω a b
        have hden : 0 < 1 + c * w := by positivity
        let r₀ : ℝ := c * w / (1 + c * w)
        have hr₀_mem : r₀ ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨div_nonneg (mul_nonneg hc.le hw) hden.le, ?_⟩
          rw [div_le_one hden]
          linarith
        let t₀ : I := ⟨r₀, hr₀_mem⟩
        have hsub_t : {t : I | Function.update ω a t ∈ E₁} ⊆ {t₀} := by
          intro t ht
          simp only [E₁, Set.mem_ofPred_eq, update_stickRemainder_self] at ht
          have heq := ht.2
          rw [stickWeight_def, Function.update_self, update_stickRemainder_self,
            stickWeight_eq_remainder_mul_tail hab, Function.update_self,
            update_stickRemainder_self, update_intermediateTailFactor_of_lt hab] at heq
          have hlin : (t : ℝ) = c * ((1 - (t : ℝ)) * w) := by
            apply mul_left_cancel₀ hr
            linarith [show stickRemainder ω a * (t : ℝ) =
              stickRemainder ω a * (c * ((1 - (t : ℝ)) * w)) by linarith]
          have htr : (t : ℝ) = r₀ := by
            rw [eq_div_iff hden.ne']
            linarith
          exact Set.mem_singleton_iff.mpr (Subtype.ext htr)
        have hnull : volume {t : I | Function.update ω a t ∈ E₁} = 0 :=
          measure_mono_null hsub_t (measure_singleton t₀)
        have hpre : (fun t : I ↦ f (Function.update ω a t)) =
            {t : I | Function.update ω a t ∈ E₁}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext t; simp [f, Set.indicator]
        have hupd_meas : Measurable (Function.update ω a) := by
          rw [measurable_pi_iff]
          intro k
          by_cases hka : k = a
          · subst hka; simp only [Function.update_self]; exact measurable_id
          · simp [Function.update_of_ne hka, measurable_const]
        have hm_t : MeasurableSet {t : I | Function.update ω a t ∈ E₁} :=
          hE₁_meas.preimage hupd_meas
        rw [hpre, lintegral_indicator_const hm_t 1, one_mul, hnull]
    calc
      stickBreakingBaseMeasure E₁
          = ∫⁻ ω, f ω ∂stickBreakingBaseMeasure := by
            rw [show f = E₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) from rfl,
              lintegral_indicator_const hE₁_meas 1, one_mul]
      _ = (∫⋯∫⁻_(Finset.range (b + 1)), f ∂fun _ : ℕ ↦ (volume : Measure I)) ω₀ :=
            lintegral_infinitePi_of_piFinset (μ := fun _ : ℕ ↦ (volume : Measure I)) hf_pi ω₀
      _ = (∫⋯∫⁻_((Finset.range (b + 1)).erase a),
            (fun ω ↦ ∫⁻ t : I, f (Function.update ω a t) ∂volume)
            ∂fun _ : ℕ ↦ (volume : Measure I)) ω₀ := by
            rw [lmarginal_erase' _ hf ha_mem]
      _ = 0 := by simp [hslice, lmarginal]
  exact measure_mono_null hsub (measure_union_null hE₀ hE₁)

end StickBreakingProcess

/-! ### 2. Pushforward Borel Probability Measure on `l1ProbSimplex X` -/

section SimplexPushforward

/-- Measurable realization map sending `ω : ℕ → I` to the stick-breaking probability distribution
`stickWeight ω` in `l1ProbSimplex ℕ` whenever `HasSum (stickWeight ω) 1`, and to `dirac 0` on the
null exceptional set. -/
def stickBreakingNatFun (ω : ℕ → I) : l1ProbSimplex ℕ := by
  classical
  exact if h : HasSum (stickWeight ω) 1 then
    l1ProbSimplex.mkOfHasSum (stickWeight ω) (stickWeight_nonneg ω) h
  else
    l1ProbSimplex.dirac 0

private lemma stickBreakingNatFun_of_hasSum {ω : ℕ → I} (h : HasSum (stickWeight ω) 1) :
    stickBreakingNatFun ω = l1ProbSimplex.mkOfHasSum (stickWeight ω) (stickWeight_nonneg ω) h := by
  simp [stickBreakingNatFun, h]

private lemma stickBreakingApprox_nonneg (N : ℕ) (ω : ℕ → I) (n : ℕ) :
    0 ≤ (if n < N then stickWeight ω n else if n = N then stickRemainder ω N else 0) := by
  split_ifs
  · exact stickWeight_nonneg ω n
  · exact stickRemainder_nonneg ω N
  · exact le_rfl

private lemma stickBreakingApprox_hasSum (N : ℕ) (ω : ℕ → I) :
    HasSum
      (fun n : ℕ ↦ if n < N then stickWeight ω n else if n = N then stickRemainder ω N else 0)
      1 := by
  have hfin : HasSum
      (fun n : ℕ ↦ if n < N then stickWeight ω n else if n = N then stickRemainder ω N else 0)
      (∑ n ∈ Finset.range (N + 1),
        if n < N then stickWeight ω n else if n = N then stickRemainder ω N else 0) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp only [Finset.mem_range, not_lt] at hn
      have h1 : ¬ n < N := by omega
      have h2 : n ≠ N := by omega
      simp [h1, h2]
  have hsum : (∑ n ∈ Finset.range (N + 1),
      if n < N then stickWeight ω n else if n = N then stickRemainder ω N else 0) = 1 := by
    rw [Finset.sum_range_succ]
    simp only [lt_irrefl N, ↓reduceIte]
    have hpref : (∑ n ∈ Finset.range N,
        if n < N then stickWeight ω n else if n = N then stickRemainder ω N else 0) =
        ∑ n ∈ Finset.range N, stickWeight ω n :=
      Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
    rw [hpref, sum_stickWeight_add_stickRemainder]
  rwa [hsum] at hfin

private def stickBreakingApprox (N : ℕ) (ω : ℕ → I) : l1ProbSimplex ℕ := by
  classical
  exact if _ : HasSum (stickWeight ω) 1 then
    l1ProbSimplex.mkOfHasSum
      (fun n : ℕ ↦ if n < N then stickWeight ω n else if n = N then stickRemainder ω N else 0)
      (stickBreakingApprox_nonneg N ω) (stickBreakingApprox_hasSum N ω)
  else
    l1ProbSimplex.dirac 0

private lemma measurable_stickBreakingApprox (N : ℕ) :
    Measurable (stickBreakingApprox N) := by
  classical
  have hhas : MeasurableSet {ω : ℕ → I | HasSum (stickWeight ω) 1} := by
    have heq : {ω : ℕ → I | HasSum (stickWeight ω) 1} =
        ⋂ m : ℕ, ⋃ K : ℕ, {ω : ℕ → I | stickRemainder ω K < 1 / ((m : ℝ) + 1)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
      have hiff : HasSum (stickWeight ω) 1 ↔ Tendsto (stickRemainder ω) atTop (𝓝 0) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (stickWeight_nonneg ω) 1]
        have hpart : (fun K ↦ ∑ n ∈ Finset.range K, stickWeight ω n) =
            fun K ↦ 1 - stickRemainder ω K := by
          ext K; linarith [sum_stickWeight_add_stickRemainder ω K]
        rw [hpart]
        exact ⟨fun ht ↦ by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht,
          fun ht ↦ by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht⟩
      rw [hiff, Metric.tendsto_atTop]
      constructor
      · intro ht m
        obtain ⟨K, hK⟩ := ht (1 / ((m : ℝ) + 1)) (by positivity)
        refine ⟨K, ?_⟩
        have h0 := hK K le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (stickRemainder_nonneg ω K)] at h0
        exact h0
      · intro hall ε hε
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
        refine ⟨(hall m).choose, fun K hK ↦ ?_⟩
        have hK_lt := (hall m).choose_spec
        have hanti := stickRemainder_antitone ω hK
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (stickRemainder_nonneg ω K)]
        have h1 : 1 / ((m : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have hm' : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
          nlinarith
        linarith
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun K ↦
      (measurable_stickRemainder K) measurableSet_Iio
  let lift : (Fin (N + 1) → I) → (ℕ → I) := fun u k ↦ if hk : k < N + 1 then u ⟨k, hk⟩ else 0
  let g : (Fin (N + 1) → I) → l1ProbSimplex ℕ := fun u ↦
    l1ProbSimplex.mkOfHasSum
      (fun n : ℕ ↦
        if n < N then stickWeight (lift u) n else if n = N then stickRemainder (lift u) N else 0)
      (stickBreakingApprox_nonneg N (lift u)) (stickBreakingApprox_hasSum N (lift u))
  have hlift_cont : Continuous lift := by
    rw [continuous_pi_iff]
    intro k
    by_cases hk : k < N + 1
    · have heq : (fun u : Fin (N + 1) → I ↦ lift u k) = fun u ↦ u ⟨k, hk⟩ := by
        ext u : 1; dsimp [lift]; rw [dite_eq_left hk]
      rw [heq]
      exact continuous_apply (⟨k, hk⟩ : Fin (N + 1))
    · have heq : (fun u : Fin (N + 1) → I ↦ lift u k) = fun _ ↦ 0 := by
        ext u : 1; dsimp [lift]; rw [dite_eq_right hk]
      rw [heq]
      exact continuous_const
  have hg_cont : Continuous g := by
    rw [continuous_induced_rng]
    have hsum_lp :
        ((↑) : l1ProbSimplex ℕ → lp (fun _ : ℕ ↦ ℝ) 1) ∘ g =
          fun u : Fin (N + 1) → I ↦
            ∑ n ∈ Finset.range (N + 1),
              ((if n < N then stickWeight (lift u) n
                else if n = N then stickRemainder (lift u) N else 0) •
                ((l1ProbSimplex.dirac n : l1ProbSimplex ℕ) : lp (fun _ : ℕ ↦ ℝ) 1)) := by
      ext u m
      simp only [Function.comp_apply, g, l1ProbSimplex.mkOfHasSum_apply, lp.coeFn_sum,
        lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, l1ProbSimplex.dirac_apply]
      rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hnm
        simp [Ne.symm hnm]
      · intro hm
        simp only [Finset.mem_range, not_lt] at hm
        simp [show ¬ m < N by omega, show m ≠ N by omega]
    rw [hsum_lp]
    have hrem_cont (k : ℕ) : Continuous (fun u : Fin (N + 1) → I ↦ stickRemainder (lift u) k) := by
      unfold stickRemainder
      fun_prop
    have hwt_cont (k : ℕ) : Continuous (fun u : Fin (N + 1) → I ↦ stickWeight (lift u) k) :=
      (hrem_cont k).mul (continuous_subtype_val.comp ((continuous_apply k).comp hlift_cont))
    have hcoeff_cont (n : ℕ) : Continuous (fun u : Fin (N + 1) → I ↦
        if n < N then stickWeight (lift u) n
        else if n = N then stickRemainder (lift u) N else 0) := by
      by_cases h1 : n < N
      · simp only [h1, ↓reduceIte]; exact hwt_cont n
      · by_cases h2 : n = N
        · subst h2; simp only [lt_irrefl, ↓reduceIte]; exact hrem_cont n
        · simp only [h1, h2, ↓reduceIte]; exact continuous_const
    fun_prop
  let proj : (ℕ → I) → (Fin (N + 1) → I) := fun ω i ↦ ω i.1
  have hproj_meas : Measurable proj := by fun_prop
  have hfn : stickBreakingApprox N =
      Set.piecewise {ω : ℕ → I | HasSum (stickWeight ω) 1}
        (g ∘ proj) (fun _ ↦ l1ProbSimplex.dirac 0) := by
    ext ω m
    by_cases h : HasSum (stickWeight ω) 1
    · have h1 : stickBreakingApprox N ω = l1ProbSimplex.mkOfHasSum
          (fun n : ℕ ↦ if n < N then stickWeight ω n else if n = N then stickRemainder ω N else 0)
          (stickBreakingApprox_nonneg N ω) (stickBreakingApprox_hasSum N ω) := by
        simp [stickBreakingApprox, h]
      rw [h1, Set.piecewise_eq_of_mem _ _ _ h]
      simp only [Function.comp_apply, g, l1ProbSimplex.mkOfHasSum_apply]
      have hlift_eq (k : ℕ) (hk : k < N + 1) : lift (proj ω) k = ω k := by
        dsimp [lift, proj]; rw [ite_eq_left hk]
      split_ifs with h1' h2'
      · simp only [stickWeight, stickRemainder]
        congr 1
        · refine Finset.prod_congr rfl fun k hk ↦ ?_
          rw [hlift_eq k ((Finset.mem_range.mp hk).trans (h1'.trans (Nat.lt_succ_self N)))]
        · rw [hlift_eq m (h1'.trans (Nat.lt_succ_self N))]
      · simp only [stickRemainder]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [hlift_eq k ((Finset.mem_range.mp hk).trans (Nat.lt_succ_self N))]
      · rfl
    · have h1 : stickBreakingApprox N ω = l1ProbSimplex.dirac 0 := by
        simp [stickBreakingApprox, h]
      have hnot : ω ∉ {ω : ℕ → I | HasSum (stickWeight ω) 1} := h
      rw [h1, Set.piecewise_eq_of_notMem _ _ _ hnot]
  rw [hfn]
  exact Measurable.piecewise hhas (hg_cont.measurable.comp hproj_meas) measurable_const

/-- The stick-breaking realization map `stickBreakingNatFun : (ℕ → I) → l1ProbSimplex ℕ` is
Borel-measurable. -/
theorem measurable_stickBreakingNatFun : Measurable stickBreakingNatFun := by
  classical
  have hlim : ∀ ω : ℕ → I,
      Tendsto (fun N ↦ stickBreakingApprox N ω) atTop (𝓝 (stickBreakingNatFun ω)) := by
    intro ω
    by_cases h : HasSum (stickWeight ω) 1
    · rw [Metric.tendsto_atTop]
      have htendsto : Tendsto (stickRemainder ω) atTop (𝓝 0) := by
        have hpart := (hasSum_iff_tendsto_nat_of_nonneg (stickWeight_nonneg ω) 1).mp h
        have heq : (fun K ↦ ∑ n ∈ Finset.range K, stickWeight ω n) =
            fun K ↦ 1 - stickRemainder ω K := by
          ext K; linarith [sum_stickWeight_add_stickRemainder ω K]
        rw [heq] at hpart
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpart
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htendsto) (ε / 3) (by positivity)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hrem_lt : stickRemainder ω N < ε / 3 := by
        have h0 := hN₀ N hN
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (stickRemainder_nonneg ω N)] at h0
        exact h0
      have hdist : dist (stickBreakingApprox N ω) (stickBreakingNatFun ω) ≤
          2 * stickRemainder ω N := by
        rw [l1ProbSimplex.dist_eq_tsum]
        have hterm : ∀ n : ℕ,
            |((stickBreakingApprox N ω : l1ProbSimplex ℕ) : lp (fun _ : ℕ ↦ ℝ) 1) n -
              ((stickBreakingNatFun ω : l1ProbSimplex ℕ) : lp (fun _ : ℕ ↦ ℝ) 1) n| ≤
              (if n = N then stickRemainder ω N else 0) +
                (if N ≤ n then stickWeight ω n else 0) := by
          intro n
          have ha : stickBreakingApprox N ω = l1ProbSimplex.mkOfHasSum
              (fun k : ℕ ↦ if k < N then stickWeight ω k
                else if k = N then stickRemainder ω N else 0)
              (stickBreakingApprox_nonneg N ω) (stickBreakingApprox_hasSum N ω) := by
            simp [stickBreakingApprox, h]
          rw [ha, stickBreakingNatFun_of_hasSum h]
          simp only [l1ProbSimplex.mkOfHasSum_apply]
          by_cases hnlt : n < N
          · simp [hnlt, show n ≠ N by omega, show ¬ N ≤ n by omega]
          · by_cases hneq : n = N
            · subst hneq
              simp only [lt_irrefl, ↓reduceIte, le_rfl]
              have h1 : 0 ≤ stickRemainder ω n := stickRemainder_nonneg ω n
              have h2 : 0 ≤ stickWeight ω n := stickWeight_nonneg ω n
              rcases le_total (stickRemainder ω n) (stickWeight ω n) with hle | hle
              · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
              · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
            · have hgt : N < n := by omega
              simp only [hnlt, ↓reduceIte, hneq, zero_sub, abs_neg,
                abs_of_nonneg (stickWeight_nonneg ω n), le_of_lt hgt]
              linarith
        have hs1 : Summable (fun n : ℕ ↦ if n = N then stickRemainder ω N else 0) :=
          summable_of_ne_finset_zero (s := {N}) fun n hn ↦ by simp at hn; simp [hn]
        have hs2 : Summable (fun n : ℕ ↦ if N ≤ n then stickWeight ω n else 0) :=
          h.summable.of_nonneg_of_le
            (fun n ↦ by split_ifs <;> [exact stickWeight_nonneg ω n; exact le_rfl])
            (fun n ↦ by split_ifs <;> [exact le_rfl; exact stickWeight_nonneg ω n])
        refine (Summable.tsum_le_tsum hterm (l1ProbSimplex.summable_abs_sub _ _)
          (hs1.add hs2)).trans ?_
        rw [Summable.tsum_add hs1 hs2, tsum_ite_eq]
        have htail : (∑' n : ℕ, if N ≤ n then stickWeight ω n else 0) = stickRemainder ω N := by
          have hsplit := h.summable.sum_add_tsum_nat_add N
          rw [h.tsum_eq] at hsplit
          have htail_eq :
              (∑' n : ℕ, if N ≤ n then stickWeight ω n else 0) =
                ∑' k : ℕ, stickWeight ω (k + N) := by
            have hsub : (fun k : ℕ ↦ stickWeight ω (k + N)) =
                (fun n : ℕ ↦ if N ≤ n then stickWeight ω n else 0) ∘ (· + N) := by
              ext k; simp
            rw [hsub]
            refine (Function.Injective.tsum_eq (add_left_injective N) ?_).symm
            intro n hn
            simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
            rcases hn with ⟨hle, _⟩
            exact ⟨n - N, Nat.sub_add_cancel hle⟩
          rw [htail_eq]
          linarith [sum_stickWeight_add_stickRemainder ω N]
        linarith
      linarith
    · have hconst : (fun N : ℕ ↦ stickBreakingApprox N ω) = fun _ ↦ l1ProbSimplex.dirac 0 := by
        ext N; simp [stickBreakingApprox, h]
      have hval : stickBreakingNatFun ω = l1ProbSimplex.dirac 0 := by
        simp [stickBreakingNatFun, h]
      rw [hconst, hval]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable measurable_stickBreakingApprox (tendsto_pi_nhds.mpr hlim)

/-- The $\mathrm{GEM}(1)$ stick-breaking Borel probability measure on `l1ProbSimplex ℕ`. -/
def stickBreakingNatMeasure : Measure (l1ProbSimplex ℕ) :=
  stickBreakingBaseMeasure.map stickBreakingNatFun

/-- `stickBreakingNatMeasure` is a probability measure on `l1ProbSimplex ℕ`. -/
instance instIsProbabilityMeasureStickBreakingNatMeasure :
    IsProbabilityMeasure stickBreakingNatMeasure where
  measure_univ := by
    rw [stickBreakingNatMeasure, Measure.map_apply measurable_stickBreakingNatFun .univ,
      Set.preimage_univ, measure_univ]

/-- Reindexing homeomorphism `l1ProbSimplex X ≃ₜ l1ProbSimplex Y` induced by a bijection `X ≃ Y`. -/
def l1ProbSimplexCongr {X Y : Type*} (e : X ≃ Y) : l1ProbSimplex X ≃ₜ l1ProbSimplex Y where
  toFun s :=
    l1ProbSimplex.mkOfHasSum (fun y ↦ (s : lp (fun _ : X ↦ ℝ) 1) (e.symm y))
      (fun y ↦ l1ProbSimplex.apply_nonneg s (e.symm y))
      ((e.symm.hasSum_iff).mpr (l1ProbSimplex.hasSum s))
  invFun t :=
    l1ProbSimplex.mkOfHasSum (fun x ↦ (t : lp (fun _ : Y ↦ ℝ) 1) (e x))
      (fun x ↦ l1ProbSimplex.apply_nonneg t (e x))
      ((e.hasSum_iff).mpr (l1ProbSimplex.hasSum t))
  left_inv s := by ext x; simp
  right_inv t := by ext y; simp
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro s ε hε
    refine ⟨ε, hε, fun s' hs' ↦ ?_⟩
    have hdist : dist
        (l1ProbSimplex.mkOfHasSum (fun y ↦ (s' : lp (fun _ : X ↦ ℝ) 1) (e.symm y))
          (fun y ↦ l1ProbSimplex.apply_nonneg s' (e.symm y))
          ((e.symm.hasSum_iff).mpr (l1ProbSimplex.hasSum s')))
        (l1ProbSimplex.mkOfHasSum (fun y ↦ (s : lp (fun _ : X ↦ ℝ) 1) (e.symm y))
          (fun y ↦ l1ProbSimplex.apply_nonneg s (e.symm y))
          ((e.symm.hasSum_iff).mpr (l1ProbSimplex.hasSum s))) = dist s' s := by
      rw [l1ProbSimplex.dist_eq_tsum, l1ProbSimplex.dist_eq_tsum]
      simp only [l1ProbSimplex.mkOfHasSum_apply]
      exact e.symm.tsum_eq fun x ↦
        |(s' : lp (fun _ : X ↦ ℝ) 1) x - (s : lp (fun _ : X ↦ ℝ) 1) x|
    rwa [hdist]
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro t ε hε
    refine ⟨ε, hε, fun t' ht' ↦ ?_⟩
    have hdist : dist
        (l1ProbSimplex.mkOfHasSum (fun x ↦ (t' : lp (fun _ : Y ↦ ℝ) 1) (e x))
          (fun x ↦ l1ProbSimplex.apply_nonneg t' (e x))
          ((e.hasSum_iff).mpr (l1ProbSimplex.hasSum t')))
        (l1ProbSimplex.mkOfHasSum (fun x ↦ (t : lp (fun _ : Y ↦ ℝ) 1) (e x))
          (fun x ↦ l1ProbSimplex.apply_nonneg t (e x))
          ((e.hasSum_iff).mpr (l1ProbSimplex.hasSum t))) = dist t' t := by
      rw [l1ProbSimplex.dist_eq_tsum, l1ProbSimplex.dist_eq_tsum]
      simp only [l1ProbSimplex.mkOfHasSum_apply]
      exact e.tsum_eq fun y ↦
        |(t' : lp (fun _ : Y ↦ ℝ) 1) y - (t : lp (fun _ : Y ↦ ℝ) 1) y|
    rwa [hdist]

@[simp]
theorem l1ProbSimplexCongr_apply {X Y : Type*} (e : X ≃ Y) (s : l1ProbSimplex X) (y : Y) :
    ((l1ProbSimplexCongr e s : l1ProbSimplex Y) : lp (fun _ : Y ↦ ℝ) 1) y =
      (s : lp (fun _ : X ↦ ℝ) 1) (e.symm y) :=
  rfl

@[simp]
theorem l1ProbSimplexCongr_symm_apply {X Y : Type*} (e : X ≃ Y) (t : l1ProbSimplex Y) (x : X) :
    (((l1ProbSimplexCongr e).symm t : l1ProbSimplex X) : lp (fun _ : X ↦ ℝ) 1) x =
      (t : lp (fun _ : Y ↦ ℝ) 1) (e x) :=
  rfl

/-- Canonical enumeration `ℕ ≃ X` for any countably infinite type `X`. -/
def natEquivOfCountableInfinite (X : Type*) [Countable X] [Infinite X] : ℕ ≃ X :=
  let _ : Encodable X := Encodable.ofCountable X
  let _ : Denumerable X := Denumerable.ofEncodableOfInfinite X
  (Denumerable.eqv X).symm

/-- The Borel probability measure on `l1ProbSimplex X` for any countably infinite type `X`,
obtained by pushing forward `stickBreakingNatMeasure` along `natEquivOfCountableInfinite X`. -/
def stickBreakingMeasure {X : Type*} [Countable X] [Infinite X] : Measure (l1ProbSimplex X) :=
  stickBreakingNatMeasure.map (l1ProbSimplexCongr (natEquivOfCountableInfinite X))

/-- `stickBreakingMeasure` is a probability measure on `l1ProbSimplex X`. -/
instance instIsProbabilityMeasureStickBreakingMeasure {X : Type*} [Countable X] [Infinite X] :
    IsProbabilityMeasure (stickBreakingMeasure (X := X)) where
  measure_univ := by
    rw [stickBreakingMeasure, Measure.map_apply (Homeomorph.measurable _) .univ,
      Set.preimage_univ, measure_univ]

/-- `stickBreakingMeasure` is atomless (`NullSingletonClass`): every single distribution `{q}` has
measure `0`. -/
instance instNullSingletonClassStickBreakingMeasure {X : Type*} [Countable X] [Infinite X] :
    NullSingletonClass (stickBreakingMeasure (X := X)) := by
  refine ⟨fun q ↦ ?_⟩
  let e : ℕ ≃ X := natEquivOfCountableInfinite X
  let S : Set (l1ProbSimplex X) :=
    (fun s : l1ProbSimplex X ↦ (s : lp (fun _ : X ↦ ℝ) 1) (e 0)) ⁻¹'
      {(q : lp (fun _ : X ↦ ℝ) 1) (e 0)}
  have hS_meas : MeasurableSet S :=
    isClosed_singleton.preimage (l1ProbSimplex.continuous_apply (e 0)) |>.measurableSet
  have hsub : {q} ⊆ S := by
    intro s hs
    simp [S, Set.mem_singleton_iff.mp hs]
  refine measure_mono_null hsub ?_
  unfold stickBreakingMeasure stickBreakingNatMeasure
  rw [Measure.map_map (Homeomorph.measurable _) measurable_stickBreakingNatFun,
    Measure.map_apply ((Homeomorph.measurable _).comp measurable_stickBreakingNatFun) hS_meas]
  have hae : ∀ᵐ ω ∂stickBreakingBaseMeasure,
      ((l1ProbSimplexCongr e (stickBreakingNatFun ω) : l1ProbSimplex X) :
        lp (fun _ : X ↦ ℝ) 1) (e 0) ≠ (q : lp (fun _ : X ↦ ℝ) 1) (e 0) := by
    have h0 : stickBreakingBaseMeasure
        {ω : ℕ → I | (ω 0 : ℝ) = (q : lp (fun _ : X ↦ ℝ) 1) (e 0)} = 0 := by
      by_cases hmem : (q : lp (fun _ : X ↦ ℝ) 1) (e 0) ∈ Set.Icc (0 : ℝ) 1
      · let t₀ : I := ⟨(q : lp (fun _ : X ↦ ℝ) 1) (e 0), hmem⟩
        have hset : {ω : ℕ → I | (ω 0 : ℝ) = (q : lp (fun _ : X ↦ ℝ) 1) (e 0)} =
            (fun ω : ℕ → I ↦ ω 0) ⁻¹' ({t₀} : Set I) := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
          exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
        rw [hset]
        exact stickBreakingBaseMeasure_eval_eq_zero 0 t₀
      · have hemp : {ω : ℕ → I | (ω 0 : ℝ) = (q : lp (fun _ : X ↦ ℝ) 1) (e 0)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro heq
          exact hmem (heq ▸ (ω 0).2)
        simp [hemp]
    have hae0 : ∀ᵐ ω ∂stickBreakingBaseMeasure,
        (ω 0 : ℝ) ≠ (q : lp (fun _ : X ↦ ℝ) 1) (e 0) := by
      rw [ae_iff]; push Not; exact h0
    filter_upwards [ae_hasSum_stickWeight, hae0] with ω hsum hne
    rw [l1ProbSimplexCongr_apply, e.symm_apply_apply, stickBreakingNatFun_of_hasSum hsum,
      l1ProbSimplex.mkOfHasSum_apply, stickWeight, stickRemainder_zero, one_mul]
    exact hne
  have hpre :
      ((l1ProbSimplexCongr (natEquivOfCountableInfinite X)) ∘ stickBreakingNatFun) ⁻¹' S =
        {ω : ℕ → I |
          ¬ ((l1ProbSimplexCongr e (stickBreakingNatFun ω) : l1ProbSimplex X) :
              lp (fun _ : X ↦ ℝ) 1) (e 0) ≠ (q : lp (fun _ : X ↦ ℝ) 1) (e 0)} := by
    ext ω; simp [S, e]
  rw [hpre]
  exact ae_iff.mp hae

/-- The set of finitely supported distributions in `l1ProbSimplex X` has measure `0` under
`stickBreakingMeasure` (`main.tex`, line 177). -/
theorem stickBreakingMeasure_finitelySupported_eq_zero {X : Type*} [Countable X] [Infinite X] :
    stickBreakingMeasure
      {q : l1ProbSimplex X |
        (Function.support fun x ↦ (q : lp (fun _ : X ↦ ℝ) 1) x).Finite} = 0 := by
  let e : ℕ ≃ X := natEquivOfCountableInfinite X
  let S (n : ℕ) : Set (l1ProbSimplex X) :=
    (fun q : l1ProbSimplex X ↦ (q : lp (fun _ : X ↦ ℝ) 1) (e n)) ⁻¹' {0}
  have hsub :
      {q : l1ProbSimplex X |
        (Function.support fun x ↦ (q : lp (fun _ : X ↦ ℝ) 1) x).Finite} ⊆
      ⋃ n : ℕ, S n := by
    intro q hq
    have hinf :
        (Set.univ \ (Function.support fun x ↦ (q : lp (fun _ : X ↦ ℝ) 1) x)).Infinite :=
      Set.infinite_univ.sdiff hq
    obtain ⟨x, hx⟩ := hinf.nonempty
    simp only [Set.mem_sdiff, Set.mem_univ, Function.mem_support, not_not, true_and] at hx
    refine Set.mem_iUnion.mpr ⟨e.symm x, ?_⟩
    simpa [S] using hx
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  have hSn_meas : MeasurableSet (S n) :=
    isClosed_singleton.preimage (l1ProbSimplex.continuous_apply (e n)) |>.measurableSet
  unfold stickBreakingMeasure stickBreakingNatMeasure
  rw [Measure.map_map (Homeomorph.measurable _) measurable_stickBreakingNatFun,
    Measure.map_apply ((Homeomorph.measurable _).comp measurable_stickBreakingNatFun) hSn_meas]
  have hae : ∀ᵐ ω ∂stickBreakingBaseMeasure,
      ((l1ProbSimplexCongr e (stickBreakingNatFun ω) : l1ProbSimplex X) :
        lp (fun _ : X ↦ ℝ) 1) (e n) ≠ 0 := by
    filter_upwards [ae_hasSum_stickWeight, ae_forall_stickWeight_pos] with ω hsum hpos
    rw [l1ProbSimplexCongr_apply, e.symm_apply_apply, stickBreakingNatFun_of_hasSum hsum,
      l1ProbSimplex.mkOfHasSum_apply]
    exact (hpos n).ne'
  have hpre :
      ((l1ProbSimplexCongr (natEquivOfCountableInfinite X)) ∘ stickBreakingNatFun) ⁻¹' S n =
        {ω : ℕ → I |
          ¬ ((l1ProbSimplexCongr e (stickBreakingNatFun ω) : l1ProbSimplex X) :
              lp (fun _ : X ↦ ℝ) 1) (e n) ≠ 0} := by
    ext ω; simp [S, e]
  rw [hpre]
  exact ae_iff.mp hae

private lemma measurableSet_simplexBlindSpot_of_pos {X : Type*} [Countable X]
    {p : l1ProbSimplex X} (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    MeasurableSet (simplexBlindSpot p) := by
  have hcompl : (simplexBlindSpot p)ᶜ =
      ⋃ x : X, ⋃ y : {y : X // x ≠ y},
        {q : l1ProbSimplex X |
          (q : lp (fun _ : X ↦ ℝ) 1) x / (p : lp (fun _ : X ↦ ℝ) 1) x =
          (q : lp (fun _ : X ↦ ℝ) 1) y.1 / (p : lp (fun _ : X ↦ ℝ) 1) y.1} := by
    ext q
    rw [Set.mem_compl_iff, mem_simplexBlindSpot_iff_injective hp, Function.Injective]
    push Not
    simp only [Set.mem_iUnion, Subtype.exists, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨x, y, heq, hne⟩ ↦ ⟨x, y, hne, heq⟩, fun ⟨x, y, hne, heq⟩ ↦ ⟨x, y, heq, hne⟩⟩
  rw [← MeasurableSet.compl_iff, hcompl]
  exact MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun y ↦
    measurableSet_eq_fun ((l1ProbSimplex.measurable_apply x).div_const _)
      ((l1ProbSimplex.measurable_apply y.1).div_const _)

/-- **Theorem 5.1 (, `main.tex`, lines 173–187)**: on any countably infinite
state space `X`, the Bayes blind spot `simplexBlindSpot p` of any strictly positive prior `p` has
probability `1` under `stickBreakingMeasure`. -/
theorem stickBreakingMeasure_simplexBlindSpot_eq_one {X : Type*} [Countable X] [Infinite X]
    {p : l1ProbSimplex X} (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    stickBreakingMeasure (simplexBlindSpot p) = 1 := by
  let e : ℕ ≃ X := natEquivOfCountableInfinite X
  have hmeas_bs : MeasurableSet (simplexBlindSpot p) := measurableSet_simplexBlindSpot_of_pos hp
  rw [← prob_compl_eq_zero_iff hmeas_bs]
  unfold stickBreakingMeasure stickBreakingNatMeasure
  rw [Measure.map_map (Homeomorph.measurable _) measurable_stickBreakingNatFun,
    Measure.map_apply ((Homeomorph.measurable _).comp measurable_stickBreakingNatFun)
      hmeas_bs.compl, Set.preimage_compl]
  have hae : ∀ᵐ ω ∂stickBreakingBaseMeasure,
      l1ProbSimplexCongr e (stickBreakingNatFun ω) ∈ simplexBlindSpot p := by
    have hcoll : ∀ a b : ℕ, a < b →
        ∀ᵐ ω ∂stickBreakingBaseMeasure,
          stickWeight ω a ≠
            ((p : lp (fun _ : X ↦ ℝ) 1) (e a) / (p : lp (fun _ : X ↦ ℝ) 1) (e b)) *
              stickWeight ω b := by
      intro a b hab
      rw [ae_iff]; push Not
      exact stickBreakingBaseMeasure_stickWeight_eq_mul_eq_zero hab (div_pos (hp (e a)) (hp (e b)))
    have hall : ∀ᵐ ω ∂stickBreakingBaseMeasure,
        ∀ a b : ℕ, a < b →
          stickWeight ω a ≠
            ((p : lp (fun _ : X ↦ ℝ) 1) (e a) / (p : lp (fun _ : X ↦ ℝ) 1) (e b)) *
              stickWeight ω b := by
      refine ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ ?_
      by_cases hab : a < b
      · exact (hcoll a b hab).mono fun ω hω _ ↦ hω
      · exact Filter.Eventually.of_forall fun _ hlt ↦ absurd hlt hab
    filter_upwards [ae_hasSum_stickWeight, hall] with ω hsum hneq
    rw [mem_simplexBlindSpot_iff_injective hp]
    intro x y hxy
    dsimp only at hxy
    apply e.symm.injective
    by_contra hne
    have hval (z : X) :
        ((l1ProbSimplexCongr e (stickBreakingNatFun ω) : l1ProbSimplex X) :
          lp (fun _ : X ↦ ℝ) 1) z = stickWeight ω (e.symm z) := by
      rw [l1ProbSimplexCongr_apply, stickBreakingNatFun_of_hasSum hsum,
        l1ProbSimplex.mkOfHasSum_apply]
    rw [hval x, hval y] at hxy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : stickWeight ω (e.symm x) =
          ((p : lp (fun _ : X ↦ ℝ) 1) (e (e.symm x)) /
            (p : lp (fun _ : X ↦ ℝ) 1) (e (e.symm y))) * stickWeight ω (e.symm y) := by
        rw [e.apply_symm_apply, e.apply_symm_apply]
        rw [div_eq_div_iff (hp x).ne' (hp y).ne'] at hxy
        rw [div_mul_eq_mul_div, eq_div_iff (hp y).ne']
        linarith
      exact hneq (e.symm x) (e.symm y) hlt hmul
    · have hmul : stickWeight ω (e.symm y) =
          ((p : lp (fun _ : X ↦ ℝ) 1) (e (e.symm y)) /
            (p : lp (fun _ : X ↦ ℝ) 1) (e (e.symm x))) * stickWeight ω (e.symm x) := by
        rw [e.apply_symm_apply, e.apply_symm_apply]
        rw [div_eq_div_iff (hp x).ne' (hp y).ne'] at hxy
        rw [div_mul_eq_mul_div, eq_div_iff (hp x).ne']
        linarith
      exact hneq (e.symm y) (e.symm x) hgt hmul
  have hpre :
      (((l1ProbSimplexCongr (natEquivOfCountableInfinite X)) ∘ stickBreakingNatFun) ⁻¹'
        simplexBlindSpot p)ᶜ =
        {ω : ℕ → I | ¬ l1ProbSimplexCongr e (stickBreakingNatFun ω) ∈ simplexBlindSpot p} := rfl
  rw [hpre]
  exact ae_iff.mp hae

/-- **Section 5 Discussion (`main.tex`, lines 189–190)**: for any countable family `P` of
strictly positive priors on a countably infinite state space `X`, the joint Bayes blind spot
`simplexBlindSpotFamily P` has probability `1` under `stickBreakingMeasure`. -/
theorem stickBreakingMeasure_simplexBlindSpotFamily_eq_one {X : Type*} [Countable X] [Infinite X]
    {P : Set (l1ProbSimplex X)} (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    stickBreakingMeasure (simplexBlindSpotFamily P) = 1 := by
  have hmeas_fam : MeasurableSet (simplexBlindSpotFamily P) :=
    MeasurableSet.biInter hPct fun p hpP ↦ measurableSet_simplexBlindSpot_of_pos (hpos p hpP)
  rw [← prob_compl_eq_zero_iff hmeas_fam]
  have heq : (simplexBlindSpotFamily P)ᶜ = ⋃ p ∈ P, (simplexBlindSpot p)ᶜ := by
    ext q
    simp only [Set.mem_compl_iff, mem_simplexBlindSpotFamily_iff, Set.mem_iUnion, exists_prop]
    push Not
    rfl
  rw [heq, measure_biUnion_null_iff hPct]
  intro p hpP
  rw [prob_compl_eq_zero_iff (measurableSet_simplexBlindSpot_of_pos (hpos p hpP))]
  exact stickBreakingMeasure_simplexBlindSpot_eq_one (hpos p hpP)

end SimplexPushforward

/-! ### 3. Transport to `PMF X` and `Measure X` -/

section PmfAndMeasureTransport

private lemma measure_map_equiv_image {α β : Type*} [mα : MeasurableSpace α]
    (e : α ≃ β) (μ : Measure α) (S : Set α) (hS : MeasurableSet S) :
    @Measure.map α β mα (MeasurableSpace.map e mα) e μ (e '' S) = μ S := by
  let _ : MeasurableSpace β := MeasurableSpace.map e mα
  have hmeas : Measurable e := fun _ h ↦ h
  have himg : MeasurableSet (e '' S) := by
    change MeasurableSet[mα] (e ⁻¹' (e '' S))
    rwa [e.preimage_image]
  rw [Measure.map_apply hmeas himg, e.preimage_image]

/-- Pushforward of `stickBreakingMeasure` to `PMF X` along `l1ProbSimplexEquivPMF` (endowed with
the pushforward measurable space). -/
def pmfStickBreakingMeasure {X : Type*} [Countable X] [Infinite X] :
    @Measure (PMF X) (MeasurableSpace.map l1ProbSimplexEquivPMF inferInstance) :=
  @Measure.map _ _ inferInstance (MeasurableSpace.map l1ProbSimplexEquivPMF inferInstance)
    l1ProbSimplexEquivPMF stickBreakingMeasure

/-- Under `pmfStickBreakingMeasure`, the `PMF` Bayes blind spot `pmfBlindSpot p` of any strictly
positive prior `p : PMF X` has probability `1`. -/
theorem pmfStickBreakingMeasure_pmfBlindSpot_eq_one {X : Type*} [Countable X] [Infinite X]
    {p : PMF X} (hp : ∀ x : X, p x ≠ 0) :
    pmfStickBreakingMeasure (pmfBlindSpot p) = 1 := by
  have hpos_s : ∀ x : X, 0 < ((l1ProbSimplexEquivPMF.symm p : l1ProbSimplex X) :
      lp (fun _ : X ↦ ℝ) 1) x := by
    intro x
    rw [l1ProbSimplexEquivPMF_symm_apply]
    exact ENNReal.toReal_pos (hp x) (p.apply_ne_top x)
  have himg : l1ProbSimplexEquivPMF '' simplexBlindSpot (l1ProbSimplexEquivPMF.symm p) =
      pmfBlindSpot p := by
    rw [image_l1ProbSimplexEquivPMF_simplexBlindSpot, Equiv.apply_symm_apply]
  rw [← himg, pmfStickBreakingMeasure,
    measure_map_equiv_image l1ProbSimplexEquivPMF stickBreakingMeasure _
      (measurableSet_simplexBlindSpot_of_pos hpos_s)]
  exact stickBreakingMeasure_simplexBlindSpot_eq_one hpos_s

/-- Under `pmfStickBreakingMeasure`, the joint `PMF` Bayes blind spot `pmfBlindSpotFamily P` of
any countable family `P` of strictly positive `PMF`s has probability `1`. -/
theorem pmfStickBreakingMeasure_pmfBlindSpotFamily_eq_one {X : Type*} [Countable X] [Infinite X]
    {P : Set (PMF X)} (hPct : P.Countable) (hpos : ∀ p ∈ P, ∀ x : X, p x ≠ 0) :
    pmfStickBreakingMeasure (pmfBlindSpotFamily P) = 1 := by
  let PS : Set (l1ProbSimplex X) := l1ProbSimplexEquivPMF.symm '' P
  have hPSct : PS.Countable := hPct.image _
  have hPSpos : ∀ s ∈ PS, ∀ x : X, 0 < (s : lp (fun _ : X ↦ ℝ) 1) x := by
    rintro _ ⟨p, hpP, rfl⟩ x
    rw [l1ProbSimplexEquivPMF_symm_apply]
    exact ENNReal.toReal_pos (hpos p hpP x) (p.apply_ne_top x)
  have hpre : l1ProbSimplexEquivPMF ⁻¹' pmfBlindSpotFamily P = simplexBlindSpotFamily PS := by
    have himgP : l1ProbSimplexEquivPMF '' PS = P := by
      ext p
      simp only [PS, Set.mem_image]
      exact ⟨by rintro ⟨s, ⟨p', hp', rfl⟩, rfl⟩; simpa using hp',
        fun hp ↦ ⟨l1ProbSimplexEquivPMF.symm p, ⟨p, hp, rfl⟩, Equiv.apply_symm_apply _ _⟩⟩
    rw [← himgP]
    exact preimage_l1ProbSimplexEquivPMF_pmfBlindSpotFamily PS
  have himg : l1ProbSimplexEquivPMF '' simplexBlindSpotFamily PS = pmfBlindSpotFamily P := by
    rw [← hpre, Equiv.image_preimage]
  have hmeas_PS : MeasurableSet (simplexBlindSpotFamily PS) :=
    MeasurableSet.biInter hPSct fun s hsPS ↦ measurableSet_simplexBlindSpot_of_pos (hPSpos s hsPS)
  rw [← himg, pmfStickBreakingMeasure,
    measure_map_equiv_image l1ProbSimplexEquivPMF stickBreakingMeasure _ hmeas_PS]
  exact stickBreakingMeasure_simplexBlindSpotFamily_eq_one hPSct hPSpos

/-- Pushforward of `stickBreakingMeasure` to `{q : Measure X // IsProbabilityMeasure q}` along
`l1ProbSimplexEquivMeasure`. -/
def measureStickBreakingMeasure {X : Type*} [Countable X] [Infinite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] :
    @Measure {q : Measure X // IsProbabilityMeasure q}
      (MeasurableSpace.map l1ProbSimplexEquivMeasure inferInstance) :=
  @Measure.map _ _ inferInstance (MeasurableSpace.map l1ProbSimplexEquivMeasure inferInstance)
    l1ProbSimplexEquivMeasure stickBreakingMeasure

/-- Under `measureStickBreakingMeasure`, the Bayes blind spot `bayesBlindSpot p` of any strictly
coherent prior `p : Measure X` has probability `1`. -/
theorem measureStickBreakingMeasure_bayesBlindSpot_eq_one {X : Type*} [Countable X] [Infinite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {p : Measure X}
    (hp : IsStrictlyCoherent p) :
    measureStickBreakingMeasure (Subtype.val ⁻¹' bayesBlindSpot p) = 1 := by
  have : IsProbabilityMeasure p := hp.isProbabilityMeasure
  let pS : l1ProbSimplex X := l1ProbSimplexEquivMeasure.symm ⟨p, inferInstance⟩
  have hpS_val : (l1ProbSimplexEquivMeasure pS).1 = p := by simp [pS]
  have hpS_pos : ∀ x : X, 0 < (pS : lp (fun _ : X ↦ ℝ) 1) x := by
    rw [← isStrictlyCoherent_l1ProbSimplexEquivMeasure_iff, hpS_val]
    exact hp
  have hpre : l1ProbSimplexEquivMeasure ⁻¹' (Subtype.val ⁻¹' bayesBlindSpot p) =
      simplexBlindSpot pS := by
    ext q
    simp [mem_simplexBlindSpot_iff_mem_bayesBlindSpot, hpS_val]
  have himg : l1ProbSimplexEquivMeasure '' simplexBlindSpot pS =
      Subtype.val ⁻¹' bayesBlindSpot p := by
    rw [← hpre, Equiv.image_preimage]
  rw [← himg, measureStickBreakingMeasure,
    measure_map_equiv_image l1ProbSimplexEquivMeasure stickBreakingMeasure _
      (measurableSet_simplexBlindSpot_of_pos hpS_pos)]
  exact stickBreakingMeasure_simplexBlindSpot_eq_one hpS_pos

/-- Under `measureStickBreakingMeasure`, the joint Bayes blind spot `bayesBlindSpotFamily P` of
any countable family `P` of strictly coherent priors has probability `1`. -/
theorem measureStickBreakingMeasure_bayesBlindSpotFamily_eq_one {X : Type*} [Countable X]
    [Infinite X] [MeasurableSpace X] [MeasurableSingletonClass X] {P : Set (Measure X)}
    (hPct : P.Countable) (hcoh : ∀ p ∈ P, IsStrictlyCoherent p) :
    measureStickBreakingMeasure (Subtype.val ⁻¹' bayesBlindSpotFamily P) = 1 := by
  let PS : Set (l1ProbSimplex X) :=
    {s : l1ProbSimplex X | (l1ProbSimplexEquivMeasure s).1 ∈ P}
  have hPSct : PS.Countable := by
    have himg : (fun p : {q : Measure X // IsProbabilityMeasure q} ↦
        l1ProbSimplexEquivMeasure.symm p) '' (Subtype.val ⁻¹' P) = PS := by
      ext s
      simp only [Set.mem_image, Set.mem_preimage, PS]
      constructor
      · rintro ⟨q, hqP, rfl⟩
        simpa using hqP
      · intro hs
        exact ⟨l1ProbSimplexEquivMeasure s, hs, Equiv.symm_apply_apply _ _⟩
    rw [← himg]
    exact (hPct.preimage Subtype.val_injective).image _
  have hPSpos : ∀ s ∈ PS, ∀ x : X, 0 < (s : lp (fun _ : X ↦ ℝ) 1) x := by
    intro s hs x
    exact (isStrictlyCoherent_l1ProbSimplexEquivMeasure_iff (p := s)).mp (hcoh _ hs) x
  have hpre : l1ProbSimplexEquivMeasure ⁻¹' (Subtype.val ⁻¹' bayesBlindSpotFamily P) =
      simplexBlindSpotFamily PS := by
    ext q
    simp only [Set.mem_preimage, mem_bayesBlindSpotFamily_iff, mem_simplexBlindSpotFamily_iff,
      mem_simplexBlindSpot_iff_mem_bayesBlindSpot, PS, Set.mem_ofPred_eq]
    constructor
    · intro hall s hsP
      exact hall _ hsP
    · intro hall p hpP
      have : IsProbabilityMeasure p := (hcoh p hpP).isProbabilityMeasure
      let s : l1ProbSimplex X := l1ProbSimplexEquivMeasure.symm ⟨p, inferInstance⟩
      have hs_val : (l1ProbSimplexEquivMeasure s).1 = p := by simp [s]
      simpa [hs_val] using hall s (by simp [hs_val, hpP])
  have himg : l1ProbSimplexEquivMeasure '' simplexBlindSpotFamily PS =
      Subtype.val ⁻¹' bayesBlindSpotFamily P := by
    rw [← hpre, Equiv.image_preimage]
  have hmeas_PS : MeasurableSet (simplexBlindSpotFamily PS) :=
    MeasurableSet.biInter hPSct fun s hsPS ↦ measurableSet_simplexBlindSpot_of_pos (hPSpos s hsPS)
  rw [← himg, measureStickBreakingMeasure,
    measure_map_equiv_image l1ProbSimplexEquivMeasure stickBreakingMeasure _ hmeas_PS]
  exact stickBreakingMeasure_simplexBlindSpotFamily_eq_one hPSct hPSpos

end PmfAndMeasureTransport

end Papers.arxiv_2206_02068

end
