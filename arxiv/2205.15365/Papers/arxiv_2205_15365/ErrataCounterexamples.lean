module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Paštéka, "Metrics on N and the
   distribution of sequences", arXiv:2205.15365, https://arxiv.org/abs/2205.15365. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Additive.AbstractDensity
public import PaperLib.NumberTheory.Discrepancy.Sequence
public import Papers.arxiv_2205_15365.AsymptoticDensity
public import Papers.arxiv_2205_15365.Distribution
public import Papers.arxiv_2205_15365.IndepNaturalMetric
public import Papers.arxiv_2205_15365.LawsOfLargeNumbers
public import Papers.arxiv_2205_15365.MetricConstructions
public import Papers.arxiv_2205_15365.NaturalMetric

import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
import PaperLib.NumberTheory.Equidistribution.Polynomial
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Canonical Density Bridge, Halton Sequence Witness, and Source-Errata Counterexamples

Canonical carrier bridge for upper asymptotic density, intended-domain Halton sequence witness for
statistical independence and joint distribution on `[0, 1]`, and explicit genuine-carrier
counterexamples for all compiled-source discrepancies in Milan Paštéka,
*Metrics on $\mathbb{N}$ and the distribution of sequences* (`arXiv:2205.15365v1`), proved under
standard Lean axioms.

## Main declarations

- Canonical carrier bridge: `upperAsymptoticDensity_eq_pnatUpperNaturalDensity`,
  `asymptoticDensity_eq_pnatUpperNaturalDensity`.
- Intended-domain Halton sequence witness (`Section 7` hypotheses): `haltonCoord`,
  `haltonCoord_def`, `haltonCoord_apply`, `haltonCoord_mem_Icc`, `injective_radicalInverse`,
  `injective_haltonCoord`, `hasJointAsymptoticDistFun_haltonCoord`,
  `isUniformlyDistributedModOne_haltonCoord`, `isNaturallyContinuous_haltonCoord`,
  `areStatisticallyIndependent_haltonCoord`, `isJointlyNaturallyContinuousFamily_haltonCoord`,
  `exists_isNaturalMeasure_haltonIndepMetric`, `haltonCoord_section7_witness`.
- Source-errata counterexamples on genuine carriers:
  - `counterexample_asdf_nonneg_preimage` (`main.tex` Section 2, Eq. `\ref{asdf}`, lines 208–212):
    a sequence in `[-1, 0]` having a continuous monotone asymptotic distribution function on
    `[-1, 0]` whose `[0, x)` preimages are empty of density `0` for all `x`.
  - `counterexample_sum_continuous_adf_without_indep` (`main.tex` Section 2, Point 5,
    lines 280–282): two `[0, 1]`-valued sequences with continuous asymptotic distribution
    functions whose sum `v₀ + v₁ = 1` has no continuous asymptotic distribution function.
  - `counterexample_regIntercept_swapped`, `counterexample_dispersion_sub_reg_unsquared`, and
    `counterexample_corrCoeff_eq_one_const` (`main.tex` Section 4, lines 724–733): explicit
    residue-class indicator witnesses uniformly continuous with respect to `polyadicMetric`
    refuting the swapped intercept `b = E(v) - a E(u)`, the unsquared `(1 - ρ(u, v)) D^2(u)`
    residual dispersion formula, and Point 25 without non-constancy.
  - `counterexample_jointlyNaturallyContinuous_without_indep` (`main.tex` Section 7,
    Point `\ref{naturalmetric1}`, lines 956–960): a countable family of pairwise distinct,
    injective, `[0, 1]`-valued, individually naturally continuous sequences with continuous
    strictly increasing asymptotic distribution function on `[0, 1]` that is not jointly naturally
    continuous.

## Source correspondence and errata

All counterexamples correspond directly to compiled discrepancies in
`main.tex` (`arXiv:2205.15365v1`), lines 208–212, 280–282,
724–733, and 956–960; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2205_15365

/-! ### 1. Canonical Carrier Bridge to `PNat.upperNaturalDensity` -/

private lemma cesaroAvg_indicator_eq_card_Icc_div (A : Set ℕ+) (N : ℕ) :
    cesaroAvg (A.indicator (fun _ ↦ (1 : ℝ))) N =
      ((@Finset.filter ℕ (· ∈ (PNat.val : ℕ+ → ℕ) '' A)
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)).card : ℝ) / (N : ℝ) := by
  classical
  rw [cesaroAvg_def, inv_mul_eq_div]
  congr 1
  have hsum : (∑ k ∈ Finset.range N, A.indicator (fun _ ↦ (1 : ℝ)) ⟨k + 1, Nat.succ_pos k⟩) =
      (((Finset.range N).filter fun k ↦ (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ∈ A).card : ℝ) := by
    have h1 : ∀ k : ℕ, A.indicator (fun _ ↦ (1 : ℝ)) ⟨k + 1, Nat.succ_pos k⟩ =
        if (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ∈ A then (1 : ℝ) else 0 := fun k ↦ by
      split_ifs with hk
      · exact Set.indicator_of_mem hk _
      · exact Set.indicator_of_notMem hk _
    simp_rw [h1, Finset.sum_boole]
  rw [hsum]; congr 1
  convert Finset.card_bij
    (s := (Finset.range N).filter fun k ↦ (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ∈ A)
    (t := (Finset.Icc 1 N).filter (· ∈ (PNat.val : ℕ+ → ℕ) '' A))
    (fun k _ ↦ k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      ⟨⟨k + 1, Nat.succ_pos k⟩, hk.2, rfl⟩⟩
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hmN⟩, a, haA, rfl⟩
    refine ⟨(a : ℕ) - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    have ha_eq : (⟨(a : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = a := PNat.eq (Nat.sub_add_cancel hm1)
    rwa [ha_eq]

/-- Bridge identifying `upperAsymptoticDensity` on `Set ℕ+` with the canonical
`PNat.upperNaturalDensity` carrier. -/
theorem upperAsymptoticDensity_eq_pnatUpperNaturalDensity (A : Set ℕ+) :
    upperAsymptoticDensity A = PNat.upperNaturalDensity A := by
  classical
  rw [PNat.upperNaturalDensity_def, Dynamics.upperNaturalDensity_def]
  change limsup (fun N ↦ cesaroAvg (A.indicator (fun _ ↦ (1 : ℝ))) N) atTop = _
  congr 1; ext N
  rw [cesaroAvg_indicator_eq_card_Icc_div, Dynamics.prefixCardIcc_eq_card_filter]

/-- Bridge identifying `asymptoticDensity` on `Set ℕ+` with `PNat.upperNaturalDensity`. -/
theorem asymptoticDensity_eq_pnatUpperNaturalDensity (A : Set ℕ+) :
    asymptoticDensity A = PNat.upperNaturalDensity A :=
  (asymptoticDensity_def A).trans (upperAsymptoticDensity_eq_pnatUpperNaturalDensity A)

/-! ### 2. Intended-Domain Halton Sequence Witness -/

/-- The `i`-th prime-base radical-inverse coordinate sequence on `ℕ+`, defined by
`haltonCoord i n = radicalInverse (p_i) n` where `p_i` is the `i`-th prime. -/
def haltonCoord (i : ℕ) (n : ℕ+) : ℝ :=
  NumberTheory.Discrepancy.radicalInverse (Nat.nth Nat.Prime i) (n : ℕ)

/-- Unapplied definitional equation for `haltonCoord`. -/
theorem haltonCoord_def (i : ℕ) :
    haltonCoord i =
      fun n : ℕ+ ↦ NumberTheory.Discrepancy.radicalInverse (Nat.nth Nat.Prime i) (n : ℕ) := by
  ext n; rw [haltonCoord]

/-- Evaluation formula for `haltonCoord`. -/
@[simp]
lemma haltonCoord_apply (i : ℕ) (n : ℕ+) :
    haltonCoord i n = NumberTheory.Discrepancy.radicalInverse (Nat.nth Nat.Prime i) (n : ℕ) := by
  rw [haltonCoord]

/-- Every value of `haltonCoord i` lies in `[0, 1]`. -/
theorem haltonCoord_mem_Icc (i : ℕ) (n : ℕ+) : haltonCoord i n ∈ Set.Icc 0 1 := by
  rw [haltonCoord_apply]
  have h := NumberTheory.Discrepancy.radicalInverse_mem_Ico (Nat.nth Nat.Prime i) (n : ℕ)
  exact ⟨h.1, h.2.le⟩

private lemma radicalInverse_eq_zero_iff {b : ℕ} (hb : 1 < b) (n : ℕ) :
    NumberTheory.Discrepancy.radicalInverse b n = 0 ↔ n = 0 := by
  constructor
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro h0
      rcases eq_or_ne n 0 with rfl | hn
      · rfl
      · rw [NumberTheory.Discrepancy.radicalInverse_rec hb n] at h0
        have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
        have hnum : ((n % b : ℕ) : ℝ) + NumberTheory.Discrepancy.radicalInverse b (n / b) = 0 :=
          (div_eq_zero_iff.mp h0).resolve_right hbR.ne'
        have hrem_nn : (0 : ℝ) ≤ ((n % b : ℕ) : ℝ) := Nat.cast_nonneg _
        have hrec_nn := NumberTheory.Discrepancy.radicalInverse_nonneg b (n / b)
        have hrem0 : n % b = 0 := by exact_mod_cast (by linarith : ((n % b : ℕ) : ℝ) = 0)
        have hdiv0 : n / b = 0 :=
          ih (n / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hb) (by linarith)
        have hdm := Nat.div_add_mod n b
        rw [hdiv0, hrem0, mul_zero, zero_add] at hdm
        exact absurd hdm.symm hn
  · rintro rfl; exact NumberTheory.Discrepancy.radicalInverse_zero b

/-- For every base `b > 1`, the van der Corput radical inverse `radicalInverse b : ℕ → ℝ` is
injective. -/
theorem injective_radicalInverse {b : ℕ} (hb : 1 < b) :
    Function.Injective (NumberTheory.Discrepancy.radicalInverse b) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n hmn
    rcases eq_or_ne m 0 with rfl | hm
    · rw [NumberTheory.Discrepancy.radicalInverse_zero] at hmn
      exact ((radicalInverse_eq_zero_iff hb n).mp hmn.symm).symm
    · have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hmul : ((m % b : ℕ) : ℝ) + NumberTheory.Discrepancy.radicalInverse b (m / b) =
          ((n % b : ℕ) : ℝ) + NumberTheory.Discrepancy.radicalInverse b (n / b) := by
        have h1 := NumberTheory.Discrepancy.radicalInverse_rec hb m
        have h2 := NumberTheory.Discrepancy.radicalInverse_rec hb n
        exact (div_left_inj₀ hbR.ne').mp (h1.symm.trans (hmn.trans h2))
      have hfl (k : ℕ) :
          ⌊((k % b : ℕ) : ℝ) + NumberTheory.Discrepancy.radicalInverse b (k / b)⌋ =
            ((k % b : ℕ) : ℤ) := by
        have hcast : (((k % b : ℕ) : ℤ) : ℝ) = ((k % b : ℕ) : ℝ) := Int.cast_natCast _
        exact Int.floor_eq_iff.mpr
          ⟨by rw [hcast]; linarith [NumberTheory.Discrepancy.radicalInverse_nonneg b (k / b)],
            by rw [hcast]; linarith [NumberTheory.Discrepancy.radicalInverse_lt_one b (k / b)]⟩
      have hmod : m % b = n % b := by
        have hfl_eq := congrArg Int.floor hmul
        rw [hfl m, hfl n] at hfl_eq
        exact Int.ofNat.inj hfl_eq
      have hrec_eq : NumberTheory.Discrepancy.radicalInverse b (m / b) =
          NumberTheory.Discrepancy.radicalInverse b (n / b) := by
        rw [hmod] at hmul; linarith
      have hdiv : m / b = n / b :=
        ih (m / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) hb) hrec_eq
      rw [← Nat.div_add_mod m b, ← Nat.div_add_mod n b, hdiv, hmod]

/-- Each coordinate sequence `haltonCoord i` is injective on `ℕ+`. -/
theorem injective_haltonCoord (i : ℕ) : Function.Injective (haltonCoord i) := by
  have hp : Nat.Prime (Nat.nth Nat.Prime i) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  intro a b hab
  rw [haltonCoord_apply, haltonCoord_apply] at hab
  exact PNat.coe_injective (injective_radicalInverse hp.one_lt hab)

/-- The first `m` Halton coordinate sequences have joint asymptotic distribution function equal to
the uniform product `x ↦ ∏ j, max 0 (min (x j) 1)` on `[0, 1]^m`. -/
theorem hasJointAsymptoticDistFun_haltonCoord (m : ℕ) :
    HasJointAsymptoticDistFun (fun j : Fin m ↦ haltonCoord j.1)
      (fun x ↦ ∏ j : Fin m, max 0 (min (x j) 1)) := by
  refine ⟨fun j ↦ ⟨⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ (haltonCoord_mem_Icc j.1 n).1⟩,
    ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ (haltonCoord_mem_Icc j.1 n).2⟩⟩, fun x ↦ ?_⟩
  let t : Fin m → ℝ := fun j ↦ max 0 (min (x j) 1)
  have ht0 : ∀ j, 0 ≤ t j := fun j ↦ le_max_left 0 _
  have ht1 : ∀ j, t j ≤ 1 := fun j ↦ max_le zero_le_one (min_le_right _ 1)
  have hud := NumberTheory.Discrepancy.isUniformlyDistributedCube_haltonSeq m
  rw [NumberTheory.Discrepancy.isUniformlyDistributedCube_def] at hud
  have htend := hud 0 ⟨le_rfl, fun _ ↦ zero_le_one⟩ t ⟨ht0, ht1⟩ ht0
  rw [NumberTheory.Discrepancy.volume_real_axisBox_zero ht0] at htend
  apply mem_asymptoticDensitySystem_and_eq_of_tendsto
  refine htend.congr' (Eventually.of_forall fun N ↦ ?_)
  classical
  let S : Set ℕ+ := ⋂ j : Fin m, (haltonCoord j.1) ⁻¹' Set.Iio (x j)
  have hmem_iff : ∀ n : ℕ+, n ∈ S ↔
      NumberTheory.Discrepancy.haltonSeq m (n : ℕ) ∈ NumberTheory.Discrepancy.axisBox 0 t := by
    intro n
    rw [NumberTheory.Discrepancy.mem_axisBox]
    simp only [S, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Set.mem_Ico, Pi.zero_apply,
      haltonCoord_apply, NumberTheory.Discrepancy.haltonSeq_apply, t]
    refine forall_congr' fun j ↦ ?_
    have hr := NumberTheory.Discrepancy.radicalInverse_mem_Ico (Nat.nth Nat.Prime j.1) (n : ℕ)
    refine ⟨fun hlt ↦ ⟨hr.1, lt_max_of_lt_right (lt_min hlt hr.2)⟩, fun ⟨_, hlt⟩ ↦ ?_⟩
    rcases lt_max_iff.mp hlt with hneg | hmin
    · linarith [hr.1]
    · exact (lt_min_iff.mp hmin).1
  dsimp only
  rw [cesaroAvg_indicator_eq_card_Icc_div]
  congr 3; ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun hn ↦ ⟨fun h2 ↦ ⟨⟨n, by omega⟩, (hmem_iff ⟨n, by omega⟩).mpr h2, rfl⟩,
    by rintro ⟨a, haS, rfl⟩; exact (hmem_iff a).mp haS⟩

/-- Every coordinate `haltonCoord i` is uniformly distributed modulo `1`. -/
theorem isUniformlyDistributedModOne_haltonCoord (i : ℕ) :
    IsUniformlyDistributedModOne (haltonCoord i) := by
  refine ⟨haltonCoord_mem_Icc i, ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ (haltonCoord_mem_Icc i n).1⟩,
    ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ (haltonCoord_mem_Icc i n).2⟩, fun x ↦ ?_⟩
  let i₀ : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  let y : Fin (i + 1) → ℝ := Function.update (fun _ ↦ (2 : ℝ)) i₀ x
  have hj := (hasJointAsymptoticDistFun_haltonCoord (i + 1)).2 y
  have hset : (⋂ j : Fin (i + 1), (haltonCoord j.1) ⁻¹' Set.Iio (y j)) =
      (haltonCoord i) ⁻¹' Set.Iio x := by
    ext n; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, y]
    refine ⟨fun h ↦ by simpa [i₀] using h i₀, fun hx j ↦ ?_⟩
    by_cases hji : j = i₀
    · subst hji; simpa [i₀] using hx
    · simp only [Function.update_of_ne hji]
      exact (haltonCoord_mem_Icc j.1 n).2.trans_lt (by norm_num)
  have hprod : (∏ j : Fin (i + 1), max 0 (min (y j) 1)) = max 0 (min x 1) := by
    rw [Finset.prod_eq_single i₀]
    · simp [y]
    · intro j _ hji; simp [y, hji]
    · simp
  dsimp only at hj ⊢
  rwa [hset, hprod] at hj

/-- Every coordinate `haltonCoord i` is naturally continuous. -/
theorem isNaturallyContinuous_haltonCoord (i : ℕ) :
    IsNaturallyContinuous (haltonCoord i) :=
  isNaturallyContinuous_of_hasWeakAsymptoticDistFun_strictMonoOn_of_inj
    (injective_haltonCoord i) (haltonCoord_mem_Icc i)
    (isUniformlyDistributedModOne_haltonCoord i).2.hasWeakAsymptoticDistFun
    strictMonoOn_clamp01

/-- For every `m : ℕ`, the first `m` Halton coordinate sequences are statistically independent. -/
theorem areStatisticallyIndependent_haltonCoord (m : ℕ) :
    AreStatisticallyIndependent (fun j : Fin m ↦ haltonCoord j.1) :=
  (areStatisticallyIndependent_iff_joint_eq_prod (zero_lt_one' ℝ)
    (fun j n ↦ haltonCoord_mem_Icc j.1 n)
    (hasJointAsymptoticDistFun_haltonCoord m)
    (fun j ↦ (isUniformlyDistributedModOne_haltonCoord j.1).2)
    (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))).mpr fun _ ↦ rfl

/-- The full Halton coordinate family `haltonCoord` is jointly naturally continuous. -/
theorem isJointlyNaturallyContinuousFamily_haltonCoord :
    IsJointlyNaturallyContinuousFamily haltonCoord :=
  isJointlyNaturallyContinuousFamily_of_statisticallyIndependent (zero_lt_one' ℝ)
    injective_haltonCoord haltonCoord_mem_Icc
    (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
    (fun k ↦ (isUniformlyDistributedModOne_haltonCoord k).2)
    (fun _ ↦ strictMonoOn_clamp01) areStatisticallyIndependent_haltonCoord

/-- The multi-sequence dyadic natural metric `indepSeqMetric` built on `haltonCoord` admits a
natural measure. -/
theorem exists_isNaturalMeasure_haltonIndepMetric :
    let d := indepSeqMetric (zero_lt_one' ℝ) (injective_haltonCoord 0) haltonCoord_mem_Icc
      (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
      (fun k ↦ (isUniformlyDistributedModOne_haltonCoord k).2)
      (fun _ ↦ strictMonoOn_clamp01) areStatisticallyIndependent_haltonCoord
    ∃ P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace) (completionMeasurableSpace d),
      IsNaturalMeasure d P :=
  (isNaturalMetric_indepSeqMetric (zero_lt_one' ℝ) (injective_haltonCoord 0)
    haltonCoord_mem_Icc (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
    (fun k ↦ (isUniformlyDistributedModOne_haltonCoord k).2)
    (fun _ ↦ strictMonoOn_clamp01) areStatisticallyIndependent_haltonCoord).2

/-- Joint non-vacuity witness on `haltonCoord`: for any natural measure `P` on the completion of
its multi-sequence dyadic metric `indepSeqMetric`, the extensions `seqExt X (haltonCoord k)` are
independent, satisfy the weak law density bound for `f = id`, and yield almost surely uniformly
distributed modulo `1` evaluation sequences and decreasing neighborhood selections. -/
theorem haltonCoord_section7_witness
    (P : @Measure
      (@UniformSpace.Completion ℕ+
        (indepSeqMetric (zero_lt_one' ℝ) (injective_haltonCoord 0) haltonCoord_mem_Icc
          (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
          (fun k ↦ (isUniformlyDistributedModOne_haltonCoord k).2)
          (fun _ ↦ strictMonoOn_clamp01)
          areStatisticallyIndependent_haltonCoord).toUniformSpace)
      (completionMeasurableSpace
        (indepSeqMetric (zero_lt_one' ℝ) (injective_haltonCoord 0) haltonCoord_mem_Icc
          (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
          (fun k ↦ (isUniformlyDistributedModOne_haltonCoord k).2)
          (fun _ ↦ strictMonoOn_clamp01) areStatisticallyIndependent_haltonCoord)))
    (hP : IsNaturalMeasure
      (indepSeqMetric (zero_lt_one' ℝ) (injective_haltonCoord 0) haltonCoord_mem_Icc
        (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
        (fun k ↦ (isUniformlyDistributedModOne_haltonCoord k).2)
        (fun _ ↦ strictMonoOn_clamp01) areStatisticallyIndependent_haltonCoord) P) :
    let d := indepSeqMetric (zero_lt_one' ℝ) (injective_haltonCoord 0) haltonCoord_mem_Icc
      (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
      (fun k ↦ (isUniformlyDistributedModOne_haltonCoord k).2)
      (fun _ ↦ strictMonoOn_clamp01) areStatisticallyIndependent_haltonCoord
    let hd := (isNaturalMetric_indepSeqMetric (zero_lt_one' ℝ) (injective_haltonCoord 0)
      haltonCoord_mem_Icc (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
      (fun k ↦ (isUniformlyDistributedModOne_haltonCoord k).2)
      (fun _ ↦ strictMonoOn_clamp01) areStatisticallyIndependent_haltonCoord).1
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    let F : ℕ → ℝ → ℝ := fun _ x ↦ max 0 (min x 1)
    let V := wllnGoodSet 0 1 zero_le_one haltonCoord F
      (fun _ ↦ (isUniformlyDistributedModOne_haltonCoord 0).2.hasWeakAsymptoticDistFun.2.2.1)
      (fun _ ↦ continuous_const.max (continuous_id.min continuous_const)) id 2 (1 / 2)
    ProbabilityTheory.iIndepFun (fun k : ℕ ↦ seqExt X (haltonCoord k)) P ∧
      (V ∈ measureDensityMeasurable X ∧ V ∈ asymptoticDensitySystem ∧
        asymptoticDensity V = measureDensity X V ∧
        1 - (sSup ((fun x : ℝ ↦ |x|) '' Set.Icc 0 1)) ^ 2 / ((2 : ℝ) * (1 / 2 : ℝ) ^ 2) ≤
          measureDensity X V) ∧
      (∀ᵐ α ∂P, IsUniformlyDistributedModOne
        (fun n : ℕ+ ↦ seqExt X (haltonCoord ((n : ℕ) - 1)) α)) ∧
      (∀ᵐ α ∂P, ∃ ε : ℕ → ℝ, StrictAnti ε ∧ (∀ j, 0 < ε j) ∧
        ∀ k : ℕ → ℕ+, (∀ j, ((k j : UniformSpace.Completion ℕ+) ∈ Metric.ball α (ε j))) →
          IsUniformlyDistributedModOne
            (fun n : ℕ+ ↦ haltonCoord ((n : ℕ) - 1) (k ((n : ℕ) - 1)))) :=
  ⟨iIndepFun_seqExt_indepSeqMetric (zero_lt_one' ℝ) injective_haltonCoord haltonCoord_mem_Icc
      (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
      (fun k ↦ (isUniformlyDistributedModOne_haltonCoord k).2)
      (fun _ ↦ strictMonoOn_clamp01) areStatisticallyIndependent_haltonCoord P hP,
    wllnGoodSet_indepSeqMetric_mem_and_density_ge (zero_lt_one' ℝ) injective_haltonCoord
      haltonCoord_mem_Icc (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
      (fun k ↦ (isUniformlyDistributedModOne_haltonCoord k).2)
      (fun _ ↦ strictMonoOn_clamp01) areStatisticallyIndependent_haltonCoord P hP
      continuous_id.continuousOn 2 (by norm_num)
      (fun j _ ↦ ⟨fun x ↦ max 0 (min x 1),
        continuous_const.max (continuous_id.min continuous_const),
        (isUniformlyDistributedModOne_haltonCoord j).2⟩) (by norm_num),
    ae_isUniformlyDistributedModOne_seqExt_indepSeqMetric injective_haltonCoord
      isUniformlyDistributedModOne_haltonCoord areStatisticallyIndependent_haltonCoord P hP,
    ae_exists_strictAnti_pos_isUniformlyDistributedModOne_indepSeqMetric injective_haltonCoord
      isUniformlyDistributedModOne_haltonCoord areStatisticallyIndependent_haltonCoord P hP⟩

/-! ### 3. Genuine-Carrier Counterexamples for Compiled-Source Discrepancies -/

/-- Counterexample showing that `[0, x)` preimages fail to define the asymptotic distribution
function of a bounded sequence taking negative values: `v n = Int.fract (n * √2) - 1 ∈ [-1, 0]`
has continuous monotone asymptotic distribution function `F x = max 0 (min (x + 1) 1)` satisfying
`F (-1) = 0` and `F 0 = 1`, yet `v ⁻¹' Set.Ico 0 x = ∅` has asymptotic density `0` for every
`x : ℝ`. -/
theorem counterexample_asdf_nonneg_preimage :
    ∃ (v : ℕ+ → ℝ) (F : ℝ → ℝ),
      (∀ n, v n ∈ Set.Icc (-1) 0) ∧
      Continuous F ∧ Monotone F ∧ F (-1) = 0 ∧ F 0 = 1 ∧
      HasAsymptoticDistFun v F ∧
      ∀ x : ℝ, v ⁻¹' Set.Ico 0 x = ∅ ∧ asymptoticDensity (v ⁻¹' Set.Ico 0 x) = 0 := by
  let v : ℕ+ → ℝ := fun n ↦ Int.fract ((n : ℝ) * Real.sqrt 2) - 1
  let F : ℝ → ℝ := fun x ↦ max 0 (min (x + 1) 1)
  have hu := isUniformlyDistributedModOne_fract_nat_mul_sqrt_two
  refine ⟨v, F,
    fun n ↦ ⟨by linarith [Int.fract_nonneg ((n : ℝ) * Real.sqrt 2)],
      by linarith [(Int.fract_lt_one ((n : ℝ) * Real.sqrt 2)).le]⟩,
    continuous_const.max ((continuous_id.add continuous_const).min continuous_const),
    fun x y hxy ↦ max_le_max_left 0 (min_le_min_right 1 (by linarith)),
    by simp [F], by simp [F], ?_, fun x ↦ ?_⟩
  · refine ⟨⟨-1, fun _ ⟨n, hn⟩ ↦ hn ▸ by linarith [Int.fract_nonneg ((n : ℝ) * Real.sqrt 2)]⟩,
      ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ by linarith [(Int.fract_lt_one ((n : ℝ) * Real.sqrt 2)).le]⟩,
      fun x ↦ ?_⟩
    have hpre : v ⁻¹' Set.Iio x =
        (fun n : ℕ+ ↦ Int.fract ((n : ℝ) * Real.sqrt 2)) ⁻¹' Set.Iio (x + 1) := by
      ext n; simp only [Set.mem_preimage, Set.mem_Iio, v]; constructor <;> intro h <;> linarith
    rw [hpre]
    exact hu.2.2.2 (x + 1)
  · have hemp : v ⁻¹' Set.Ico 0 x = ∅ := by
      ext n
      simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and, v]
      intro h0; linarith [Int.fract_lt_one ((n : ℝ) * Real.sqrt 2)]
    exact ⟨hemp, by rw [hemp, asymptoticDensity_def, upperAsymptoticDensity_empty]⟩

private lemma fract_nat_mul_sqrt_two_pos (n : ℕ+) :
    0 < Int.fract ((n : ℝ) * Real.sqrt 2) := by
  refine lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦ ?_
  have heq : (n : ℝ) * Real.sqrt 2 = (⌊(n : ℝ) * Real.sqrt 2⌋ : ℤ) := by
    have hf : Int.fract ((n : ℝ) * Real.sqrt 2) =
        (n : ℝ) * Real.sqrt 2 - (⌊(n : ℝ) * Real.sqrt 2⌋ : ℤ) := rfl
    linarith
  let q : ℚ := (⌊(n : ℝ) * Real.sqrt 2⌋ : ℚ) / (n : ℚ)
  have hq : Real.sqrt 2 = (q : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    simp only [q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    rw [eq_div_iff hn0, mul_comm]; exact heq
  exact irrational_sqrt_two ⟨q, hq.symm⟩

/-- Counterexample showing that without statistical independence, the sum of two `[0, 1]`-valued
sequences having continuous asymptotic distribution functions need not admit a continuous
asymptotic distribution function. -/
theorem counterexample_sum_continuous_adf_without_indep :
    ∃ v : Fin 2 → ℕ+ → ℝ,
      (∀ j n, v j n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j, HasAsymptoticDistFun (v j) (fun x ↦ max 0 (min x 1))) ∧
      ¬ ∃ F_sum : ℝ → ℝ, Continuous F_sum ∧
        HasAsymptoticDistFun (fun n ↦ ∑ j : Fin 2, v j n) F_sum := by
  let v₀ : ℕ+ → ℝ := fun n ↦ Int.fract ((n : ℝ) * Real.sqrt 2)
  let v₁ : ℕ+ → ℝ := fun n ↦ 1 - v₀ n
  let v : Fin 2 → ℕ+ → ℝ := ![v₀, v₁]
  have hv₁_eq : v₁ = fun n : ℕ+ ↦ Int.fract ((n : ℝ) * (-Real.sqrt 2)) := by
    ext n
    have hpos : 0 < v₀ n := fract_nat_mul_sqrt_two_pos n
    have hlt : v₀ n < 1 := Int.fract_lt_one _
    let k : ℤ := ⌊(n : ℝ) * Real.sqrt 2⌋
    have hy : (n : ℝ) * Real.sqrt 2 = (k : ℝ) + v₀ n := by
      change _ = (k : ℝ) + ((n : ℝ) * Real.sqrt 2 - (k : ℝ)); ring
    have hfl_neg : ⌊(n : ℝ) * (-Real.sqrt 2)⌋ = -k - 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    change 1 - v₀ n = (n : ℝ) * (-Real.sqrt 2) - (⌊(n : ℝ) * (-Real.sqrt 2)⌋ : ℤ)
    rw [hfl_neg]; push_cast; linarith
  have hv₁_ud : IsUniformlyDistributedModOne v₁ := by
    rw [hv₁_eq]
    exact isUniformlyDistributedModOne_of_isEquidistributedModOne
      ((Real.isEquidistributedModOne_nat_mul_iff (-Real.sqrt 2)).mpr irrational_sqrt_two.neg)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro j n; fin_cases j
    · exact isUniformlyDistributedModOne_fract_nat_mul_sqrt_two.1 n
    · exact hv₁_ud.1 n
  · intro j; fin_cases j
    · exact isUniformlyDistributedModOne_fract_nat_mul_sqrt_two.2
    · exact hv₁_ud.2
  rintro ⟨F_sum, hF_cont, hF⟩
  have hsum_eq : (fun n : ℕ+ ↦ ∑ j : Fin 2, v j n) = fun _ ↦ (1 : ℝ) := by
    ext n; simp [Fin.sum_univ_two, v, v₁]
  rw [hsum_eq] at hF
  have hF1 : F_sum 1 = 0 := by
    have h1 := (hF.2.2 1).2
    have hemp : (fun _ : ℕ+ ↦ (1 : ℝ)) ⁻¹' Set.Iio 1 = ∅ := by ext n; simp
    rw [hemp, asymptoticDensity_def, upperAsymptoticDensity_empty] at h1
    exact h1.symm
  have hFn : ∀ m : ℕ, F_sum (1 + 1 / ((m : ℝ) + 1)) = 1 := fun m ↦ by
    have hm := (hF.2.2 (1 + 1 / ((m : ℝ) + 1))).2
    have huniv : (fun _ : ℕ+ ↦ (1 : ℝ)) ⁻¹' Set.Iio (1 + 1 / ((m : ℝ) + 1)) = Set.univ := by
      ext n; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
      linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    rw [huniv, asymptoticDensity_def, upperAsymptoticDensity_univ] at hm
    exact hm.symm
  have ht_arg : Tendsto (fun m : ℕ ↦ 1 + 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have ht1 : Tendsto (fun m : ℕ ↦ F_sum (1 + 1 / ((m : ℝ) + 1))) atTop (𝓝 (F_sum 1)) :=
    (hF_cont.tendsto 1).comp ht_arg
  have ht2 : Tendsto (fun m : ℕ ↦ F_sum (1 + 1 / ((m : ℝ) + 1))) atTop (𝓝 1) := by
    simp_rw [hFn]; exact tendsto_const_nhds
  have h01 : (0 : ℝ) = 1 := hF1 ▸ tendsto_nhds_unique ht1 ht2
  norm_num at h01

/-! #### Polyadic Residue-Class Indicator Helpers for Section 4 Regression Errata -/

private def resInd (m : ℕ+) : ℕ+ → ℝ :=
  (residueClass 0 m).indicator (fun _ ↦ (1 : ℝ))

private lemma hasMeanVal_resInd (m : ℕ+) : hasMeanVal (resInd m) (1 / (m : ℝ)) := by
  rw [hasMeanVal_def]
  have ht := tendsto_cesaroAvg_of_mem_asymptoticDensitySystem
    (residueClass_mem_asymptoticDensitySystem 0 m)
  rwa [asymptoticDensity_residueClass 0 m] at ht

private lemma uc_polyadicMetric_resInd (m : ℕ+) :
    @UniformContinuous ℕ+ ℝ polyadicMetric.toUniformSpace _ (resInd m) := by
  let _ := polyadicMetric
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let N : ℕ := (m : ℕ) - 1
  refine ⟨1 / (2 : ℝ) ^ N, by positivity, fun {a b} hab ↦ ?_⟩
  have hmem_univ : a ∈ ⋃ j, polyadicDecomp N j := by
    rw [isDecompSystem_polyadicDecomp.iUnion_eq_univ N]; exact Set.mem_univ a
  obtain ⟨j, haj⟩ := Set.mem_iUnion.mp hmem_univ
  have hbj : b ∈ polyadicDecomp N j := by
    have hball := partitionMetric_ball_eq (fun n ↦ (n + 1)!) polyadicDecomp
      isDecompSystem_polyadicDecomp haj
    have hmem_ball : b ∈ Metric.ball a (1 / (2 : ℝ) ^ N) := by
      rw [Metric.mem_ball, dist_comm]; exact hab
    rwa [hball] at hmem_ball
  rw [polyadicDecomp_def, mem_residueClass_iff] at haj hbj
  have hdvd_int : (m : ℤ) ∣ (((N + 1)! : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial m.pos (by omega))
  have hab_mod : (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)] :=
    Int.ModEq.of_dvd hdvd_int (haj.trans hbj.symm)
  have hiff : a ∈ residueClass 0 m ↔ b ∈ residueClass 0 m := by
    simp only [mem_residueClass_iff]
    exact ⟨fun ha ↦ hab_mod.symm.trans ha, fun hb ↦ hab_mod.trans hb⟩
  have heq : resInd m a = resInd m b := by
    by_cases ha : a ∈ residueClass 0 m
    · simp [resInd, ha, hiff.mp ha]
    · have hb : b ∉ residueClass 0 m := fun hb ↦ ha (hiff.mpr hb)
      simp [resInd, ha, hb]
  rw [heq, dist_self]; exact hε

private lemma hasMeanVal_const' (c : ℝ) : hasMeanVal (fun _ : ℕ+ ↦ c) c :=
  (hasMeanVal_def _ _).mpr <|
    tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨1, fun _ hN ↦ (cesaroAvg_const (c := c) hN).symm⟩)

private lemma hasMeanVal_add' {u v : ℕ+ → ℝ} {a b : ℝ}
    (hu : hasMeanVal u a) (hv : hasMeanVal v b) :
    hasMeanVal (fun n ↦ u n + v n) (a + b) :=
  (hasMeanVal_def _ _).mpr <|
    (((hasMeanVal_def _ _).mp hu).add ((hasMeanVal_def _ _).mp hv)).congr'
      (Eventually.of_forall fun N ↦ (cesaroAvg_add u v N).symm)

private lemma hasMeanVal_const_mul' (c : ℝ) {u : ℕ+ → ℝ} {a : ℝ} (hu : hasMeanVal u a) :
    hasMeanVal (fun n ↦ c * u n) (c * a) :=
  (hasMeanVal_def _ _).mpr <|
    (((hasMeanVal_def _ _).mp hu).const_mul c).congr'
      (Eventually.of_forall fun N ↦ (cesaroAvg_smul c u N).symm)

private lemma resInd_mul_self (m : ℕ+) (n : ℕ+) : resInd m n * resInd m n = resInd m n := by
  by_cases hn : n ∈ residueClass 0 m <;> simp [resInd, hn]

private lemma resInd_two_mul_three (n : ℕ+) : resInd 2 n * resInd 3 n = resInd 6 n := by
  have hiff : n ∈ residueClass 0 2 ∧ n ∈ residueClass 0 3 ↔ n ∈ residueClass 0 6 := by
    simp only [mem_residueClass_iff, Int.modEq_zero_iff_dvd]
    change (2 : ℤ) ∣ (n : ℤ) ∧ (3 : ℤ) ∣ (n : ℤ) ↔ (6 : ℤ) ∣ (n : ℤ)
    omega
  by_cases h6 : n ∈ residueClass 0 6
  · rcases hiff.mpr h6 with ⟨h2, h3⟩; simp [resInd, h2, h3, h6]
  · by_cases h2 : n ∈ residueClass 0 2
    · simp [resInd, h2, show n ∉ residueClass 0 3 from fun h3 ↦ h6 (hiff.mp ⟨h2, h3⟩), h6]
    · simp [resInd, h2, h6]

private lemma resInd_two_nonconst : ¬ ∃ c : ℝ, ∀ n : ℕ+, resInd 2 n = c := by
  rintro ⟨c, hc⟩
  have h1 : resInd 2 1 = 0 := by
    simp [resInd, show (1 : ℕ+) ∉ residueClass 0 2 by rw [mem_residueClass_iff]; decide]
  have h2 : resInd 2 2 = 1 := by
    simp [resInd, show (2 : ℕ+) ∈ residueClass 0 2 by rw [mem_residueClass_iff]; decide]
  linarith [hc 1, hc 2]

private lemma dispersion_resInd_two : dispersion (resInd 2) = 1 / 4 := by
  have hm : meanVal (resInd 2) = 1 / 2 := by simpa using (hasMeanVal_resInd 2).meanVal_eq
  have hsq : (fun n : ℕ+ ↦ (resInd 2 n - meanVal (resInd 2)) ^ 2) = fun _ ↦ (1 / 4 : ℝ) := by
    ext n; rw [hm]; by_cases hn : n ∈ residueClass 0 2 <;> simp [resInd, hn] <;> norm_num
  change meanVal (fun n : ℕ+ ↦ (resInd 2 n - meanVal (resInd 2)) ^ 2) = 1 / 4
  rw [hsq]; exact (hasMeanVal_const' (1 / 4)).meanVal_eq

/-- Counterexample on `polyadicMetric` showing that the swapped regression intercept
`meanVal v - regSlope u v * meanVal u` fails the exact linear relation `u = a v + b` when
`corrCoeff v u = 1`, whereas `regIntercept u v = meanVal u - regSlope u v * meanVal v` satisfies
it. -/
theorem counterexample_regIntercept_swapped :
    ∃ u v : ℕ+ → ℝ,
      @UniformContinuous ℕ+ ℝ polyadicMetric.toUniformSpace _ u ∧
      @UniformContinuous ℕ+ ℝ polyadicMetric.toUniformSpace _ v ∧
      IsJointlyNaturallyContinuous u v ∧
      (¬ ∃ c : ℝ, ∀ n : ℕ+, u n = c) ∧
      (¬ ∃ c : ℝ, ∀ n : ℕ+, v n = c) ∧
      corrCoeff v u = 1 ∧
      (∀ n : ℕ+, u n = regSlope u v * v n + regIntercept u v) ∧
      ∀ n : ℕ+, u n ≠ regSlope u v * v n + (meanVal v - regSlope u v * meanVal u) := by
  let v : ℕ+ → ℝ := resInd 2
  let u : ℕ+ → ℝ := fun n ↦ v n + 1
  have hv_uc : @UniformContinuous ℕ+ ℝ polyadicMetric.toUniformSpace _ v :=
    uc_polyadicMetric_resInd 2
  have hu_uc : @UniformContinuous ℕ+ ℝ polyadicMetric.toUniformSpace _ u := by
    let _ := polyadicMetric; exact (uniformContinuous_add_right 1).comp hv_uc
  have hjnc : IsJointlyNaturallyContinuous u v :=
    ⟨polyadicMetric, isNaturalMetric_polyadicMetric, hu_uc, hv_uc⟩
  have hu_nc : ¬ ∃ c : ℝ, ∀ n : ℕ+, u n = c := fun ⟨c, hc⟩ ↦
    resInd_two_nonconst ⟨c - 1, fun n ↦ by linarith [hc n]⟩
  have hmv : meanVal v = 1 / 2 := by simpa [v] using (hasMeanVal_resInd 2).meanVal_eq
  have hmu : meanVal u = 3 / 2 :=
    (hasMeanVal_add' (hasMeanVal_resInd 2) (hasMeanVal_const' 1)).meanVal_eq.trans (by norm_num)
  have hmuv : meanVal (fun n ↦ u n * v n) = 1 := by
    have heq : (fun n : ℕ+ ↦ u n * v n) = fun n ↦ 2 * v n := by
      ext n; change (resInd 2 n + 1) * resInd 2 n = 2 * resInd 2 n
      linarith [resInd_mul_self 2 n]
    rw [heq]
    exact (hasMeanVal_const_mul' 2 (hasMeanVal_resInd 2)).meanVal_eq.trans (by norm_num)
  have hdv : dispersion v = 1 / 4 := dispersion_resInd_two
  have hsl : regSlope u v = 1 := by
    change (meanVal (fun n ↦ u n * v n) - meanVal u * meanVal v) / dispersion v = 1
    rw [hmuv, hmu, hmv, hdv]; norm_num
  have hint : regIntercept u v = 1 := by
    change meanVal u - regSlope u v * meanVal v = 1
    rw [hmu, hsl, hmv]; norm_num
  have hline : ∀ n : ℕ+, u n = regSlope u v * v n + regIntercept u v := fun n ↦ by
    rw [hsl, hint]; change v n + 1 = 1 * v n + 1; ring
  have hcorr : corrCoeff v u = 1 :=
    (corrCoeff_eq_one_iff hjnc hu_nc resInd_two_nonconst).mpr hline
  refine ⟨u, v, hu_uc, hv_uc, hjnc, hu_nc, resInd_two_nonconst, hcorr, hline, fun n hbad ↦ ?_⟩
  rw [hsl, hmv, hmu] at hbad
  change v n + 1 = 1 * v n + (1 / 2 - 1 * (3 / 2)) at hbad; linarith

/-- Counterexample on `polyadicMetric` showing that omitting the square on `corrCoeff u v` in the
regression residual dispersion formula fails: there exist non-constant sequences `u` and `v`
uniformly continuous with respect to `polyadicMetric` such that `0 < corrCoeff u v < 1` and, for
every constant `b : ℝ`, `dispersion (fun n ↦ u n - regSlope u v * v n + b) ≠
(1 - corrCoeff u v) * dispersion u`. -/
theorem counterexample_dispersion_sub_reg_unsquared :
    ∃ u v : ℕ+ → ℝ,
      @UniformContinuous ℕ+ ℝ polyadicMetric.toUniformSpace _ u ∧
      @UniformContinuous ℕ+ ℝ polyadicMetric.toUniformSpace _ v ∧
      IsJointlyNaturallyContinuous u v ∧
      (¬ ∃ c : ℝ, ∀ n : ℕ+, u n = c) ∧
      (¬ ∃ c : ℝ, ∀ n : ℕ+, v n = c) ∧
      (∀ b : ℝ, dispersion (fun n ↦ u n - regSlope u v * v n + b) ≠
        (1 - corrCoeff u v) * dispersion u) := by
  let v : ℕ+ → ℝ := resInd 2
  let u : ℕ+ → ℝ := fun n ↦ resInd 2 n + resInd 3 n
  have hv_uc : @UniformContinuous ℕ+ ℝ polyadicMetric.toUniformSpace _ v :=
    uc_polyadicMetric_resInd 2
  have hu_uc : @UniformContinuous ℕ+ ℝ polyadicMetric.toUniformSpace _ u := by
    let _ := polyadicMetric
    exact uniformContinuous_add.comp (hv_uc.prodMk (uc_polyadicMetric_resInd 3))
  have hjnc : IsJointlyNaturallyContinuous u v :=
    ⟨polyadicMetric, isNaturalMetric_polyadicMetric, hu_uc, hv_uc⟩
  have hu_nc : ¬ ∃ c : ℝ, ∀ n : ℕ+, u n = c := by
    rintro ⟨c, hc⟩
    have hu1 : u 1 = 0 := by
      simp [u, resInd, show (1 : ℕ+) ∉ residueClass 0 2 by rw [mem_residueClass_iff]; decide,
        show (1 : ℕ+) ∉ residueClass 0 3 by rw [mem_residueClass_iff]; decide]
    have hu2 : u 2 = 1 := by
      simp [u, resInd, show (2 : ℕ+) ∈ residueClass 0 2 by rw [mem_residueClass_iff]; decide,
        show (2 : ℕ+) ∉ residueClass 0 3 by rw [mem_residueClass_iff]; decide]
    linarith [hc 1, hc 2]
  have hm2 : hasMeanVal (resInd 2) (1 / 2) := by simpa using hasMeanVal_resInd 2
  have hm3 : hasMeanVal (resInd 3) (1 / 3) := by simpa using hasMeanVal_resInd 3
  have hm6 : hasMeanVal (resInd 6) (1 / 6) := by simpa using hasMeanVal_resInd 6
  have hmv_has : hasMeanVal v (1 / 2) := hm2
  have hmu_has : hasMeanVal u (5 / 6) := by
    rw [show (5 / 6 : ℝ) = 1 / 2 + 1 / 3 by norm_num]; exact hasMeanVal_add' hm2 hm3
  have hmv : meanVal v = 1 / 2 := hmv_has.meanVal_eq
  have hmu : meanVal u = 5 / 6 := hmu_has.meanVal_eq
  have hmuv : meanVal (fun n ↦ u n * v n) = 2 / 3 := by
    have heq : (fun n : ℕ+ ↦ u n * v n) = fun n ↦ resInd 2 n + resInd 6 n := by
      ext n; change (resInd 2 n + resInd 3 n) * resInd 2 n = resInd 2 n + resInd 6 n
      rw [add_mul, resInd_mul_self 2 n, mul_comm (resInd 3 n), resInd_two_mul_three n]
    rw [heq]; exact (hasMeanVal_add' hm2 hm6).meanVal_eq.trans (by norm_num)
  have hdu : dispersion u = 17 / 36 := by
    have heq : (fun n : ℕ+ ↦ (u n - meanVal u) ^ 2) =
        fun n ↦ (-(2 / 3 : ℝ)) * resInd 2 n + (-(2 / 3 : ℝ)) * resInd 3 n +
          2 * resInd 6 n + 25 / 36 := by
      ext n; rw [hmu]; change (resInd 2 n + resInd 3 n - 5 / 6) ^ 2 = _
      nlinarith [resInd_mul_self 2 n, resInd_mul_self 3 n, resInd_two_mul_three n]
    change meanVal (fun n : ℕ+ ↦ (u n - meanVal u) ^ 2) = 17 / 36
    rw [heq]
    exact (hasMeanVal_add'
      (hasMeanVal_add'
        (hasMeanVal_add' (hasMeanVal_const_mul' (-(2 / 3)) hm2)
          (hasMeanVal_const_mul' (-(2 / 3)) hm3))
        (hasMeanVal_const_mul' 2 hm6))
      (hasMeanVal_const' (25 / 36))).meanVal_eq.trans (by norm_num)
  have hdv : dispersion v = 1 / 4 := dispersion_resInd_two
  have hcorr_pos : 0 < corrCoeff u v := by
    change 0 < |meanVal (fun n ↦ u n * v n) - meanVal u * meanVal v| /
      (Real.sqrt (dispersion u) * Real.sqrt (dispersion v))
    rw [hmuv, hmu, hmv, hdu, hdv]; positivity
  have hcorr_lt : corrCoeff u v < 1 := by
    change |meanVal (fun n ↦ u n * v n) - meanVal u * meanVal v| /
      (Real.sqrt (dispersion u) * Real.sqrt (dispersion v)) < 1
    rw [hmuv, hmu, hmv, hdu, hdv]
    have hcov : |(2 / 3 : ℝ) - 5 / 6 * (1 / 2)| = 1 / 4 := by norm_num
    rw [hcov, div_lt_one (by positivity)]
    have hlt_sq : (1 / 4 : ℝ) ^ 2 < (Real.sqrt (17 / 36) * Real.sqrt (1 / 4)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt_sq
  refine ⟨u, v, hu_uc, hv_uc, hjnc, hu_nc, resInd_two_nonconst, fun b ↦ ?_⟩
  let w0 : ℕ+ → ℝ := fun n ↦ u n - regSlope u v * v n
  have hw0_has : hasMeanVal w0 (5 / 6 + (-(regSlope u v)) * (1 / 2)) := by
    have heq : w0 = fun n ↦ u n + (-(regSlope u v)) * v n := by ext n; simp [w0]; ring
    rw [heq]; exact hasMeanVal_add' hmu_has (hasMeanVal_const_mul' (-(regSlope u v)) hmv_has)
  have hshift : ∀ c : ℝ, dispersion (fun n ↦ w0 n + c) = dispersion w0 := fun c ↦ by
    have hmc : meanVal (fun n ↦ w0 n + c) = meanVal w0 + c := by
      rw [(hasMeanVal_add' hw0_has (hasMeanVal_const' c)).meanVal_eq, hw0_has.meanVal_eq]
    change meanVal (fun n ↦ (w0 n + c - meanVal (fun m ↦ w0 m + c)) ^ 2) =
      meanVal (fun n ↦ (w0 n - meanVal w0) ^ 2)
    congr 1; ext n; rw [hmc]; ring
  have hdisp_eq : dispersion (fun n ↦ u n - regSlope u v * v n + b) =
      (1 - (corrCoeff u v) ^ 2) * dispersion u := by
    calc dispersion (fun n ↦ w0 n + b)
        = dispersion w0 := hshift b
      _ = dispersion (fun n ↦ w0 n + (-regIntercept u v)) := (hshift (-regIntercept u v)).symm
      _ = dispersion (fun n ↦ u n - regSlope u v * v n - regIntercept u v) := rfl
      _ = (1 - (corrCoeff u v) ^ 2) * dispersion u :=
            dispersion_sub_reg_eq hjnc resInd_two_nonconst
  rw [hdisp_eq, hdu]; intro hbad; nlinarith

/-- Counterexample on `polyadicMetric` showing that characterizing unit correlation by exact
linear regression requires non-constancy of both sequences: for constant `u = 0` and non-constant
`v`, `u` and `v` are jointly naturally continuous and satisfy
`u n = regSlope u v * v n + regIntercept u v` for all `n`, yet `dispersion u = 0` and
`corrCoeff v u = 0`. -/
theorem counterexample_corrCoeff_eq_one_const :
    ∃ u v : ℕ+ → ℝ,
      @UniformContinuous ℕ+ ℝ polyadicMetric.toUniformSpace _ u ∧
      @UniformContinuous ℕ+ ℝ polyadicMetric.toUniformSpace _ v ∧
      IsJointlyNaturallyContinuous u v ∧
      (¬ ∃ c : ℝ, ∀ n : ℕ+, v n = c) ∧
      (∀ n : ℕ+, u n = regSlope u v * v n + regIntercept u v) ∧
      dispersion u = 0 ∧
      corrCoeff v u = 0 := by
  let u : ℕ+ → ℝ := fun _ ↦ 0
  let v : ℕ+ → ℝ := resInd 2
  have hu_uc : @UniformContinuous ℕ+ ℝ polyadicMetric.toUniformSpace _ u := by
    let _ := polyadicMetric; exact uniformContinuous_const
  have hv_uc : @UniformContinuous ℕ+ ℝ polyadicMetric.toUniformSpace _ v :=
    uc_polyadicMetric_resInd 2
  have hjnc : IsJointlyNaturallyContinuous u v :=
    ⟨polyadicMetric, isNaturalMetric_polyadicMetric, hu_uc, hv_uc⟩
  have hmu : meanVal u = 0 := (hasMeanVal_const' 0).meanVal_eq
  have hmuv : meanVal (fun n ↦ u n * v n) = 0 := by
    have heq : (fun n : ℕ+ ↦ u n * v n) = fun _ ↦ 0 := by ext n; simp [u]
    rw [heq]; exact (hasMeanVal_const' 0).meanVal_eq
  have hdu : dispersion u = 0 :=
    (dispersion_eq_zero_iff_const ⟨polyadicMetric, isNaturalMetric_polyadicMetric, hu_uc⟩).mpr
      ⟨0, fun _ ↦ rfl⟩
  have hsl : regSlope u v = 0 := by
    change (meanVal (fun n ↦ u n * v n) - meanVal u * meanVal v) / dispersion v = 0
    rw [hmuv, hmu]; simp
  have hint : regIntercept u v = 0 := by
    change meanVal u - regSlope u v * meanVal v = 0
    rw [hmu, hsl]; simp
  have hcorr : corrCoeff v u = 0 := by
    change |meanVal (fun n ↦ v n * u n) - meanVal v * meanVal u| /
      (Real.sqrt (dispersion v) * Real.sqrt (dispersion u)) = 0
    rw [hdu, Real.sqrt_zero, mul_zero, div_zero]
  exact ⟨u, v, hu_uc, hv_uc, hjnc, resInd_two_nonconst,
    fun n ↦ by simp [u, hsl, hint], hdu, hcorr⟩

private lemma inj_fract_nat_mul_add_rat (r : ℕ+ → ℚ) :
    Function.Injective (fun n : ℕ+ ↦ Int.fract ((n : ℝ) * Real.sqrt 2 + (r n : ℝ))) := by
  intro m n hmn
  by_contra hne
  have hm_ne : (m : ℕ) ≠ (n : ℕ) := fun h ↦ hne (PNat.coe_injective h)
  set km : ℤ := ⌊(m : ℝ) * Real.sqrt 2 + (r m : ℝ)⌋
  set kn : ℤ := ⌊(n : ℝ) * Real.sqrt 2 + (r n : ℝ)⌋
  have hf : (m : ℝ) * Real.sqrt 2 + (r m : ℝ) - (km : ℝ) =
      (n : ℝ) * Real.sqrt 2 + (r n : ℝ) - (kn : ℝ) := hmn
  let q : ℚ := (((km - kn : ℤ) : ℚ) + (r n - r m)) / ((m : ℚ) - (n : ℚ))
  have hq : Real.sqrt 2 = (q : ℝ) := by
    have hmnR : (m : ℝ) - (n : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm_ne)
    simp only [q, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_intCast, Rat.cast_natCast,
      Int.cast_sub]
    rw [eq_div_iff hmnR]
    have hlin : Real.sqrt 2 * ((m : ℝ) - (n : ℝ)) =
        (m : ℝ) * Real.sqrt 2 - (n : ℝ) * Real.sqrt 2 := by ring
    linarith
  exact irrational_sqrt_two ⟨q, hq.symm⟩

/-- Counterexample showing that without statistical independence, a countable family of pairwise
distinct, injective, `[0, 1]`-valued, individually naturally continuous sequences having a common
continuous strictly increasing asymptotic distribution function on `[0, 1]` need not be jointly
naturally continuous. -/
theorem counterexample_jointlyNaturallyContinuous_without_indep :
    ∃ (v : ℕ → ℕ+ → ℝ) (F : ℝ → ℝ),
      Function.Injective v ∧
      (∀ k n, v k n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k, Function.Injective (v k)) ∧
      (∀ k, IsNaturallyContinuous (v k)) ∧
      Continuous F ∧ StrictMonoOn F (Set.Icc 0 1) ∧
      (∀ k, HasAsymptoticDistFun (v k) F) ∧
      ¬ IsJointlyNaturallyContinuousFamily v := by
  let v₀ : ℕ+ → ℝ := fun n ↦ Int.fract ((n : ℝ) * Real.sqrt 2)
  let v₁ : ℕ+ → ℝ := fun n ↦ Int.fract (v₀ n + 1 / (n : ℝ))
  let v : ℕ → ℕ+ → ℝ
    | 0 => v₀
    | 1 => v₁
    | k + 2 => haltonCoord k
  let F : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  have hv₀_ud := isUniformlyDistributedModOne_fract_nat_mul_sqrt_two
  have hv₁_ud := isUniformlyDistributedModOne_fract_add_one_div hv₀_ud
  have hv₁_simp : ∀ p : ℕ+, v₁ p = Int.fract ((p : ℝ) * Real.sqrt 2 + 1 / (p : ℝ)) := fun p ↦ by
    have heq : v₀ p + 1 / (p : ℝ) =
        ((p : ℝ) * Real.sqrt 2 + 1 / (p : ℝ)) - (⌊(p : ℝ) * Real.sqrt 2⌋ : ℤ) := by
      change ((p : ℝ) * Real.sqrt 2 - (⌊(p : ℝ) * Real.sqrt 2⌋ : ℤ)) + 1 / (p : ℝ) = _; ring
    change Int.fract (v₀ p + 1 / (p : ℝ)) = _; rw [heq, Int.fract_sub_intCast]
  have hv₀_inj : Function.Injective v₀ := by
    simpa [v₀] using inj_fract_nat_mul_add_rat (fun _ ↦ 0)
  have hv₁_inj : Function.Injective v₁ := by
    have hfun : v₁ =
        fun n : ℕ+ ↦ Int.fract ((n : ℝ) * Real.sqrt 2 + ((1 / (n : ℚ) : ℚ) : ℝ)) := by
      ext p; rw [hv₁_simp p]; push_cast; rfl
    rw [hfun]; exact inj_fract_nat_mul_add_rat (fun n ↦ 1 / (n : ℚ))
  have hnot_jnc01 : ¬ IsJointlyNaturallyContinuous v₀ v₁ :=
    not_isJointlyNaturallyContinuous_fract_add_one_div hv₀_ud
  have hrad_one : ∀ k : ℕ, haltonCoord k 1 = 1 / (Nat.nth Nat.Prime k : ℝ) := fun k ↦ by
    have hp : 1 < Nat.nth Nat.Prime k :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).one_lt
    rw [haltonCoord_apply, PNat.val_ofNat, NumberTheory.Discrepancy.radicalInverse_rec hp 1,
      Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp, NumberTheory.Discrepancy.radicalInverse_zero]
    simp
  have hv₀_irr : ∀ q : ℚ, v₀ 1 ≠ (q : ℝ) := fun q hq ↦ by
    have hf : (((1 : ℕ+) : ℝ)) * Real.sqrt 2 - (⌊(((1 : ℕ+) : ℝ)) * Real.sqrt 2⌋ : ℤ) = (q : ℝ) :=
      hq
    rw [PNat.val_ofNat, Nat.cast_one, one_mul] at hf
    refine irrational_sqrt_two ⟨q + ⌊Real.sqrt 2⌋, ?_⟩; push_cast; linarith
  have hv₁_irr : ∀ q : ℚ, v₁ 2 ≠ (q : ℝ) := fun q hq ↦ by
    rw [hv₁_simp 2, PNat.val_ofNat, Nat.cast_ofNat] at hq
    have hf : (2 : ℝ) * Real.sqrt 2 + 1 / 2 - (⌊(2 : ℝ) * Real.sqrt 2 + 1 / 2⌋ : ℤ) = (q : ℝ) :=
      hq
    refine irrational_sqrt_two ⟨(q + ⌊(2 : ℝ) * Real.sqrt 2 + 1 / 2⌋ - 1 / 2) / 2, ?_⟩
    push_cast; linarith
  have hhalton_rat : ∀ k (n : ℕ+), ∃ q : ℚ, haltonCoord k n = (q : ℝ) := fun k n ↦ by
    let b := Nat.nth Nat.Prime k
    have hb : 1 < b := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).one_lt
    rw [haltonCoord_apply]
    suffices ∀ m : ℕ, ∃ q : ℚ, NumberTheory.Discrepancy.radicalInverse b m = (q : ℝ) from
      this (n : ℕ)
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · exact ⟨0, by simp⟩
      · obtain ⟨q₀, hq₀⟩ := ih (m / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) hb)
        refine ⟨(((m % b : ℕ) : ℚ) + q₀) / (b : ℚ), ?_⟩
        rw [NumberTheory.Discrepancy.radicalInverse_rec hb m, hq₀]; push_cast; rfl
  have hv_seq_inj : Function.Injective v := by
    have h01 : v₀ ≠ v₁ := fun h01 ↦ by
      rcases isNaturallyContinuous_fract_nat_mul_sqrt_two with ⟨d, hd, huc⟩
      exact hnot_jnc01 ⟨d, hd, huc, h01 ▸ huc⟩
    have h0k : ∀ k, v₀ ≠ haltonCoord k := fun k hk ↦ by
      obtain ⟨q, hq⟩ := hhalton_rat k 1; exact hv₀_irr q ((congrFun hk 1).trans hq)
    have h1k : ∀ k, v₁ ≠ haltonCoord k := fun k hk ↦ by
      obtain ⟨q, hq⟩ := hhalton_rat k 2; exact hv₁_irr q ((congrFun hk 2).trans hq)
    have hkk : ∀ k₁ k₂, haltonCoord k₁ = haltonCoord k₂ → k₁ = k₂ := fun k₁ k₂ hk ↦ by
      have h1 := (hrad_one k₁).symm.trans ((congrFun hk 1).trans (hrad_one k₂))
      rw [one_div, one_div, inv_inj] at h1
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective (Nat.cast_injective h1)
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 => exact absurd hij h01
    | 1, 0 => exact absurd hij.symm h01
    | 0, k + 2 => exact absurd hij (h0k k)
    | k + 2, 0 => exact absurd hij.symm (h0k k)
    | 1, k + 2 => exact absurd hij (h1k k)
    | k + 2, 1 => exact absurd hij.symm (h1k k)
    | k₁ + 2, k₂ + 2 => exact congrArg (· + 2) (hkk k₁ k₂ hij)
  refine ⟨v, F, hv_seq_inj,
    fun | 0 => hv₀_ud.1 | 1 => hv₁_ud.1 | k + 2 => haltonCoord_mem_Icc k,
    fun | 0 => hv₀_inj | 1 => hv₁_inj | k + 2 => injective_haltonCoord k,
    fun | 0 => isNaturallyContinuous_fract_nat_mul_sqrt_two
        | 1 => isNaturallyContinuous_fract_fract_nat_mul_sqrt_two_add_one_div
        | k + 2 => isNaturallyContinuous_haltonCoord k,
    continuous_const.max (continuous_id.min continuous_const), strictMonoOn_clamp01,
    fun | 0 => hv₀_ud.2 | 1 => hv₁_ud.2 | k + 2 => (isUniformlyDistributedModOne_haltonCoord k).2,
    fun ⟨d, hd, huc⟩ ↦ hnot_jnc01 ⟨d, hd, huc 0, huc 1⟩⟩

end Papers.arxiv_2205_15365
