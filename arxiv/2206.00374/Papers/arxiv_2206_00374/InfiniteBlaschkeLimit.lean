module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo R. Ferreira, "A note on forward
   iteration of inner functions", arXiv:2206.00374 (v1), https://arxiv.org/abs/2206.00374, DOI:
   https://doi.org/10.1112/blms.12779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00374.BlaschkeIteration
public import Papers.arxiv_2206_00374.BoundaryCounterexample

import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Infinite-Blaschke Interior Limit and Bundled Boundary Counterexample for Ferreira's Example

Sharp completion of the interior locally uniform convergence to a genuinely **infinite** Blaschke
product and the bundled `HInftyBanachAlg` boundary counterexample for `\label{thm:ex}` of
G. R. Ferreira, *A note on forward iteration of inner functions* (`arXiv:2206.00374`), bridging
`Papers.arxiv_2206_00374.BlaschkeIteration` and
`Papers.arxiv_2206_00374.BoundaryCounterexample`.

## Main declarations

- `Papers.arxiv_2206_00374.tendstoLocallyUniformlyOn_ferreira_infinite_blaschke`: for every
  sequence `r : ℕ → ℝ`
  with `r n ∈ (0, 1)` and `∑ (1 - r n) < ∞`, the forward iterates
  `forwardComp (ferreiraStepMap r)` converge locally uniformly on `Metric.ball (0 : ℂ) 1` to an
  origin-fixing Blaschke element `B : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` whose zero set in
  `Metric.ball (0 : ℂ) 1` is infinite (matching line 138 of
  `main.tex`).
- `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_ex_infinite_blaschke`: strengthens
  `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_ex` to produce a bundled infinite
  Blaschke element
  `B : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` satisfying all stated hypotheses of
  `\label{thm:ex}` for which both `forwardComp (ferreiraStepMap r) n 1` and the radial boundary
  limit of `B` at `0 : UnitAddCircle` (`AddCircle.toCircle 0 = 1`) converge to a common unimodular
  value `L` (`HasRadialBoundaryLimitAt B 0 L` and `radialBoundaryValue B 0 = L`).
- `Papers.arxiv_2206_00374.exists_blaschkeForwardIter_tendsto_L1_of_frostman_witness`: explicit
  nontrivial positive witness ($r_n = 1 - 2^{-(n+2)} \ge 3/4$) satisfying all hypotheses and
  conclusions of `Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman` and
  `Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman_of_pos_inf`.
- `Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_tendstoLocallyUniformlyOn`: remark
  following `\label{thm:boundary}` showing that whenever forward iterates of origin-fixing finite
  Blaschke products converge locally uniformly on `Metric.ball (0 : ℂ) 1` to a non-constant limit
  (without assuming $b_n'(0) > 0$, bounded degrees, or the Frostman condition), the limit is a
  Blaschke element `B` and the boundary extensions converge to `radialBoundaryValue B` in
  $L^1(\mathbb{T})$.
- `Papers.arxiv_2206_00374.exists_forwardComp_inner_dichotomy_nonconst_witness`: non-degenerate
  non-constant joint-hypothesis witness ($b_n(z) = z \cdot \frac{r_n - z}{1 - r_n z}$ with
  $r_n = 1 - 2^{-(n+2)}$) for `\label{thmout:class}`, and `\label{lem:id}`.
- `Papers.arxiv_2206_00374.exists_forwardComp_inner_dichotomy_const_witness`: non-degenerate
  constant-zero branch witness ($b_n(z) = z^2$) for `\label{thm:inner}` and `\label{thm:blaschke}`.

## Source correspondence

- `main.tex` (`\label{thm:ex}`, lines 131–139, 281–288):
  - Part 1 (locally uniform convergence on `𝔻` to an infinite Blaschke product):
    `Papers.arxiv_2206_00374.tendstoLocallyUniformlyOn_ferreira_infinite_blaschke`.
  - Part 2 (everywhere boundary divergence on `𝕋`): disproved at the bundled infinite-Blaschke
    level by `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_ex_infinite_blaschke`.
- `main.tex` (`\label{thm:boundary}`, lines 119–128):
  - Nontrivial positive witness for the repaired Frostman $L^1$ convergence theorem:
    `Papers.arxiv_2206_00374.exists_blaschkeForwardIter_tendsto_L1_of_frostman_witness`.
  - Remark after `\label{thm:boundary}` (lines 126–128):
    `Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_tendstoLocallyUniformlyOn`.
- `main.tex`:
  - Non-degenerate non-constant and constant-zero joint-hypothesis witnesses:
    `Papers.arxiv_2206_00374.exists_forwardComp_inner_dichotomy_nonconst_witness` and
    `Papers.arxiv_2206_00374.exists_forwardComp_inner_dichotomy_const_witness`.

## Formalization Notes

In `main.tex` (`\label{thm:ex}`, lines 131–139), the interior
convergence claim validly yields a genuine infinite Blaschke product `B`
(`Papers.arxiv_2206_00374.tendstoLocallyUniformlyOn_ferreira_infinite_blaschke`), whereas the
second claim that
the boundary extensions diverge at every point of `𝕋` is false as stated without monotonicity of
`(r_n)`: `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_ex_infinite_blaschke`
exhibits an infinite
Blaschke limit `B` whose radial boundary value at `0 : UnitAddCircle` agrees with the convergent
boundary trajectory `B_n(1) → L`.
-/

@[expose] public section

open Complex Set Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2206_00374

section InfiniteBlaschkeLimit

private noncomputable def ferreiraPhase (r : ℕ → ℝ) (n : ℕ) : Circle :=
  if h : ferreiraZero r n = 0 then 1
  else ⟨-(starRingEnd ℂ (ferreiraZero r n) / (‖ferreiraZero r n‖ : ℂ)),
    mem_sphere_zero_iff_norm.mpr (by
      have hpos : 0 < ‖ferreiraZero r n‖ := norm_pos_iff.mpr h
      rw [norm_neg, norm_div, norm_conj, Complex.norm_of_nonneg hpos.le, div_self hpos.ne'])⟩

private noncomputable def ferreiraZeroMultiset (r : ℕ → ℝ) (n : ℕ) : Multiset ℂ :=
  0 ::ₘ {ferreiraZero r n}

private lemma isUnitDiscBlaschkeZeros_ferreiraZeroMultiset {r : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    IsUnitDiscBlaschkeZeros (ferreiraZeroMultiset r n) := by
  rw [ferreiraZeroMultiset, isUnitDiscBlaschkeZeros_cons, isUnitDiscBlaschkeZeros_singleton]
  exact ⟨by simp, mem_ball_zero_iff.mp (ferreiraZero_mem_ball (hr n))⟩

private lemma card_ferreiraZeroMultiset (r : ℕ → ℝ) (n : ℕ) :
    (ferreiraZeroMultiset r n).card = 2 := by
  simp [ferreiraZeroMultiset]

private lemma ferreiraStepMap_eq_blaschkeProduct {r : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (z : ℂ) :
    ferreiraStepMap r n z =
      blaschkeProduct (ferreiraPhase r n) (ferreiraZeroMultiset r n) z := by
  have ha0 : ferreiraZero r n ≠ 0 := ferreiraZero_ne_zero (hr n).1
  have hu : (ferreiraPhase r n : ℂ) =
      -(starRingEnd ℂ (ferreiraZero r n) / (‖ferreiraZero r n‖ : ℂ)) := by
    simp [ferreiraPhase, ha0]
  rw [ferreiraZeroMultiset, blaschkeProduct_cons, blaschkeFactor_zero, blaschkeProduct_singleton,
    hu, blaschkeFactor_def, ferreiraStepMap_def, normalizedBlaschkeFactor_def, ite_eq_right ha0]
  ring

private lemma forwardComp_ferreiraStepMap_eq_blaschkeForwardIter {r : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) :
    forwardComp (ferreiraStepMap r) =
      blaschkeForwardIter (ferreiraPhase r) (ferreiraZeroMultiset r) := by
  ext n z
  induction n generalizing z with
  | zero =>
    rw [forwardComp_zero, blaschkeForwardIter_zero]
    exact ferreiraStepMap_eq_blaschkeProduct hr 0 z
  | succ k ih =>
    rw [forwardComp_succ, blaschkeForwardIter_succ, ih z]
    exact ferreiraStepMap_eq_blaschkeProduct hr (k + 1) _

private lemma exists_blaschkeProduct_card_two_pow {r : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ∃ (v : Circle) (M : Multiset ℂ),
      IsUnitDiscBlaschkeZeros M ∧
      M.card = 2 ^ (n + 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        blaschkeForwardIter (ferreiraPhase r) (ferreiraZeroMultiset r) n z =
          blaschkeProduct v M z := by
  induction n with
  | zero =>
    exact ⟨ferreiraPhase r 0, ferreiraZeroMultiset r 0,
      isUnitDiscBlaschkeZeros_ferreiraZeroMultiset hr 0,
      by simp [card_ferreiraZeroMultiset], fun _ _ ↦ rfl⟩
  | succ k ih =>
    rcases ih with ⟨v, M, hM, hcard, heq⟩
    obtain ⟨v', M', hM', hcard', hcomp⟩ := exists_blaschkeProduct_comp v
      (ferreiraPhase r (k + 1)) hM (isUnitDiscBlaschkeZeros_ferreiraZeroMultiset hr (k + 1))
    refine ⟨v', M', hM', ?_, fun z hz ↦ ?_⟩
    · rw [hcard', hcard, card_ferreiraZeroMultiset, ← pow_succ]
    · rw [blaschkeForwardIter_succ, heq z hz, hcomp z hz]

private lemma infinite_zeroSet_of_tendstoLocallyUniformlyOn_ferreira {r : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hlim : TendstoLocallyUniformlyOn
      (blaschkeForwardIter (ferreiraPhase r) (ferreiraZeroMultiset r))
      (bcfZeroExtend B.1) atTop (ball (0 : ℂ) 1))
    (hnc : ¬ ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend B.1 z = 0) :
    {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ bcfZeroExtend B.1 z = 0}.Infinite := by
  classical
  have hA : ∀ n, IsUnitDiscBlaschkeZeros (ferreiraZeroMultiset r n) :=
    isUnitDiscBlaschkeZeros_ferreiraZeroMultiset hr
  have h0 : ∀ n, blaschkeProduct (ferreiraPhase r n) (ferreiraZeroMultiset r n) 0 = 0 := fun n ↦ by
    rw [← ferreiraStepMap_eq_blaschkeProduct hr n 0, ferreiraStepMap_zero]
  have hZ_union := zeroSet_eq_iUnion_blaschkeForwardIter hA h0 hlim hnc
  have hord_stab := eventually_analyticOrderNatAt_blaschkeForwardIter_eq hA h0 hlim hnc
  have hord_le : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      analyticOrderNatAt (blaschkeForwardIter (ferreiraPhase r) (ferreiraZeroMultiset r) n) z ≤
        analyticOrderNatAt (bcfZeroExtend B.1) z := by
    intro n z hz
    have hmono : Monotone (fun k ↦
        analyticOrderNatAt (blaschkeForwardIter (ferreiraPhase r) (ferreiraZeroMultiset r) k) z) :=
      monotone_nat_of_le_succ fun k ↦ analyticOrderNatAt_blaschkeForwardIter_mono hA h0 k hz
    obtain ⟨N, hN⟩ := (hord_stab z hz).exists_forall_of_atTop
    exact (hmono (le_max_left n N)).trans_eq (hN (max n N) (le_max_right n N))
  intro hfin
  let S : Finset ℂ := hfin.toFinset
  let K : ℕ := ∑ z ∈ S, analyticOrderNatAt (bcfZeroExtend B.1) z
  have hS_sub : (S : Set ℂ) ⊆ ball (0 : ℂ) 1 := fun z hz ↦ (hfin.mem_toFinset.mp hz).1
  obtain ⟨v, M, hM, hcard, hBn_eq⟩ := exists_blaschkeProduct_card_two_pow hr K
  have hcongr_ord : ∀ z ∈ ball (0 : ℂ) 1,
      analyticOrderNatAt (blaschkeForwardIter (ferreiraPhase r) (ferreiraZeroMultiset r) K) z =
        analyticOrderNatAt (blaschkeProduct v M) z := by
    intro z hz
    have hev : blaschkeForwardIter (ferreiraPhase r) (ferreiraZeroMultiset r) K =ᶠ[𝓝 z]
        blaschkeProduct v M :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
        fun w hw ↦ hBn_eq w (ball_subset_closedBall hw)
    rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hev]
  have hsupp : ball (0 : ℂ) 1 ∩ Function.support (fun z ↦
      analyticOrderNatAt (blaschkeForwardIter (ferreiraPhase r) (ferreiraZeroMultiset r) K) z) ⊆
      (S : Set ℂ) := by
    intro z ⟨hzb, hzs⟩
    have hz0 : blaschkeForwardIter (ferreiraPhase r) (ferreiraZeroMultiset r) K z = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero hzs
    have hzZ : z ∈ {w : ℂ | w ∈ ball (0 : ℂ) 1 ∧ bcfZeroExtend B.1 w = 0} := by
      rw [hZ_union]
      exact mem_iUnion.mpr ⟨K, hzb, hz0⟩
    exact Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hzZ)
  have hsum_eq : (∑ z ∈ S,
      analyticOrderNatAt (blaschkeForwardIter (ferreiraPhase r) (ferreiraZeroMultiset r) K) z) =
      2 ^ (K + 1) := by
    rw [← finsum_mem_eq_sum_of_subset _ hsupp hS_sub, finsum_mem_congr rfl hcongr_ord,
      finsum_analyticOrderNatAt_blaschkeProduct v hM, hcard]
  have hle_K : 2 ^ (K + 1) ≤ K := by
    rw [← hsum_eq]
    exact Finset.sum_le_sum fun z hz ↦ hord_le K z (hS_sub (Finset.mem_coe.mpr hz))
  have hlt_K : K < 2 ^ (K + 1) :=
    (Nat.lt_succ_self K).trans (Nat.lt_two_pow_self (n := K + 1))
  exact not_lt_of_ge hle_K hlt_K

/-- Interior infinite-Blaschke convergence for Ferreira step maps: for any sequence `r : ℕ → ℝ`
in `(0, 1)` with `∑ (1 - r n) < ∞`, there exists a Blaschke element
`B : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` fixing the origin with infinitely many zeros in
`Metric.ball (0 : ℂ) 1` such that `forwardComp (ferreiraStepMap r)` converges locally uniformly on
`Metric.ball (0 : ℂ) 1` to `bcfZeroExtend B.1`. -/
theorem tendstoLocallyUniformlyOn_ferreira_infinite_blaschke {r : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) (hsum : Summable (fun n ↦ 1 - r n)) :
    ∃ B : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement B ∧
      {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ bcfZeroExtend B.1 z = 0}.Infinite ∧
      B.1 ⟨0, mem_ball_self zero_lt_one⟩ = 0 ∧
      TendstoLocallyUniformlyOn (forwardComp (ferreiraStepMap r)) (bcfZeroExtend B.1) atTop
        (ball (0 : ℂ) 1) := by
  obtain ⟨B₀, _, _, hB₀_zero, _, hB₀_nc, hloc₀⟩ :=
    tendstoLocallyUniformlyOn_ferreira_forwardComp hr hsum
  have hiter_eq := forwardComp_ferreiraStepMap_eq_blaschkeForwardIter hr
  have hloc_bl : TendstoLocallyUniformlyOn
      (blaschkeForwardIter (ferreiraPhase r) (ferreiraZeroMultiset r)) B₀ atTop (ball (0 : ℂ) 1) :=
    hiter_eq ▸ hloc₀
  have hA : ∀ n, IsUnitDiscBlaschkeZeros (ferreiraZeroMultiset r n) :=
    isUnitDiscBlaschkeZeros_ferreiraZeroMultiset hr
  have h0 : ∀ n, blaschkeProduct (ferreiraPhase r n) (ferreiraZeroMultiset r n) 0 = 0 := fun n ↦ by
    rw [← ferreiraStepMap_eq_blaschkeProduct hr n 0, ferreiraStepMap_zero]
  obtain ⟨hB₀_bh, hconst_or_bl⟩ := blaschkeForwardIter_const_or_isBlaschkeElement hA h0 hloc_bl
  have hnot_zero : ¬ ∀ z ∈ ball (0 : ℂ) 1, B₀ z = 0 := fun hz ↦
    hB₀_nc fun z hzb ↦ (hz z hzb).trans hB₀_zero.symm
  have hB_bl : IsBlaschkeElement (toHInftyBanachAlg hB₀_bh) :=
    hconst_or_bl.resolve_left hnot_zero
  let B : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hB₀_bh
  have hloc_B : TendstoLocallyUniformlyOn (forwardComp (ferreiraStepMap r)) (bcfZeroExtend B.1)
      atTop (ball (0 : ℂ) 1) :=
    hloc₀.congr_right fun z hz ↦ by rw [bcfZeroExtend_of_mem B.1 hz, coe_toHInftyBanachAlg_apply]
  have hnc_B : ¬ ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend B.1 z = 0 := fun hz ↦
    hnot_zero fun z hzb ↦ by
      have h1 := hz z hzb
      rwa [bcfZeroExtend_of_mem B.1 hzb, coe_toHInftyBanachAlg_apply] at h1
  refine ⟨B, hB_bl,
    infinite_zeroSet_of_tendstoLocallyUniformlyOn_ferreira hr (hiter_eq ▸ hloc_B) hnc_B,
    by rw [coe_toHInftyBanachAlg_apply, hB₀_zero], hloc_B⟩

/-- Bundled infinite-Blaschke boundary counterexample for forward-iterated Ferreira step maps:
there exist a sequence `r : ℕ → ℝ` in `(0, 1)` with `∑ (1 - r n) < ∞` and
`∑ (1 - r n) log (1 / (1 - r n)) = ∞`, an origin-fixing Blaschke element
`B : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` with infinitely many zeros in
`Metric.ball (0 : ℂ) 1`, and a unimodular boundary value `L : ℂ` (`‖L‖ = 1`) such that
`forwardComp (ferreiraStepMap r)` converges locally uniformly on `Metric.ball (0 : ℂ) 1` to
`bcfZeroExtend B.1`, while at `0 : UnitAddCircle` (`AddCircle.toCircle 0 = 1`) both
`forwardComp (ferreiraStepMap r) n 1 → L` and `HasRadialBoundaryLimitAt B 0 L`
(hence `radialBoundaryValue B 0 = L`) hold. -/
theorem exists_counterexample_ferreira_thm_ex_infinite_blaschke :
    ∃ (r : ℕ → ℝ) (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (L : ℂ),
      ‖L‖ = 1 ∧
      (∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) ∧
      Summable (fun n ↦ 1 - r n) ∧
      ¬ Summable (fun n ↦ (1 - r n) * Real.log (1 / (1 - r n))) ∧
      IsBlaschkeElement B ∧
      {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ bcfZeroExtend B.1 z = 0}.Infinite ∧
      B.1 ⟨0, mem_ball_self zero_lt_one⟩ = 0 ∧
      TendstoLocallyUniformlyOn (forwardComp (ferreiraStepMap r)) (bcfZeroExtend B.1) atTop
        (ball (0 : ℂ) 1) ∧
      Tendsto (fun n ↦ forwardComp (ferreiraStepMap r) n 1) atTop (𝓝 L) ∧
      HasRadialBoundaryLimitAt B (0 : UnitAddCircle) L ∧
      radialBoundaryValue B (0 : UnitAddCircle) = L := by
  obtain ⟨r, B₀, L, hL_norm, hr_mem, hr_sum, hr_nsum, hloc₀, hL_tend, hrad₀⟩ :=
    exists_counterexample_ferreira_thm_ex
  obtain ⟨B, hB_bl, hB_inf, hB_zero, hloc_B⟩ :=
    tendstoLocallyUniformlyOn_ferreira_infinite_blaschke hr_mem hr_sum
  have hB_eq : ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend B.1 z = B₀ z := fun z hz ↦
    tendsto_nhds_unique (hloc_B.tendsto_at hz) (hloc₀.tendsto_at hz)
  have hrad_B : HasRadialBoundaryLimitAt B (0 : UnitAddCircle) L := by
    rw [hasRadialBoundaryLimitAt_iff]
    refine hrad₀.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    have hρ_mem : (ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ.1.le]
      exact hρ.2
    rw [AddCircle.toCircle_zero, Circle.coe_one, mul_one]
    exact (hB_eq (ρ : ℂ) hρ_mem).symm
  exact ⟨r, B, L, hL_norm, hr_mem, hr_sum, hr_nsum, hB_bl, hB_inf, hB_zero, hloc_B, hL_tend,
    hrad_B, hrad_B.radialBoundaryValue_eq⟩

/-- Nontrivial positive witness satisfying all hypotheses (and conclusions) of
`Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman` and
`Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman_of_pos_inf` with
$b_n(z) = z \cdot \frac{r_n - z}{1 - r_n z}$ where $r_n = 1 - 2^{-(n+2)} \ge \frac{3}{4}$. -/
theorem exists_blaschkeForwardIter_tendsto_L1_of_frostman_witness :
    ∃ (u : ℕ → Circle) (A : ℕ → Multiset ℂ),
      (∀ n, IsUnitDiscBlaschkeZeros (A n)) ∧ (∀ n, blaschkeProduct (u n) (A n) 0 = 0) ∧
      (∀ n, (deriv (blaschkeProduct (u n) (A n)) 0).im = 0 ∧
        (3 / 4 : ℝ) ≤ (deriv (blaschkeProduct (u n) (A n)) 0).re) ∧
      (∀ n, (A n).card - 1 < 2) ∧
      Summable (fun n ↦ 1 - (deriv (blaschkeProduct (u n) (A n)) 0).re) ∧
      Summable (fun n ↦
        (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re) *
          Real.log (1 / (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re))) ∧
      (∃ B : HInftyBanachAlg (ball (0 : ℂ) 1), IsBlaschkeElement B ∧
        TendstoLocallyUniformlyOn (blaschkeForwardIter u A) (bcfZeroExtend B.1) atTop
          (ball (0 : ℂ) 1) ∧
        Tendsto (fun n ↦ ∫ t : UnitAddCircle,
          ‖blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ) - radialBoundaryValue B t‖)
          atTop (𝓝 0)) := by
  let r : ℕ → ℝ := fun n ↦ 1 - (1 / 2 : ℝ) ^ (n + 2)
  have hr_ge : ∀ n, (3 / 4 : ℝ) ≤ r n := fun n ↦ by
    have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
      rw [pow_add]; norm_num
      have hle : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    dsimp [r]; linarith
  have hr_lt : ∀ n, r n < 1 := fun n ↦ by
    dsimp [r]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 2)]
  let u : ℕ → Circle := fun _ ↦ -1
  let A : ℕ → Multiset ℂ := fun n ↦ 0 ::ₘ {(r n : ℂ)}
  have hinfo := fun n ↦ deriv_zero_normalizedPair (by linarith [hr_ge n] : 0 < r n) (hr_lt n)
  have hA : ∀ n, IsUnitDiscBlaschkeZeros (A n) := fun n ↦ (hinfo n).1
  have h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0 := fun n ↦ by rw [(hinfo n).2.1 0, zero_mul]
  have hd : ∀ n, deriv (blaschkeProduct (u n) (A n)) 0 = (r n : ℂ) := fun n ↦ (hinfo n).2.2
  have hsum1 : Summable (fun n ↦ 1 - (deriv (blaschkeProduct (u n) (A n)) 0).re) := by
    have hgeom : Summable (fun n ↦ (1 / 2 : ℝ) ^ (n + 2)) :=
      (summable_nat_add_iff 2).mpr summable_geometric_two
    exact hgeom.congr fun n ↦ by rw [hd n, Complex.ofReal_re]; dsimp [r]; ring
  have hsumF : Summable (fun n ↦
      (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re) *
        Real.log (1 / (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re))) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
      ((summable_nat_add_iff 2).mpr (summable_pow_mul_geometric_of_norm_lt_one (k := 1)
        (r := 1 / 2) (by norm_num)))
    · rw [hd n, Complex.ofReal_re, show 1 - r n = (1 / 2 : ℝ) ^ (n + 2) by dsimp [r]; ring]
      exact mul_nonneg (by positivity)
        (Real.log_nonneg ((one_le_div (by positivity)).mpr (by
          have : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith)))
    · rw [hd n, Complex.ofReal_re, show 1 - r n = (1 / 2 : ℝ) ^ (n + 2) by dsimp [r]; ring,
        show (1 : ℝ) / (1 / 2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ (n + 2) by simp,
        Real.log_pow, Nat.cast_add, Nat.cast_ofNat]
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      rw [mul_comm, pow_one]
      have h1 : (((n : ℝ) + 2) * Real.log 2) ≤ (n : ℝ) + 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hder : ∀ n, (deriv (blaschkeProduct (u n) (A n)) 0).im = 0 ∧
      (3 / 4 : ℝ) ≤ (deriv (blaschkeProduct (u n) (A n)) 0).re := fun n ↦ by
    rw [hd n]; exact ⟨Complex.ofReal_im _, by simpa using hr_ge n⟩
  have hdeg : ∀ n, (A n).card - 1 < 2 := fun n ↦ by simp [A]
  obtain ⟨_, B, hB_bl, hB_loc, hB_L1⟩ :=
    blaschkeForwardIter_tendsto_L1_of_frostman_of_pos_inf (by norm_num : (0 : ℝ) < 3 / 4)
      hA h0 hder hdeg hsumF
  exact ⟨u, A, hA, h0, hder, hdeg, hsum1, hsumF, B, hB_bl, hB_loc, hB_L1⟩

private lemma exists_finiteBlaschke_eq_blaschkeForwardIter_aux
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n)) (n : ℕ) :
    ∃ (v : Circle) (M : Multiset ℂ),
      IsUnitDiscBlaschkeZeros M ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, blaschkeForwardIter u A n z = blaschkeProduct v M z := by
  induction n with
  | zero => exact ⟨u 0, A 0, hA 0, fun _ _ ↦ rfl⟩
  | succ k ih =>
    rcases ih with ⟨v, M, hM, heq⟩
    obtain ⟨v', M', hM', _, hcomp⟩ := exists_blaschkeProduct_comp v (u (k + 1)) hM (hA (k + 1))
    exact ⟨v', M', hM', fun z hz ↦ by rw [blaschkeForwardIter_succ, heq z hz, hcomp z hz]⟩

private lemma radialBoundaryValue_finiteBlaschke_eq_aux {v : Circle} {N : Multiset ℂ}
    (hN : IsUnitDiscBlaschkeZeros N) (t : UnitAddCircle) :
    radialBoundaryValue (finiteBlaschkeHInfty v (isUnitDiscBlaschkeZeros_iff.mp hN)) t =
      blaschkeProduct v N (AddCircle.toCircle t : ℂ) := by
  have hmem : (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  exact (hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt
    (isBoundedHolomorphicOn_blaschkeProduct v (isUnitDiscBlaschkeZeros_iff.mp hN))
    (analyticOnNhd_blaschkeProduct_closedBall v hN _ hmem).continuousAt).radialBoundaryValue_eq

/-- Boundary $L^1(\mathbb{T})$ convergence from locally uniform convergence alone: without assuming
positive origin derivatives, uniformly bounded degrees, or the Frostman condition, if forward
iterates of origin-fixing finite Blaschke products converge locally uniformly on
`Metric.ball (0 : ℂ) 1` to a non-constant limit `B₀`, then there exists a Blaschke element
`B : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` such that `blaschkeForwardIter u A` converges locally
uniformly on `Metric.ball (0 : ℂ) 1` to `bcfZeroExtend B.1` and the boundary extensions converge in
$L^1(\mathbb{T})$ to `radialBoundaryValue B`. -/
theorem blaschkeForwardIter_tendsto_L1_of_tendstoLocallyUniformlyOn
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ} {B₀ : ℂ → ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n))
    (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0)
    (hlim : TendstoLocallyUniformlyOn (blaschkeForwardIter u A) B₀ atTop (ball (0 : ℂ) 1))
    (hnc : ¬ ∀ z ∈ ball (0 : ℂ) 1, B₀ z = 0) :
    ∃ B : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement B ∧
      TendstoLocallyUniformlyOn (blaschkeForwardIter u A) (bcfZeroExtend B.1) atTop
        (ball (0 : ℂ) 1) ∧
      Tendsto (fun n ↦ ∫ t : UnitAddCircle,
        ‖blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ) - radialBoundaryValue B t‖)
        atTop (𝓝 0) := by
  classical
  obtain ⟨hB_bh, hconst_or_bl⟩ := blaschkeForwardIter_const_or_isBlaschkeElement hA h0 hlim
  have hB_bl : IsBlaschkeElement (toHInftyBanachAlg hB_bh) := hconst_or_bl.resolve_left hnc
  let B : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hB_bh
  have hloc_B : TendstoLocallyUniformlyOn (blaschkeForwardIter u A) (bcfZeroExtend B.1) atTop
      (ball (0 : ℂ) 1) :=
    hlim.congr_right fun z hz ↦ by rw [bcfZeroExtend_of_mem B.1 hz]; rfl
  choose v N hN hBn_eq using fun n ↦ exists_finiteBlaschke_eq_blaschkeForwardIter_aux (u := u) hA n
  let F : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1) :=
    fun n ↦ finiteBlaschkeHInfty (v n) (isUnitDiscBlaschkeZeros_iff.mp (hN n))
  have hF_loc : TendstoLocallyUniformlyOn (fun n z ↦ bcfZeroExtend (F n).1 z) (bcfZeroExtend B.1)
      atTop (ball (0 : ℂ) 1) :=
    hloc_B.congr fun n z hz ↦ by
      rw [bcfZeroExtend_of_mem (F n).1 hz, coe_finiteBlaschkeHInfty_apply]
      exact hBn_eq n z (ball_subset_closedBall hz)
  have hL1_lim :=
    PaperLib.Complex.tendsto_integral_norm_sub_of_tendstoLocallyUniformlyOn_isInnerElement
      (fun n ↦ isInnerElement_finiteBlaschkeHInfty (v n) _) hB_bl.isInnerElement hF_loc
  refine ⟨B, hB_bl, hloc_B, hL1_lim.congr fun n ↦ integral_congr_ae
    (Eventually.of_forall fun t ↦ ?_)⟩
  dsimp only
  rw [(radialBoundaryValue_finiteBlaschke_eq_aux (hN n) t).trans
    (hBn_eq n _ (by rw [mem_closedBall_zero_iff, Circle.norm_coe])).symm]

/-- Non-degenerate non-constant joint-hypothesis witness for forward iteration of origin-fixing
inner functions and finite Blaschke products: the degree-2 Blaschke products
$b_n(z) = z \cdot \frac{r_n - z}{1 - r_n z}$ with $r_n = 1 - 2^{-(n+2)} \in [\frac{3}{4}, 1)$
are non-identity inner functions with positive real origin derivatives whose forward iterates
converge locally uniformly on `Metric.ball (0 : ℂ) 1` to a non-zero Blaschke (hence inner) element
`B`, satisfy $\sum_n (1 - \|b_n'(0)\|) < \infty$, and satisfy
$b_n^*(e^{2\pi i t})/e^{2\pi i t} \to 1$ almost everywhere on $\mathbb{T}$. -/
theorem exists_forwardComp_inner_dichotomy_nonconst_witness :
    ∃ (f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)) (B : HInftyBanachAlg (ball (0 : ℂ) 1)),
      ∃ (hf_in : ∀ n, IsInnerElement (f n))
        (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0),
      (∀ n, f n ≠ hInftyCoord) ∧
      (∀ n, (deriv (bcfZeroExtend (f n).1) 0).im = 0 ∧
        0 < (deriv (bcfZeroExtend (f n).1) 0).re) ∧
      TendstoLocallyUniformlyOn
        (fun n z ↦ bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 z)
        (bcfZeroExtend B.1) atTop (ball (0 : ℂ) 1) ∧
      IsBlaschkeElement B ∧
      IsInnerElement B ∧
      (¬ ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend B.1 z = 0) ∧
      Summable (fun n ↦ 1 - ‖deriv (bcfZeroExtend (f n).1) 0‖) ∧
      (∀ᵐ t : UnitAddCircle ∂volume,
        Tendsto (fun n : ℕ ↦ radialBoundaryValue (f n) t / (AddCircle.toCircle t : ℂ))
          atTop (𝓝 1)) := by
  let r : ℕ → ℝ := fun n ↦ 1 - (1 / 2 : ℝ) ^ (n + 2)
  have hr_ge : ∀ n, (3 / 4 : ℝ) ≤ r n := fun n ↦ by
    have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
      rw [pow_add]; norm_num
      have hle : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    dsimp [r]; linarith
  have hr_lt : ∀ n, r n < 1 := fun n ↦ by
    dsimp [r]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 2)]
  let u : ℕ → Circle := fun _ ↦ -1
  let A : ℕ → Multiset ℂ := fun n ↦ 0 ::ₘ {(r n : ℂ)}
  have hinfo := fun n ↦ deriv_zero_normalizedPair (by linarith [hr_ge n] : 0 < r n) (hr_lt n)
  have hA : ∀ n, IsUnitDiscBlaschkeZeros (A n) := fun n ↦ (hinfo n).1
  have h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0 := fun n ↦ by
    rw [(hinfo n).2.1 0, zero_mul]
  have hd : ∀ n, deriv (blaschkeProduct (u n) (A n)) 0 = (r n : ℂ) := fun n ↦ (hinfo n).2.2
  let f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1) :=
    fun n ↦ finiteBlaschkeHInfty (u n) (isUnitDiscBlaschkeZeros_iff.mp (hA n))
  have hf_in : ∀ n, IsInnerElement (f n) :=
    fun n ↦ isInnerElement_finiteBlaschkeHInfty (u n) (isUnitDiscBlaschkeZeros_iff.mp (hA n))
  have hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0 := fun n ↦ by
    rw [coe_finiteBlaschkeHInfty_apply]; exact h0 n
  have hf_ext : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend (f n).1 z =
    blaschkeProduct (u n) (A n) z :=
    fun n z hz ↦ by rw [bcfZeroExtend_of_mem (f n).1 hz, coe_finiteBlaschkeHInfty_apply]
  have hderiv_f : ∀ n, deriv (bcfZeroExtend (f n).1) 0 = (r n : ℂ) := fun n ↦ by
    have hev : bcfZeroExtend (f n).1 =ᶠ[𝓝 (0 : ℂ)] blaschkeProduct (u n) (A n) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) (hf_ext n)
    rw [hev.deriv_eq, hd n]
  have hf_ne_coord : ∀ n, f n ≠ hInftyCoord := fun n heq ↦ by
    have h1 : deriv (bcfZeroExtend (f n).1) 0 = deriv (bcfZeroExtend hInftyCoord.1) 0 := by
      rw [heq]
    have hcoord : deriv (bcfZeroExtend hInftyCoord.1) 0 = 1 := by
      have hev : bcfZeroExtend hInftyCoord.1 =ᶠ[𝓝 (0 : ℂ)] id :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
          fun z hz ↦ by rw [bcfZeroExtend_of_mem hInftyCoord.1 hz]; rfl
      rw [hev.deriv_eq, deriv_id']
    rw [hderiv_f n, hcoord] at h1
    have hr1 : r n = 1 := by exact_mod_cast h1
    linarith [hr_lt n]
  have hf_pos : ∀ n, (deriv (bcfZeroExtend (f n).1) 0).im = 0 ∧
      0 < (deriv (bcfZeroExtend (f n).1) 0).re := fun n ↦ by
    rw [hderiv_f n]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; linarith [hr_ge n]⟩
  have hsumF : Summable (fun n ↦
      (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re) *
        Real.log (1 / (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re))) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
      ((summable_nat_add_iff 2).mpr (summable_pow_mul_geometric_of_norm_lt_one (k := 1)
        (r := 1 / 2) (by norm_num)))
    · rw [hd n, Complex.ofReal_re, show 1 - r n = (1 / 2 : ℝ) ^ (n + 2) by dsimp [r]; ring]
      exact mul_nonneg (by positivity)
        (Real.log_nonneg ((one_le_div (by positivity)).mpr (by
          have : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith)))
    · rw [hd n, Complex.ofReal_re, show 1 - r n = (1 / 2 : ℝ) ^ (n + 2) by dsimp [r]; ring,
        show (1 : ℝ) / (1 / 2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ (n + 2) by simp,
        Real.log_pow, Nat.cast_add, Nat.cast_ofNat]
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      rw [mul_comm, pow_one]
      have h1 : (((n : ℝ) + 2) * Real.log 2) ≤ (n : ℝ) + 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hder : ∀ n, (deriv (blaschkeProduct (u n) (A n)) 0).im = 0 ∧
      (3 / 4 : ℝ) ≤ (deriv (blaschkeProduct (u n) (A n)) 0).re := fun n ↦ by
    rw [hd n]; exact ⟨Complex.ofReal_im _, by simpa using hr_ge n⟩
  have hdeg : ∀ n, (A n).card - 1 < 2 := fun n ↦ by simp [A]
  obtain ⟨_, B, hB_bl, hB_loc, _⟩ :=
    blaschkeForwardIter_tendsto_L1_of_frostman_of_pos_inf (by norm_num : (0 : ℝ) < 3 / 4)
      hA h0 hder hdeg hsumF
  have hfc_eq : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 z =
        blaschkeForwardIter u A n z := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [bcfZeroExtend_forwardCompHInfty_of_mem _ _ _ 0 hz, forwardComp_zero,
        blaschkeForwardIter_zero, hf_ext 0 z hz]
    | succ k ih =>
      intro z hz
      have hmem_k : blaschkeForwardIter u A k z ∈ ball (0 : ℂ) 1 := by
        rw [← ih z hz, bcfZeroExtend_of_mem _ hz]
        exact PaperLib.Complex.mapsTo_ball_of_norm_le_one_apply_zero
          (norm_forwardCompHInfty_le_one f (fun j ↦ (hf_in j).1) hf0 k)
          (coe_forwardCompHInfty_zero_apply f (fun j ↦ (hf_in j).1) hf0 k) ⟨z, hz⟩
      rw [bcfZeroExtend_forwardCompHInfty_of_mem _ _ _ (k + 1) hz, forwardComp_succ,
        ← bcfZeroExtend_forwardCompHInfty_of_mem f (fun j ↦ (hf_in j).1) hf0 k hz, ih z hz,
        blaschkeForwardIter_succ, hf_ext (k + 1) _ hmem_k]
  have hloc_f : TendstoLocallyUniformlyOn
      (fun n z ↦ bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 z)
      (bcfZeroExtend B.1) atTop (ball (0 : ℂ) 1) :=
    hB_loc.congr fun n z hz ↦ (hfc_eq n z hz).symm
  have hB_in : IsInnerElement B := hB_bl.isInnerElement
  have hsum_norm : Summable (fun n ↦ 1 - ‖deriv (bcfZeroExtend (f n).1) 0‖) :=
    (isInnerElement_of_tendstoLocallyUniformlyOn_forwardCompHInfty hf_in hf0 hloc_f).2.mp hB_in
  have hB_nc : ¬ ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend B.1 z = 0 := fun hzero ↦ by
    have hB0 : B = 0 := by
      apply Subtype.ext; ext z
      change B.1 z = 0
      rw [← bcfZeroExtend_of_mem B.1 z.2, hzero z.1 z.2]
    exact not_isInnerElement_zero (hB0 ▸ hB_in)
  have hB_zero : bcfZeroExtend B.1 0 = 0 := by
    have ht := hloc_f.tendsto_at (mem_ball_self zero_lt_one)
    have hconst : (fun n ↦ bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 0) =
        fun _ ↦ (0 : ℂ) := funext fun n ↦ by
      rw [bcfZeroExtend_of_mem _ (mem_ball_self zero_lt_one),
        coe_forwardCompHInfty_zero_apply]
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hB_nc0 : ¬ ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend B.1 z = bcfZeroExtend B.1 0 := fun hconst ↦
    hB_nc fun z hz ↦ (hconst z hz).trans hB_zero
  have hae_ratio := ae_tendsto_radialBoundaryValue_div_toCircle_one hf_in hf0 hf_pos hloc_f hB_nc0
  exact ⟨f, B, hf_in, hf0, hf_ne_coord, hf_pos, hloc_f, hB_bl, hB_in, hB_nc, hsum_norm, hae_ratio⟩

/-- Non-degenerate constant-zero branch witness for forward iteration of origin-fixing inner
functions and finite Blaschke products: taking the constant degree-2 Blaschke sequence
$b_n(z) = z^2$, each $f_n$ is a non-zero, non-identity inner function fixing $0$, the forward
iterates $B_n(z) = z^{2^{n+1}}$ converge locally uniformly on `Metric.ball (0 : ℂ) 1` to $0$, and
$\sum_n (1 - \|f_n'(0)\|) = \sum_n 1 = +\infty$. -/
theorem exists_forwardComp_inner_dichotomy_const_witness :
    ∃ (f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)),
      ∃ (hf_in : ∀ n, IsInnerElement (f n))
        (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0),
      (∀ n, f n ≠ 0) ∧
      (∀ n, f n ≠ hInftyCoord) ∧
      TendstoLocallyUniformlyOn
        (fun n z ↦ bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 z)
        (fun _ ↦ (0 : ℂ)) atTop (ball (0 : ℂ) 1) ∧
      ¬ Summable (fun n ↦ 1 - ‖deriv (bcfZeroExtend (f n).1) 0‖) := by
  let A : Multiset ℂ := 0 ::ₘ {0}
  have hA : IsUnitDiscBlaschkeZeros A := by
    rw [isUnitDiscBlaschkeZeros_cons, isUnitDiscBlaschkeZeros_singleton]
    simp
  have hsq : ∀ z : ℂ, blaschkeProduct (1 : Circle) A z = z ^ 2 := fun z ↦ by
    rw [blaschkeProduct_cons, blaschkeFactor_zero, blaschkeProduct_singleton,
      blaschkeFactor_zero, Circle.coe_one, one_mul, sq]
  let g : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    finiteBlaschkeHInfty (1 : Circle) (isUnitDiscBlaschkeZeros_iff.mp hA)
  let f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1) := fun _ ↦ g
  have hf_in : ∀ n, IsInnerElement (f n) :=
    fun _ ↦ isInnerElement_finiteBlaschkeHInfty (1 : Circle) (isUnitDiscBlaschkeZeros_iff.mp hA)
  have hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0 := fun _ ↦ by
    rw [coe_finiteBlaschkeHInfty_apply, hsq 0]; norm_num
  have hf_ne_zero : ∀ n, f n ≠ 0 := fun n h ↦ not_isInnerElement_zero (h ▸ hf_in n)
  have hf_ne_coord : ∀ n, f n ≠ hInftyCoord := fun n heq ↦ by
    have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by norm_num)]
      norm_num
    have hv := congrArg (fun h : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ h.1 ⟨((1 / 2 : ℝ) : ℂ), hhalf⟩)
      heq
    change g.1 ⟨((1 / 2 : ℝ) : ℂ), hhalf⟩ = ((1 / 2 : ℝ) : ℂ) at hv
    rw [coe_finiteBlaschkeHInfty_apply, hsq] at hv
    have hv_re := congrArg Complex.re hv
    norm_num at hv_re
  have hfc_pow : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 z = z ^ (2 ^ (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [bcfZeroExtend_forwardCompHInfty_of_mem _ _ _ 0 hz, forwardComp_zero,
        bcfZeroExtend_of_mem (f 0).1 hz, coe_finiteBlaschkeHInfty_apply, hsq z, pow_one]
    | succ k ih =>
      intro z hz
      have hmem_k : z ^ (2 ^ (k + 1)) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_pow]
        exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by positivity)
      rw [bcfZeroExtend_forwardCompHInfty_of_mem _ _ _ (k + 1) hz, forwardComp_succ,
        ← bcfZeroExtend_forwardCompHInfty_of_mem f (fun j ↦ (hf_in j).1) hf0 k hz, ih z hz,
        bcfZeroExtend_of_mem (f (k + 1)).1 hmem_k, coe_finiteBlaschkeHInfty_apply, hsq,
        ← pow_mul, ← pow_succ]
  have hloc : TendstoLocallyUniformlyOn
      (fun n z ↦ bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 z)
      (fun _ ↦ (0 : ℂ)) atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_comp
    by_cases hKe : K = ∅
    · rw [hKe]; exact tendstoUniformlyOn_empty
    · obtain ⟨z₀, hz₀, hmax⟩ :=
        hK_comp.exists_isMaxOn (Set.nonempty_iff_ne_empty.mpr hKe) continuous_norm.continuousOn
      have hr_nn : 0 ≤ ‖z₀‖ := norm_nonneg z₀
      have hr_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hK_sub hz₀)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
      filter_upwards [(Metric.tendsto_nhds.mp ht) ε hε] with n hn z hz
      rw [hfc_pow n z (hK_sub hz), dist_zero_left, norm_pow]
      have h1 : ‖z‖ ^ (2 ^ (n + 1)) ≤ ‖z₀‖ ^ (2 ^ (n + 1)) :=
        pow_le_pow_left₀ (norm_nonneg z) (hmax hz) _
      have h2 : ‖z₀‖ ^ (2 ^ (n + 1)) ≤ ‖z₀‖ ^ n :=
        pow_le_pow_of_le_one hr_nn hr_lt.le ((Nat.lt_succ_self n).trans
          (Nat.lt_two_pow_self (n := n + 1))).le
      have h3 : ‖z₀‖ ^ n < ε := by
        have hlt := hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nn n)] at hlt
        exact hlt
      exact (h1.trans h2).trans_lt h3
  have hnsum : ¬ Summable (fun n ↦ 1 - ‖deriv (bcfZeroExtend (f n).1) 0‖) := by
    have hval : (fun n ↦ 1 - ‖deriv (bcfZeroExtend (f n).1) 0‖) = fun _ ↦ (1 : ℝ) := by
      funext n
      have hev : bcfZeroExtend (f n).1 =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 2 :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
          fun z hz ↦ by rw [bcfZeroExtend_of_mem (f n).1 hz, coe_finiteBlaschkeHInfty_apply, hsq z]
      have hd0 : deriv (bcfZeroExtend (f n).1) 0 = 0 := by
        rw [hev.deriv_eq, (hasDerivAt_pow 2 (0 : ℂ)).deriv]
        simp
      rw [hd0, norm_zero, sub_zero]
    rw [hval]
    intro hsum
    have h0' : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero
    norm_num at h0'
  exact ⟨f, hf_in, hf0, hf_ne_zero, hf_ne_coord, hloc, hnsum⟩

end InfiniteBlaschkeLimit

end Papers.arxiv_2206_00374
end
