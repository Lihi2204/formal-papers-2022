module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: José Pedro Gaivão, "Hausdorff dimension of the exceptional
set of interval piecewise affine contractions", arXiv:2211.14140 (v1,
2022-11-25), https://arxiv.org/abs/2211.14140. Original paper copyright (c) 2022
the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2211_14140.Preliminaries
public import Papers.arxiv_2211_14140.FinitePreimage
public import Papers.arxiv_2211_14140.ItineraryEntropy
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Theorem B: Zero Hausdorff Dimension for Piecewise Contractions (`arXiv:2211.14140v1`)

This module formalizes Theorem B (`thmB`, Sections 1 and 3) of José Pedro Gaivão, *Hausdorff
dimension of the exceptional set of interval piecewise affine contractions*
(`arXiv:2211.14140v1`), proved under standard Lean axioms strictly inside
`namespace Papers.arxiv_2211_14140`:
1. **Local null Hausdorff measure away from singular connections**: for every $d > 0$ and every
   translation parameter $\delta_0 \in \mathbb{R}$ such that $(\Phi, a + \delta_0)$ has no
   singular connections, there exists $\varepsilon > 0$ such that the set of parameters
   $\delta \in B(\delta_0, \varepsilon)$ without singular connections whose compact singular
   preimage trace $Q_{a + \delta}$ is infinite has $d$-dimensional Hausdorff measure $0$.
2. **Theorem B (`thmB`)**: for every $k \ge 2$, every injective iterated function system
   $\Phi = (\phi_1, \dots, \phi_k)$ on $\mathbb{R}$, and every ordered breakpoint tuple
   $a \in \Omega_k$, the set of translation parameters $\delta \in \mathbb{R}$ for which
   $f_{\Phi, a + \delta}$ is not asymptotically periodic has Hausdorff dimension $0$.
3. **Concrete non-vacuity witness**: instantiation of Theorem B on `Dynamics.halfContractionIFS`
   and the single-breakpoint tuple $a = ![0] \in \Omega_2$.

## Main declarations

- `Papers.arxiv_2211_14140.dimH_setOf_not_isAsymptoticallyPeriodic_piecewiseContraction`
- `Papers.arxiv_2211_14140.dimH_setOf_not_isAsymptoticallyPeriodic_halfContractionIFS`

## Source correspondence

- Section 1 & Section 3 (`thmB`, `proof thmB`):
  `dimH_setOf_not_isAsymptoticallyPeriodic_piecewiseContraction`,
  `dimH_setOf_not_isAsymptoticallyPeriodic_halfContractionIFS`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14140

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology MeasureTheory

/-! ### 1. Proof of Theorem B and Concrete Half-Contraction Witness -/

section TheoremB

private lemma hausdorffMeasure_inter_ball_eq_zero_of_not_hasSingularConnection {k : ℕ}
    (hk : 2 ≤ k) {Φ : Fin k → ℝ → ℝ} (hΦ : IsInjectiveIFS Φ)
    {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k) {d : ℝ} (hd : 0 < d) (δ₀ : ℝ)
    (hns₀ : ¬ HasSingularConnection Φ (shiftBreakpoints a δ₀)) :
    ∃ ε : ℝ, 0 < ε ∧
      μH[d] ({δ : ℝ | ¬ HasSingularConnection Φ (shiftBreakpoints a δ) ∧
        ¬ (preimageInCompact Φ (shiftBreakpoints a δ)).Finite} ∩ Metric.ball δ₀ ε) = 0 := by
  classical
  let a₀ := shiftBreakpoints a δ₀
  have ha₀ : a₀ ∈ omegaSimplex k := shiftBreakpoints_mem_omegaSimplex_iff.mpr ha
  let lam := ifsLambda Φ
  have hlam0 : 0 ≤ lam := ifsLambda_nonneg Φ
  have hlam1 : lam < 1 := ifsLambda_lt_one hΦ.isHyperbolicIFS
  have hlamd0 : 0 ≤ lam ^ d := Real.rpow_nonneg hlam0 d
  have hlamd1 : lam ^ d < 1 := Real.rpow_lt_one hlam0 hlam1 hd
  let ρ : ℝ := if lam = 0 then 2 else (1 + (lam ^ d)⁻¹) / 2
  have hρ_gt : 1 < ρ := by
    dsimp [ρ]
    split_ifs with h0
    · norm_num
    · have hpos : 0 < lam ^ d := Real.rpow_pos_of_pos (lt_of_le_of_ne hlam0 (Ne.symm h0)) d
      have hinv : 1 < (lam ^ d)⁻¹ := (one_lt_inv₀ hpos).mpr hlamd1
      linarith
  have hρ_lamd : ρ * lam ^ d < 1 := by
    dsimp [ρ]
    split_ifs with h0
    · rw [h0, Real.zero_rpow hd.ne', mul_zero]; norm_num
    · have hpos : 0 < lam ^ d := Real.rpow_pos_of_pos (lt_of_le_of_ne hlam0 (Ne.symm h0)) d
      have hmul : (1 + (lam ^ d)⁻¹) / 2 * lam ^ d = (lam ^ d + 1) / 2 := by
        field_simp [hpos.ne']
      linarith
  obtain ⟨ε, hε_pos, C, hC_pos, n₀, hcard_le⟩ :=
    exists_pos_eventually_ncard_thickenedItinerarySet_le hk hΦ ha₀ hns₀ hρ_gt
  refine ⟨ε, hε_pos, ?_⟩
  let Z' := {δ : ℝ | ¬ HasSingularConnection Φ (shiftBreakpoints a δ) ∧
    ¬ (preimageInCompact Φ (shiftBreakpoints a δ)).Finite}
  let ι : ℕ → Type := fun n ↦ ↥(thickenedItinerarySet Φ a₀ n ε) × Fin (k - 1)
  have hfin : ∀ n : ℕ, Finite (ι n) := fun n ↦ by
    have : Finite ↥(thickenedItinerarySet Φ a₀ n ε) :=
      (finite_thickenedItinerarySet Φ a₀ n ε).to_subtype
    infer_instance
  let halfW : ℕ → ℝ := fun n ↦ (1 + 2 * ifsRadius Φ) * lam ^ n
  have hhalfW_nn : ∀ n : ℕ, 0 ≤ halfW n := fun n ↦
    mul_nonneg (by linarith [ifsRadius_nonneg hΦ.isHyperbolicIFS]) (pow_nonneg hlam0 n)
  let t : ∀ n : ℕ, ι n → Set ℝ := fun n p ↦
    Set.Icc ((wordMap Φ p.1.1 0 - a p.2) - halfW n) ((wordMap Φ p.1.1 0 - a p.2) + halfW n)
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (2 * halfW n)
  have hr_tendsto : Tendsto r atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 * halfW n) atTop (nhds 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1
      simpa [halfW, mul_assoc] using hpow.const_mul (2 * (1 + 2 * ifsRadius Φ))
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    rwa [ENNReal.ofReal_zero] at hcomp
  have ht_diam : ∀ᶠ n in atTop, ∀ p : ι n, Metric.ediam (t n p) ≤ r n := by
    refine Filter.Eventually.of_forall fun n p ↦ ?_
    rw [Real.ediam_Icc]
    have hlen : ((wordMap Φ p.1.1 0 - a p.2) + halfW n) -
        ((wordMap Φ p.1.1 0 - a p.2) - halfW n) = 2 * halfW n := by ring
    rw [hlen]
  have hst : ∀ᶠ n in atTop, Z' ∩ Metric.ball δ₀ ε ⊆ ⋃ p : ι n, t n p := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn δ ⟨hδZ', hδ_ball⟩ ↦ ?_⟩
    have hdist : |δ - δ₀| < ε := by
      simpa [Metric.mem_ball, Real.dist_eq] using hδ_ball
    have hshift : shiftBreakpoints a δ = shiftBreakpoints a₀ (δ - δ₀) := by
      dsimp [a₀]; rw [shiftBreakpoints_add, add_sub_cancel]
    have hnot_disj :
        ¬ Disjoint (omegaCodingSet Φ a₀ ε) (singularSet (shiftBreakpoints a₀ (δ - δ₀))) := by
      intro hdisj
      have hfinQ := finite_preimageInCompact_of_disjoint_omegaCodingSet hk hΦ ha₀ hdist hdisj
      rw [← hshift] at hfinQ
      exact hδZ'.2 hfinQ
    obtain ⟨x, hxΩ, hxS⟩ := Set.not_disjoint_iff.mp hnot_disj
    rw [← hshift] at hxS
    obtain ⟨i, hi⟩ := mem_singularSet_iff.mp hxS
    rw [shiftBreakpoints_apply] at hi
    have hx_cov := omegaCodingSet_subset_iUnion_Icc hk hΦ.isHyperbolicIFS a₀ ε hn hxΩ
    simp only [Set.mem_iUnion] at hx_cov
    obtain ⟨ω, hω, hxIcc⟩ := hx_cov
    refine Set.mem_iUnion.mpr ⟨(⟨ω, hω⟩, i), Set.mem_Icc.mpr ?_⟩
    rcases Set.mem_Icc.mp hxIcc with ⟨h1, h2⟩
    dsimp [halfW, lam] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  have hle_liminf := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum
    d (Z' ∩ Metric.ball δ₀ ε) r hr_tendsto t ht_diam hst
  let B : ℝ := C * (k - 1 : ℝ) * (2 * (1 + 2 * ifsRadius Φ)) ^ d
  have hsum_bound : ∀ᶠ n in atTop,
      ∑' p : ι n, Metric.ediam (t n p) ^ d ≤ ENNReal.ofReal (B * (ρ * lam ^ d) ^ n) := by
    refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
    have hdiam_eq : ∀ p : ι n, Metric.ediam (t n p) = ENNReal.ofReal (2 * halfW n) := fun p ↦ by
      rw [Real.ediam_Icc]; congr 1; ring
    simp_rw [hdiam_eq]
    have hrpow_ofReal :
        ENNReal.ofReal (2 * halfW n) ^ d = ENNReal.ofReal ((2 * halfW n) ^ d) := by
      rcases (mul_nonneg zero_le_two (hhalfW_nn n)).eq_or_lt with h0 | hpos
      · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hd, Real.zero_rpow hd.ne',
          ENNReal.ofReal_zero]
      · rw [ENNReal.ofReal_rpow_of_pos hpos]
    have hcard_enn :
        (ENat.card (ι n) : ℝ≥0∞) = ENNReal.ofReal (Fintype.card (ι n) : ℝ) := by simp
    rw [ENNReal.tsum_const, hcard_enn, hrpow_ofReal, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard_prod : (Fintype.card (ι n) : ℝ) =
        ((thickenedItinerarySet Φ a₀ n ε).ncard : ℝ) * (k - 1 : ℝ) := by
      dsimp [ι]
      rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hrpow_split :
        (2 * halfW n) ^ d = (2 * (1 + 2 * ifsRadius Φ)) ^ d * (lam ^ d) ^ n := by
      have hfac1 : 0 ≤ 2 * (1 + 2 * ifsRadius Φ) := by
        linarith [ifsRadius_nonneg hΦ.isHyperbolicIFS]
      have hfac2 : 0 ≤ lam ^ n := pow_nonneg hlam0 n
      have hrew : 2 * halfW n = (2 * (1 + 2 * ifsRadius Φ)) * lam ^ n := by dsimp [halfW]; ring
      rw [hrew, Real.mul_rpow hfac1 hfac2, ← Real.rpow_natCast lam n, ← Real.rpow_mul hlam0,
        mul_comm (n : ℝ) d, Real.rpow_mul hlam0, Real.rpow_natCast]
    have hk1_nn : (0 : ℝ) ≤ (k - 1 : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    have hrpow_nn : 0 ≤ (2 * halfW n) ^ d :=
      Real.rpow_nonneg (mul_nonneg zero_le_two (hhalfW_nn n)) d
    calc (Fintype.card (ι n) : ℝ) * (2 * halfW n) ^ d
        = (((thickenedItinerarySet Φ a₀ n ε).ncard : ℝ) * (k - 1 : ℝ)) * (2 * halfW n) ^ d := by
          rw [hcard_prod]
      _ ≤ ((C * ρ ^ n) * (k - 1 : ℝ)) * (2 * halfW n) ^ d := by gcongr; exact hcard_le n hn
      _ = ((C * ρ ^ n) * (k - 1 : ℝ)) * ((2 * (1 + 2 * ifsRadius Φ)) ^ d * (lam ^ d) ^ n) := by
          rw [hrpow_split]
      _ = B * (ρ * lam ^ d) ^ n := by dsimp [B]; rw [mul_pow]; ring
  have hrhs_tendsto :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (B * (ρ * lam ^ d) ^ n)) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ B * (ρ * lam ^ d) ^ n) atTop (nhds 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (by linarith) hlamd0) hρ_lamd
      simpa using hpow.const_mul B
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    rwa [ENNReal.ofReal_zero] at hcomp
  have hliminf_le :
      Filter.liminf (fun n : ℕ ↦ ∑' p : ι n, Metric.ediam (t n p) ^ d) atTop ≤ 0 :=
    (Filter.liminf_le_liminf hsum_bound).trans_eq hrhs_tendsto.liminf_eq
  exact nonpos_iff_eq_zero.mp (hle_liminf.trans hliminf_le)

/-- **Theorem B (`thmB`)**: For every $k \ge 2$, every injective iterated function system
$\Phi = (\phi_1, \dots, \phi_k)$ on $\mathbb{R}$, and every ordered breakpoint tuple
$a \in \Omega_k$, the set of translation parameters $\delta \in \mathbb{R}$ for which
$f_{\Phi, a + \delta}$ is not asymptotically periodic has Hausdorff dimension $0$. -/
theorem dimH_setOf_not_isAsymptoticallyPeriodic_piecewiseContraction {k : ℕ}
    (hk : 2 ≤ k) {Φ : Fin k → ℝ → ℝ} (hΦ : IsInjectiveIFS Φ)
    {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k) :
    dimH {δ : ℝ | ¬ IsAsymptoticallyPeriodic
      (piecewiseContraction Φ (shiftBreakpoints a δ))} = 0 := by
  let E := {δ : ℝ | HasSingularConnection Φ (shiftBreakpoints a δ)}
  let Z' := {δ : ℝ | ¬ HasSingularConnection Φ (shiftBreakpoints a δ) ∧
    ¬ (preimageInCompact Φ (shiftBreakpoints a δ)).Finite}
  have hsub :
      {δ : ℝ | ¬ IsAsymptoticallyPeriodic (piecewiseContraction Φ (shiftBreakpoints a δ))} ⊆
        E ∪ Z' := by
    intro δ hδ
    by_cases hE : HasSingularConnection Φ (shiftBreakpoints a δ)
    · exact Or.inl hE
    · exact Or.inr ⟨hE, fun hfin ↦ hδ (isAsymptoticallyPeriodic_of_finite_preimageInCompact hk hΦ
        (shiftBreakpoints_mem_omegaSimplex_iff.mpr ha) hE hfin)⟩
  have hdimE : dimH E = 0 :=
    (countable_setOf_hasSingularConnection hk hΦ.isHyperbolicIFS a).dimH_zero
  have hdimZ' : dimH Z' = 0 := by
    refine nonpos_iff_eq_zero.mp (dimH_le fun d hd ↦ ?_)
    by_contra hd0
    have hd_ne : d ≠ 0 := fun h ↦ hd0 (by simp [h])
    have hd_pos : 0 < (d : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd_ne)
    have hloc : ∀ δ₀ ∈ Z', ∃ U ∈ nhdsWithin δ₀ Z', μH[(d : ℝ)] U = 0 := by
      intro δ₀ hδ₀
      obtain ⟨ε, hε_pos, hμ0⟩ :=
        hausdorffMeasure_inter_ball_eq_zero_of_not_hasSingularConnection hk hΦ ha hd_pos δ₀ hδ₀.1
      exact ⟨Z' ∩ Metric.ball δ₀ ε,
        inter_mem_nhdsWithin Z' (Metric.ball_mem_nhds δ₀ hε_pos), hμ0⟩
    choose! U hU_nhds hU_zero using hloc
    obtain ⟨S, hSZ', hS_count, hS_cov⟩ := TopologicalSpace.countable_cover_nhdsWithin hU_nhds
    have hμZ' : μH[(d : ℝ)] Z' = 0 :=
      measure_mono_null hS_cov
        ((measure_biUnion_null_iff hS_count).mpr fun δ₀ hδ₀ ↦ hU_zero δ₀ (hSZ' hδ₀))
    rw [hμZ'] at hd
    exact ENNReal.zero_ne_top hd
  exact nonpos_iff_eq_zero.mp
    ((dimH_mono hsub).trans_eq (by simp [dimH_union, hdimE, hdimZ']))

/-- Concrete intended-domain instantiation of Theorem B on `Dynamics.halfContractionIFS` and the
single-breakpoint tuple $a = (0) \in \Omega_2$. -/
theorem dimH_setOf_not_isAsymptoticallyPeriodic_halfContractionIFS :
    dimH
      {δ : ℝ | ¬ IsAsymptoticallyPeriodic
        (piecewiseContraction Dynamics.halfContractionIFS
          (shiftBreakpoints (![0] : Fin (2 - 1) → ℝ) δ))} = 0 := by
  refine dimH_setOf_not_isAsymptoticallyPeriodic_piecewiseContraction le_rfl
    isInjectiveIFS_halfContractionIFS ?_
  rw [mem_omegaSimplex_iff]
  intro i j hij
  fin_cases i; fin_cases j
  exact absurd hij (lt_irrefl _)

end TheoremB

end Papers.arxiv_2211_14140
