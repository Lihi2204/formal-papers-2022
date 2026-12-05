module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien, "Erd\"os-R\'enyi
   Poissonized", arXiv:2211.01828, https://arxiv.org/abs/2211.01828. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01828.GiantComponent
public import Papers.arxiv_2211_01828.GiantLimitWalk

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.FunctionalLimit.TimeChange
import PaperLib.Probability.SkorokhodSpace.Convergence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Giant Component Central Limit Theorem (`eq:cltgiant`)

This module formalizes the supercritical giant component central limit theorem from Section 2.2
("Refined estimates — CLT for the giant") of Nicolas Curien's *Erdős–Rényi Poissonized*
(`arXiv:2211.01828`, lines 265–267), building on the fixed-horizon walk limit and giant-start
coupling in `Papers.«arxiv-2211.01828».GiantLimitWalk` and the giant component bounds in
`Papers.«arxiv-2211.01828».GiantComponent`:

For `c > 1` and `0 < ε < β(c) / 2`, setting `β = β(c)` and `c^* = c (1 - β)`:
- The rescaled giant excursion end index `(J^{(n)} - β n) / √n` converges in distribution to
  `B_β / (1 - c^*)` (`eq_clt_giant_end`), where `B` is standard Brownian motion on
  `stdWienerInfinitePi` (`gluedWienerPath`).
- The rescaled giant stack-component size `(J^{(n)} - I^{(n)} - β n) / √n` converges in
  distribution to the same Gaussian limit (`eq_clt_giant_stack_size`).
- The rescaled core giant sub-excursion end index `(\tilde{J}^{(n)} - β n) / √n` and size
  `(\tilde{J}^{(n)} - \tilde{I}^{(n)} - β n) / √n` converge in distribution to the same Gaussian
  limit (`eq_clt_giant_core_end`, `eq_clt_giant_core_subexcursion_size`).
- Squeezing the largest core component between the core giant sub-excursion and stack giant
  excursion yields the `ε`-free CLT for the actual core giant component size
  `(maxComponentSize (coreGraph g) - β n) / √n` (`eq_clt_giant_core_size`).

## Source correspondence

`PoissonER.tex` (lines 251–252, 265–267):
- Equation `eq:cltgiant` (line 266): `eq_clt_giant_end`, `eq_clt_giant_stack_size`,
  `eq_clt_giant_core_end`, `eq_clt_giant_core_subexcursion_size`, `eq_clt_giant_core_size`.
- Fixed-horizon walk convergence, `I^{(n)} → ℐ`, and geometric law of `K_c` (line 265):
  re-exported via `Papers.«arxiv-2211.01828».GiantLimitWalk`.
-/

public section

namespace Papers.arxiv_2211_01828

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal NNReal Finset

/-! ### 1. Walk-Level Giant Index Functionals -/

private noncomputable def walkGiantStart (ε : ℝ) (n : ℕ) (S : ℕ → ℤ) : ℕ :=
  earliestArgminOn S 0 ⌊ε * (n : ℝ)⌋₊

private noncomputable def walkGiantEnd (ε : ℝ) (n : ℕ) (S : ℕ → ℤ) : ℕ :=
  firstHitBelow S (walkGiantStart ε n S) (S (walkGiantStart ε n S) - 1)

private noncomputable def walkCoreGiantStart (ε : ℝ) (n : ℕ) (S : ℕ → ℤ) : ℕ :=
  earliestArgminOn S (walkGiantStart ε n S + 1) ⌊ε * (n : ℝ)⌋₊

private noncomputable def walkCoreGiantEnd (ε : ℝ) (n : ℕ) (S : ℕ → ℤ) : ℕ :=
  firstHitBelow S (walkCoreGiantStart ε n S) (S (walkCoreGiantStart ε n S) - 1)

private lemma measurable_walkGiantStart (ε : ℝ) (n : ℕ) : Measurable (walkGiantStart ε n) :=
  measurable_earliestArgminOn (fun k ↦ measurable_pi_apply k) measurable_const measurable_const

private lemma measurable_walkGiantEnd (ε : ℝ) (n : ℕ) : Measurable (walkGiantEnd ε n) :=
  measurable_firstHitBelow (fun k ↦ measurable_pi_apply k) (measurable_walkGiantStart ε n)
    ((measurable_eval_at (fun k ↦ measurable_pi_apply k) (measurable_walkGiantStart ε n)).sub
      measurable_const)

private lemma measurable_walkCoreGiantStart (ε : ℝ) (n : ℕ) :
    Measurable (walkCoreGiantStart ε n) :=
  measurable_earliestArgminOn (fun k ↦ measurable_pi_apply k)
    ((measurable_walkGiantStart ε n).add measurable_const) measurable_const

private lemma measurable_walkCoreGiantEnd (ε : ℝ) (n : ℕ) :
    Measurable (walkCoreGiantEnd ε n) :=
  measurable_firstHitBelow (fun k ↦ measurable_pi_apply k) (measurable_walkCoreGiantStart ε n)
    ((measurable_eval_at (fun k ↦ measurable_pi_apply k) (measurable_walkCoreGiantStart ε n)).sub
      measurable_const)

/-! ### 2. Analytic Drift Linearization Around `β(c)` -/

private lemma fluidDrift_ge_secant_Icc {c ε t : ℝ} (hc : 1 < c)
    (hε : ε < giantFraction c) (ht1 : ε ≤ t) (ht2 : t ≤ giantFraction c) :
    (fluidDrift c ε / (giantFraction c - ε)) * (giantFraction c - t) ≤ fluidDrift c t := by
  set β := giantFraction c
  have hgap : 0 < β - ε := sub_pos.mpr hε
  set s : ℝ := (β - t) / (β - ε)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht2) hgap.le
  have hs1 : s ≤ 1 := (div_le_one hgap).mpr (by linarith)
  have hconv := convexOn_exp.2 (Set.mem_univ (-c * ε)) (Set.mem_univ (-c * β))
    hs0 (sub_nonneg.mpr hs1) (by ring : s + (1 - s) = 1)
  have harg : s • (-c * ε) + (1 - s) • (-c * β) = -c * t := by
    simp only [smul_eq_mul, s]; field_simp [hgap.ne']; ring
  have ht_eq : s * ε + (1 - s) * β = t := by dsimp only [s]; field_simp [hgap.ne']; ring
  rw [harg, smul_eq_mul, smul_eq_mul] at hconv
  have hβ0 : fluidDrift c β = 0 := fluidDrift_giantFraction hc
  have hlin : (fluidDrift c ε / (β - ε)) * (β - t) = s * fluidDrift c ε := by
    dsimp only [s]; field_simp [hgap.ne']
  rw [hlin, fluidDrift_def, fluidDrift_def]
  rw [fluidDrift_def] at hβ0
  nlinarith

private lemma exp_sub_one_add_bounds {u : ℝ} (hu : u ≤ 1 / 2) :
    0 ≤ Real.exp u - (1 + u) ∧ Real.exp u - (1 + u) ≤ 2 * u ^ 2 := by
  have hlo : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h1u_pos : 0 < 1 - u := by linarith
  have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
    have h1 : 1 - u ≤ (Real.exp u)⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-u)]
    exact (le_inv_comm₀ (Real.exp_pos u) h1u_pos).mpr h1
  have hdiff : (1 - u)⁻¹ - (1 + u) = u ^ 2 / (1 - u) := by
    field_simp [h1u_pos.ne']; ring
  have hdiv : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by
    rw [div_le_iff₀ h1u_pos]; nlinarith [sq_nonneg u]
  exact ⟨by linarith, by linarith⟩

private lemma pow_one_sub_exp_gap {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (k : ℕ) :
    0 ≤ Real.exp (-(k : ℝ) * x) - (1 - x) ^ k ∧
      Real.exp (-(k : ℝ) * x) - (1 - x) ^ k ≤ 2 * (k : ℝ) * x ^ 2 := by
  have h1x : 0 ≤ 1 - x := by linarith
  have hup : (1 - x) ^ k ≤ Real.exp (-(k : ℝ) * x) := by
    calc (1 - x) ^ k ≤ (Real.exp (-x)) ^ k :=
          pow_le_pow_left₀ h1x (by linarith [Real.add_one_le_exp (-x)]) k
      _ = Real.exp (-(k : ℝ) * x) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hlo_one : Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
    have hpoly : 1 ≤ (1 - x) * (1 + (x + 2 * x ^ 2)) := by
      have : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
      nlinarith
    have hexp_ge : 1 + (x + 2 * x ^ 2) ≤ Real.exp (x + 2 * x ^ 2) := by
      linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
    have hprod := hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge h1x)
    rw [Real.exp_neg]; exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by linarith)
  have hlo : Real.exp (-(k : ℝ) * x) * Real.exp (-(2 * (k : ℝ) * x ^ 2)) ≤ (1 - x) ^ k := by
    rw [← Real.exp_add]
    calc Real.exp (-(k : ℝ) * x + -(2 * (k : ℝ) * x ^ 2))
        = (Real.exp (-(x + 2 * x ^ 2))) ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - x) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hlo_one k
  have hexp_le1 : Real.exp (-(k : ℝ) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1m : 1 - Real.exp (-(2 * (k : ℝ) * x ^ 2)) ≤ 2 * (k : ℝ) * x ^ 2 := by
    linarith [Real.add_one_le_exp (-(2 * (k : ℝ) * x ^ 2))]
  have hnn : 0 ≤ 1 - Real.exp (-(2 * (k : ℝ) * x ^ 2)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  exact ⟨sub_nonneg.mpr hup, by nlinarith⟩

private lemma drift_window_taylor {c B : ℝ} (hc : 1 < c) (hB : 0 < B) {n k : ℕ}
    (hn2c : 2 * c ≤ (n : ℝ)) (hnB : 2 * c * B ≤ √(n : ℝ)) (hk2n : (k : ℝ) ≤ 2 * (n : ℝ))
    (hkwin : |(k : ℝ) - giantFraction c * (n : ℝ)| ≤ B * √(n : ℝ)) :
    let β := giantFraction c
    let cStar := c * (1 - β)
    |((lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k : ℝ) - (k : ℝ)) +
        (1 - cStar) * ((k : ℝ) - β * (n : ℝ))| ≤ 4 * c ^ 2 + 2 * c ^ 2 * B ^ 2 := by
  intro β cStar
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hx0 : 0 ≤ c / (n : ℝ) := by positivity
  have hx1 : c / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
  have hgap1 := pow_one_sub_exp_gap hx0 hx1 k
  set xk : ℝ := (k : ℝ) - β * (n : ℝ)
  set u : ℝ := -c * xk / (n : ℝ)
  have hu_abs : |u| ≤ 1 / 2 := by
    rw [show u = -c * xk / (n : ℝ) from rfl, abs_div, abs_mul, abs_neg, abs_of_pos hc0,
      abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    calc c * |xk| ≤ c * (B * √(n : ℝ)) := mul_le_mul_of_nonneg_left hkwin hc0.le
      _ = (c * B) * √(n : ℝ) := by ring
      _ ≤ ((1 / 2 : ℝ) * √(n : ℝ)) * √(n : ℝ) := by nlinarith
      _ = (1 / 2 : ℝ) * (n : ℝ) := by rw [mul_assoc, hsq]
  have hu_le : u ≤ 1 / 2 := (abs_le.mp hu_abs).2
  have hgap2 := exp_sub_one_add_bounds hu_le
  have hexp_split : Real.exp (-(k : ℝ) * (c / (n : ℝ))) = (1 - β) * Real.exp u := by
    rw [← exp_neg_mul_giantFraction hc, ← Real.exp_add]
    congr 1; dsimp only [u, xk]; field_simp [hn_pos.ne']; ring
  have hterm1 : (n : ℝ) * (Real.exp (-(k : ℝ) * (c / (n : ℝ))) - (1 - c / (n : ℝ)) ^ k) ≤
      4 * c ^ 2 := by
    calc (n : ℝ) * (Real.exp (-(k : ℝ) * (c / (n : ℝ))) - (1 - c / (n : ℝ)) ^ k)
        ≤ (n : ℝ) * (2 * (k : ℝ) * (c / (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hgap1.2 hn_pos.le
      _ ≤ (n : ℝ) * (2 * (2 * (n : ℝ)) * (c / (n : ℝ)) ^ 2) := by gcongr
      _ = 4 * c ^ 2 := by field_simp [hn_pos.ne']; ring
  have hterm2 : (n : ℝ) * (1 - β) * (Real.exp u - (1 + u)) ≤ 2 * c ^ 2 * B ^ 2 := by
    have h1β : 0 ≤ 1 - β := sub_nonneg.mpr (giantFraction_lt_one hc).le
    have h1β1 : 1 - β ≤ 1 := by linarith [giantFraction_pos hc]
    have hu2 : u ^ 2 ≤ c ^ 2 * B ^ 2 / (n : ℝ) := by
      have hab : |xk| ^ 2 ≤ (B * √(n : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg xk]) hkwin
      rw [sq_abs, mul_pow, Real.sq_sqrt hn_pos.le] at hab
      dsimp only [u]
      rw [div_pow, mul_pow, neg_sq, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
      calc c ^ 2 * xk ^ 2 * (n : ℝ)
          ≤ c ^ 2 * (B ^ 2 * (n : ℝ)) * (n : ℝ) := by gcongr
        _ = c ^ 2 * B ^ 2 * (n : ℝ) ^ 2 := by ring
    calc (n : ℝ) * (1 - β) * (Real.exp u - (1 + u))
        ≤ (n : ℝ) * (1 - β) * (2 * u ^ 2) :=
          mul_le_mul_of_nonneg_left hgap2.2 (mul_nonneg hn_pos.le h1β)
      _ ≤ (n : ℝ) * 1 * (2 * u ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1β1 hn_pos.le) (by positivity)
      _ ≤ (n : ℝ) * (2 * (c ^ 2 * B ^ 2 / (n : ℝ))) := by nlinarith
      _ = 2 * c ^ 2 * B ^ 2 := by field_simp [hn_pos.ne']
  have hsplit : ((lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k : ℝ) - (k : ℝ)) +
      (1 - cStar) * xk =
      (n : ℝ) * (Real.exp (-(k : ℝ) * (c / (n : ℝ))) - (1 - c / (n : ℝ)) ^ k) -
        (n : ℝ) * (1 - β) * (Real.exp u - (1 + u)) := by
    rw [coe_lukaRate, coe_sparseEdgeProb hc0.le (by linarith), NNReal.coe_natCast, hexp_split]
    dsimp only [cStar, u, xk]; field_simp [hn_pos.ne']; ring
  rw [hsplit, abs_le]
  have hnn1 : 0 ≤ (n : ℝ) * (Real.exp (-(k : ℝ) * (c / (n : ℝ))) - (1 - c / (n : ℝ)) ^ k) :=
    mul_nonneg hn_pos.le hgap1.1
  have hnn2 : 0 ≤ (n : ℝ) * (1 - β) * (Real.exp u - (1 + u)) :=
    mul_nonneg (mul_nonneg hn_pos.le (sub_nonneg.mpr (giantFraction_lt_one hc).le)) hgap2.1
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Skorokhod Tightness, Modulus of Continuity, and Core Start Coupling -/

private lemma tendstoInDistribution_stdPoissonScaledCadlag_eval_pt (t : ℝ≥0) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ stdPoissonScaledCadlag (n : ℝ) ω t) atTop
      (fun ω ↦ gluedWienerPath ω t) (fun _ ↦ stdExpSpace) stdWienerInfinitePi := by
  have hD := tendstoInDistribution_stdPoissonScaledCadlag tendsto_natCast_atTop_atTop
  have h := hD.comp_seq_eval
    (Φn := fun _ (x : SkorokhodSpace ℝ) ↦ x t) (Φ := fun x : SkorokhodSpace ℝ ↦ x t)
    (C := {x : SkorokhodSpace ℝ | Continuous (x : ℝ≥0 → ℝ)})
    (fun _ ↦ SkorokhodSpace.measurable_eval t) (SkorokhodSpace.measurable_eval t)
    SkorokhodSpace.measurableSet_continuous (.of_forall fun ω ↦ (gluedWienerPath ω).continuous)
    fun x hx u hu ↦
      ((SkorokhodSpace.continuousAt_eval_of_continuousAt (t := t) hx.continuousAt).tendsto).comp hu
  simpa only [Function.comp_def, SkorokhodSpace.ofContinuous_apply] using h

private lemma tendstoInDistribution_stdPoissonScaledCadlag_supNormAt_one :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ SkorokhodSpace.supNormAt 1 (stdPoissonScaledCadlag (n : ℝ) ω)) atTop
      (fun ω ↦ SkorokhodSpace.supNormAt 1 (SkorokhodSpace.ofContinuous (gluedWienerPath ω)))
      (fun _ ↦ stdExpSpace) stdWienerInfinitePi := by
  have hD := tendstoInDistribution_stdPoissonScaledCadlag tendsto_natCast_atTop_atTop
  have h := hD.comp_seq_eval
    (Φn := fun _ ↦ SkorokhodSpace.supNormAt (1 : ℝ≥0))
    (Φ := SkorokhodSpace.supNormAt (1 : ℝ≥0))
    (C := {x : SkorokhodSpace ℝ | Continuous (x : ℝ≥0 → ℝ)})
    (fun _ ↦ SkorokhodSpace.measurable_supNormAt 1) (SkorokhodSpace.measurable_supNormAt 1)
    SkorokhodSpace.measurableSet_continuous (.of_forall fun ω ↦ (gluedWienerPath ω).continuous)
    fun x hx u hu ↦
      ((SkorokhodSpace.continuousAt_supNormAt_of_continuous (1 : ℝ≥0) hx).tendsto).comp hu
  simpa only [Function.comp_def] using h

private lemma exists_tight_bound_of_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Z P P') {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n : ℕ in atTop, P n {ω | M ≤ |X n ω|} < δ := by
  let A (m : ℕ) : Set ℝ := {x : ℝ | (m : ℝ) ≤ |x|}
  have hA_closed (m : ℕ) : IsClosed (A m) := isClosed_le continuous_const continuous_abs
  have hA_inter : ⋂ m : ℕ, A m = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, A,
      Set.mem_ofPred_eq, not_le]
    exact exists_nat_gt |x|
  have hZ_lim : Tendsto (fun m : ℕ ↦ (P'.map Z) (A m)) atTop (𝓝 0) := by
    have h0 : (P'.map Z) (⋂ m : ℕ, A m) = 0 := by rw [hA_inter, measure_empty]
    simpa only [Function.comp_def, h0] using
      tendsto_measure_iInter_atTop (fun m ↦ (hA_closed m).measurableSet.nullMeasurableSet)
        (fun _ _ hm _ hx ↦ ((Nat.cast_le (α := ℝ)).mpr hm).trans hx)
        ⟨0, measure_ne_top (P'.map Z) _⟩
  obtain ⟨m, hm⟩ := (hZ_lim.eventually (Iio_mem_nhds hδ)).exists
  let M : ℝ := max (m : ℝ) 1
  have hlt : limsup (fun n ↦ (P n).map (X n) (A m)) atTop < δ :=
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto (hA_closed m)).trans_lt hm
  refine ⟨M, le_max_right _ _, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  calc P n {ω | M ≤ |X n ω|}
      ≤ P n (X n ⁻¹' A m) := measure_mono fun _ hω ↦ (le_max_left (m : ℝ) 1).trans hω
    _ = ((P n).map (X n)) (A m) :=
        (Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n)
          (hA_closed m).measurableSet).symm
    _ < δ := hn

private lemma tendsto_sqrt_atTop : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm

private lemma tendsto_window_poisson_osc_beta {c A η : ℝ} (hc : 1 < c) (hA : 0 < A) (hη : 0 < η) :
    let β := giantFraction c
    let βNN : ℝ≥0 := ⟨β, (giantFraction_pos hc).le⟩
    Tendsto (fun n : ℕ ↦
      stdExpSpace {ω | ∃ k ∈ Finset.Icc ⌊β * (n : ℝ) - A * √(n : ℝ)⌋₊
          ⌊β * (n : ℝ) + A * √(n : ℝ)⌋₊,
        η ≤ |stdPoissonScaledCadlag (n : ℝ) ω
            (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k / (n : ℝ≥0)) -
          stdPoissonScaledCadlag (n : ℝ) ω βNN|}) atTop (𝓝 0) := by
  classical
  intro β βNN
  let k₂ (n : ℕ) : ℕ := ⌊β * (n : ℝ) - A * √(n : ℝ)⌋₊
  let k₃ (n : ℕ) : ℕ := ⌊β * (n : ℝ) + A * √(n : ℝ)⌋₊
  let tval (n k : ℕ) : ℝ≥0 := lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k / (n : ℝ≥0)
  let bad (n : ℕ) (ω : ℕ → ℝ) : Prop :=
    ∃ k ∈ Finset.Icc (k₂ n) (k₃ n),
      η ≤ |stdPoissonScaledCadlag (n : ℝ) ω (tval n k) - stdPoissonScaledCadlag (n : ℝ) ω βNN|
  let τn (n : ℕ) (ω : ℕ → ℝ) (t : ℝ≥0) : ℝ≥0 :=
    if h : t = βNN ∧ bad n ω then tval n (Classical.choose h.2) else t
  have hτ : ∀ (T : ℝ≥0) (r : ℝ), 0 < r →
      Tendsto (fun n ↦ stdExpSpace {ω | ∃ t ≤ T, r ≤ |(τn n ω t : ℝ) - (t : ℝ)|})
        atTop (𝓝 0) := by
    intro T r hr
    let B : ℝ := A + 1
    let C : ℝ := 4 * c ^ 2 + 2 * c ^ 2 * B ^ 2
    let cStar : ℝ := c * (1 - β)
    have hcStar_pos : 0 < cStar :=
      mul_pos (zero_lt_one.trans hc) (sub_pos.mpr (giantFraction_lt_one hc))
    have hdev : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc (k₂ n) (k₃ n), |(tval n k : ℝ) - β| < r := by
      have hB_lim : Tendsto (fun n : ℕ ↦ (cStar * B) / √(n : ℝ) + C / (n : ℝ)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_sqrt_atTop).add
          (tendsto_const_div_atTop_nhds_zero_nat C)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max (2 * c) 1)),
        tendsto_sqrt_atTop.eventually_ge_atTop (max (2 * c * B) (max 1 (A / (1 - β)))),
        hB_lim.eventually (Iio_mem_nhds hr)] with n hn hrt hBlim k hk
      have hn2c : 2 * c ≤ (n : ℝ) := (le_max_left _ _).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hn)
      have hrt1 : 1 ≤ √(n : ℝ) := (le_max_left 1 _).trans ((le_max_right _ _).trans hrt)
      have hrt_pos : 0 < √(n : ℝ) := zero_lt_one.trans_le hrt1
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hk₃_nn : 0 ≤ β * (n : ℝ) + A * √(n : ℝ) :=
        add_nonneg (mul_nonneg (giantFraction_pos hc).le hn_pos.le) (mul_nonneg hA.le hrt_pos.le)
      have hkwin : |(k : ℝ) - β * (n : ℝ)| ≤ B * √(n : ℝ) := by
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        have hlo : β * (n : ℝ) - A * √(n : ℝ) - 1 < (k₂ n : ℝ) :=
          sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
        have hhi : (k₃ n : ℝ) ≤ β * (n : ℝ) + A * √(n : ℝ) := Nat.floor_le hk₃_nn
        have hk1 : (k₂ n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h1
        have hk2 : (k : ℝ) ≤ (k₃ n : ℝ) := Nat.cast_le.mpr h2
        rw [abs_le]; exact ⟨by dsimp only [B]; nlinarith, by dsimp only [B]; nlinarith⟩
      have hk2n : (k : ℝ) ≤ 2 * (n : ℝ) := by
        have hA_rt : A * √(n : ℝ) ≤ (1 - β) * (n : ℝ) := by
          have h1 : A / (1 - β) ≤ √(n : ℝ) :=
            (le_max_right 1 _).trans ((le_max_right _ _).trans hrt)
          have h1β : 0 < 1 - β := sub_pos.mpr (giantFraction_lt_one hc)
          have := (div_le_iff₀ h1β).mp h1
          nlinarith
        have hk2 : (k : ℝ) ≤ β * (n : ℝ) + A * √(n : ℝ) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le hk₃_nn)
        linarith
      have htay := drift_window_taylor hc (by positivity : 0 < B) hn2c
        ((le_max_left _ _).trans hrt) hk2n hkwin
      have hrewrite : (tval n k : ℝ) - β =
          (((lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k : ℝ) - (k : ℝ)) +
            (1 - cStar) * ((k : ℝ) - β * (n : ℝ))) / (n : ℝ) +
            cStar * ((k : ℝ) - β * (n : ℝ)) / (n : ℝ) := by
        simp only [tval, NNReal.coe_div, NNReal.coe_natCast]; field_simp [hn_pos.ne']; ring
      rw [hrewrite]
      have h1 : |(((lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k : ℝ) - (k : ℝ)) +
          (1 - cStar) * ((k : ℝ) - β * (n : ℝ))) / (n : ℝ)| ≤ C / (n : ℝ) := by
        rw [abs_div, abs_of_pos hn_pos]; exact div_le_div_of_nonneg_right htay hn_pos.le
      have h2 : |cStar * ((k : ℝ) - β * (n : ℝ)) / (n : ℝ)| ≤ (cStar * B) / √(n : ℝ) := by
        rw [abs_div, abs_mul, abs_of_pos hcStar_pos, abs_of_pos hn_pos,
          div_le_div_iff₀ hn_pos hrt_pos]
        calc cStar * |(k : ℝ) - β * (n : ℝ)| * √(n : ℝ)
            ≤ cStar * (B * √(n : ℝ)) * √(n : ℝ) := by gcongr
          _ = cStar * B * (√(n : ℝ) * √(n : ℝ)) := by ring
          _ = cStar * B * (n : ℝ) := by rw [hsq]
      exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_lt (by linarith)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdev] with n hn
    symm
    have hemp : {ω | ∃ t ≤ T, r ≤ |(τn n ω t : ℝ) - (t : ℝ)|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and, not_le]
      intro t _; dsimp only [τn]; split_ifs with h
      · rcases h with ⟨rfl, hbad⟩
        exact hn _ (Classical.choose_spec hbad).1
      · simpa using hr
    rw [hemp, measure_empty]
  have hmod := SkorokhodSpace.tendstoInMeasure_sup_abs_compTimeChange_sub
    (tendstoInDistribution_stdPoissonScaledCadlag tendsto_natCast_atTop_atTop) hτ βNN hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmod (fun _ ↦ bot_le) fun n ↦
    measure_mono fun ω hω ↦ ⟨βNN, le_rfl, ?_⟩
  have hτβ : τn n ω βNN = tval n (Classical.choose hω) := by
    dsimp only [τn]; split_ifs with h; · rfl
    · exact absurd ⟨rfl, hω⟩ h
  rw [hτβ]; exact (Classical.choose_spec hω).2

private lemma tendsto_prob_div_sqrt_of_eq_whp {X : ℕ → (ℕ → ℝ) → ℤ} {Z : (ℕ → ℝ) → ℤ}
    (hZ : Measurable Z) (hne : Tendsto (fun n ↦ stdExpSpace {ω | X n ω ≠ Z ω}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ stdExpSpace {ω | η * √(n : ℝ) ≤ |(X n ω : ℝ)|}) atTop (𝓝 0) := by
  have htail :
      Tendsto (fun n : ℕ ↦ stdExpSpace {ω | η * √(n : ℝ) ≤ |(Z ω : ℝ)|}) atTop (𝓝 0) := by
    have hA_anti : Antitone (fun m : ℕ ↦ {ω | (m : ℝ) ≤ |(Z ω : ℝ)|}) :=
      fun _ _ hm _ h ↦ ((Nat.cast_le (α := ℝ)).mpr hm).trans h
    have hA_inter : ⋂ m : ℕ, {ω | (m : ℝ) ≤ |(Z ω : ℝ)|} = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_le]
      exact exists_nat_gt |(Z ω : ℝ)|
    have hM_lim : Tendsto (fun m : ℕ ↦ stdExpSpace {ω | (m : ℝ) ≤ |(Z ω : ℝ)|}) atTop (𝓝 0) := by
      have h0 : stdExpSpace (⋂ m : ℕ, {ω | (m : ℝ) ≤ |(Z ω : ℝ)|}) = 0 := by
        rw [hA_inter, measure_empty]
      simpa only [Function.comp_def, h0] using
        tendsto_measure_iInter_atTop
          (fun m ↦ (measurableSet_le measurable_const
            ((measurable_of_countable (fun z : ℤ ↦ |(z : ℝ)|)).comp hZ)).nullMeasurableSet)
          hA_anti ⟨0, measure_ne_top stdExpSpace _⟩
    have hfl_top : Tendsto (fun n : ℕ ↦ ⌊η * √(n : ℝ)⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.const_mul_atTop hη)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hM_lim.comp hfl_top)
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦
        (Nat.floor_le (mul_nonneg hη.le (Real.sqrt_nonneg _))).trans hω
  have hsum := hne.add htail; rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le) fun n ↦
    (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  by_cases h : X n ω = Z ω
  · right; simpa only [Set.mem_ofPred_eq, h] using hω
  · exact Or.inl h

private lemma tendsto_prob_coupled_coreGiantStart_and_val {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε)
    (hε : ε < giantFraction c / 2) :
    ∃ (Zidx : (ℕ → ℝ) → ℕ) (Zval : (ℕ → ℝ) → ℤ), Measurable Zidx ∧ Measurable Zval ∧
      Tendsto (fun n : ℕ ↦ stdExpSpace {ω |
        walkCoreGiantStart ε n (coupledWalk c n ω) ≠ Zidx ω ∨
          coupledWalk c n ω (walkCoreGiantStart ε n (coupledWalk c n ω)) ≠ Zval ω})
        atTop (𝓝 0) := by
  obtain ⟨hγ_gt, _, hγ_le_c, hγ_le_W⟩ := concavity_lower_rate hc hε0 hε
  set γ : ℝ := (1 - Real.exp (-c * ε)) / ε
  let Zidx (ω : ℕ → ℝ) : ℕ :=
    limitGiantStart c ω + 1 + globalArgmin (fun j ↦ limitWalk c ω (limitGiantStart c ω + 1 + j))
  let Zval (ω : ℕ → ℝ) : ℤ := limitWalk c ω (Zidx ω)
  have hshift_meas : Measurable fun ω (j : ℕ) ↦ limitWalk c ω (limitGiantStart c ω + 1 + j) :=
    measurable_pi_iff.mpr fun j ↦ measurable_eval_at (measurable_limitWalk c)
      (((measurable_limitGiantStart c).add measurable_const).add measurable_const)
  have hZidx_meas : Measurable Zidx :=
    ((measurable_limitGiantStart c).add measurable_const).add
      (measurable_globalArgmin.comp hshift_meas)
  have hZval_meas : Measurable Zval := measurable_eval_at (measurable_limitWalk c) hZidx_meas
  refine ⟨Zidx, Zval, hZidx_meas, hZval_meas, ?_⟩
  let badTail (M : ℕ) : Set (ℕ → ℝ) :=
    {ω | M ≤ limitGiantStart c ω ∨
      (∃ k > M, limitWalk γ ω k ≤ 0) ∨
      (∃ k > M, limitWalk γ ω k ≤ limitWalk c ω (limitGiantStart c ω + 1))}
  have hbad_meas (M : ℕ) : MeasurableSet (badTail M) := by
    have hm1 : MeasurableSet {ω | M ≤ limitGiantStart c ω} :=
      measurableSet_le measurable_const (measurable_limitGiantStart c)
    have hm2 : MeasurableSet {ω | ∃ k > M, limitWalk γ ω k ≤ 0} := by
      rw [show {ω | ∃ k > M, limitWalk γ ω k ≤ 0} =
        ⋃ k : ℕ, ⋃ (_ : M < k), {ω | limitWalk γ ω k ≤ 0} by ext ω; simp]
      exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_le (measurable_limitWalk γ k) measurable_const
    have hm3 :
        MeasurableSet {ω | ∃ k > M, limitWalk γ ω k ≤ limitWalk c ω (limitGiantStart c ω + 1)} := by
      rw [show {ω | ∃ k > M, limitWalk γ ω k ≤ limitWalk c ω (limitGiantStart c ω + 1)} =
        ⋃ k : ℕ, ⋃ (_ : M < k),
          {ω | limitWalk γ ω k ≤ limitWalk c ω (limitGiantStart c ω + 1)} by ext ω; simp]
      exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_le (measurable_limitWalk γ k)
          (measurable_eval_at (measurable_limitWalk c)
            ((measurable_limitGiantStart c).add measurable_const))
    exact hm1.union (hm2.union hm3)
  have hbad_lim : Tendsto (fun M : ℕ ↦ stdExpSpace (badTail M)) atTop (𝓝 0) := by
    have hsub_null : (⋂ M : ℕ, badTail M) ⊆ {ω | ¬ Tendsto (limitWalk γ ω) atTop atTop} := by
      intro ω hω htend
      let top : ℤ := max 0 (limitWalk c ω (limitGiantStart c ω + 1))
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (htend.eventually_gt_atTop top)
      let M : ℕ := max M₁ (limitGiantStart c ω + 1)
      rcases Set.mem_iInter.mp hω M with h1 | ⟨k, hk, hk0⟩ | ⟨k, hk, hkl⟩
      · have : limitGiantStart c ω + 1 ≤ M := le_max_right _ _; omega
      · have := hM₁ k ((le_max_left _ _).trans hk.le)
        linarith [le_max_left 0 (limitWalk c ω (limitGiantStart c ω + 1))]
      · have := hM₁ k ((le_max_left _ _).trans hk.le)
        linarith [le_max_right 0 (limitWalk c ω (limitGiantStart c ω + 1))]
    have hinter_null : stdExpSpace (⋂ M : ℕ, badTail M) = 0 :=
      measure_mono_null hsub_null (ae_iff.mp (ae_tendsto_limitWalk_atTop hγ_gt))
    simpa only [Function.comp_def, hinter_null] using
      tendsto_measure_iInter_atTop (fun M ↦ (hbad_meas M).nullMeasurableSet)
        (fun _ _ hM ω hω ↦ hω.imp (fun h ↦ hM.trans h)
          (fun h ↦ h.imp (fun ⟨k, hk, hk0⟩ ↦ ⟨k, lt_of_le_of_lt hM hk, hk0⟩)
            (fun ⟨k, hk, hkl⟩ ↦ ⟨k, lt_of_le_of_lt hM hk, hkl⟩)))
        ⟨0, measure_ne_top stdExpSpace _⟩
  rw [ENNReal.tendsto_atTop_zero]; intro δ hδ
  let δ' : ℝ≥0∞ := min δ 1; have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  obtain ⟨M, hM⟩ := (hbad_lim.eventually (Iio_mem_nhds (ENNReal.half_pos hδ'.ne'))).exists
  have hfl_top : Tendsto (fun n : ℕ ↦ ⌊ε * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε0)
  rw [← eventually_atTop]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c),
    hfl_top.eventually_ge_atTop M,
    (tendsto_prob_coupledWalk_ne_upto (zero_lt_one.trans hc) M).eventually
      (Iio_mem_nhds (ENNReal.half_pos (ENNReal.half_pos hδ'.ne').ne')),
    (tendsto_prob_coupled_giantStart_and_val hc hε0 hε).eventually
      (Iio_mem_nhds (ENNReal.half_pos (ENNReal.half_pos hδ'.ne').ne'))]
    with n hcn hMn hne hI
  have hsub : {ω | walkCoreGiantStart ε n (coupledWalk c n ω) ≠ Zidx ω ∨
      coupledWalk c n ω (walkCoreGiantStart ε n (coupledWalk c n ω)) ≠ Zval ω} ⊆
      badTail M ∪ ({ω | ∃ k ≤ M, coupledWalk c n ω k ≠ limitWalk c ω k} ∪
        {ω | earliestArgminOn (coupledWalk c n ω) 0 ⌊ε * (n : ℝ)⌋₊ ≠ limitGiantStart c ω ∨
          coupledWalk c n ω (earliestArgminOn (coupledWalk c n ω) 0 ⌊ε * (n : ℝ)⌋₊) ≠
            limitWalk c ω (limitGiantStart c ω)}) := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, badTail, Set.mem_ofPred_eq, not_or, not_le, not_exists,
      not_and, not_ne_iff] at hnot
    rcases hnot with ⟨⟨hIltM, _, hgtL⟩, heqM, hIeq, _⟩
    set a : ℕ := limitGiantStart c ω + 1
    have haM : a ≤ M := hIltM
    have hcore_le_M : walkCoreGiantStart ε n (coupledWalk c n ω) ≤ M := by
      by_contra! hgt
      have hpos := hgtL (walkCoreGiantStart ε n (coupledWalk c n ω)) hgt
      have hle_fl : walkCoreGiantStart ε n (coupledWalk c n ω) ≤ ⌊ε * (n : ℝ)⌋₊ := by
        dsimp only [walkCoreGiantStart, walkGiantStart]
        exact earliestArgminOn_le (by rw [hIeq]; exact haM.trans hMn)
      have hle_W := hγ_le_W n hcn ω _ hle_fl
      have hmin : coupledWalk c n ω (walkCoreGiantStart ε n (coupledWalk c n ω)) ≤
          coupledWalk c n ω a := by
        dsimp only [walkCoreGiantStart, walkGiantStart]; rw [hIeq]
        exact earliestArgminOn_min le_rfl (haM.trans hMn)
      rw [heqM a haM] at hmin; linarith
    have hZ_eq : Zidx ω = earliestArgminOn (limitWalk c ω) a M := by
      have hshift_gt : ∀ j > M - a,
          limitWalk c ω (a + 0) < limitWalk c ω (a + j) := fun j hj ↦ by
        rw [add_zero]
        exact (hgtL (a + j) (by omega)).trans_le (hγ_le_c ω (a + j))
      have hg := globalArgmin_eq_earliestArgminOn hshift_gt
      have harg_shift : a + earliestArgminOn (fun j ↦ limitWalk c ω (a + j)) 0 (M - a) =
          earliestArgminOn (limitWalk c ω) a M := by
        set j₁ := earliestArgminOn (fun j ↦ limitWalk c ω (a + j)) 0 (M - a)
        set i₂ := earliestArgminOn (limitWalk c ω) a M
        have hj₁ : j₁ ≤ M - a := earliestArgminOn_le (Nat.zero_le _)
        have hi₂_ge : a ≤ i₂ := earliestArgminOn_ge _ _ _
        have hi₂_le : i₂ ≤ M := earliestArgminOn_le haM
        have hval : limitWalk c ω (a + j₁) = limitWalk c ω i₂ := le_antisymm
          (by
            have h1 := earliestArgminOn_min (S := fun j ↦ limitWalk c ω (a + j))
              (a := 0) (b := M - a) (j := i₂ - a) (Nat.zero_le _) (by omega)
            rwa [Nat.add_sub_cancel' hi₂_ge] at h1)
          (earliestArgminOn_min (by omega) (by omega))
        rcases lt_trichotomy (a + j₁) i₂ with hlt | hEq | hgt
        · linarith [earliestArgminOn_lt (S := limitWalk c ω) (a := a) (b := M) (by omega) hlt]
        · exact hEq
        · have hlt' := earliestArgminOn_lt (S := fun j ↦ limitWalk c ω (a + j)) (a := 0)
            (b := M - a) (j := i₂ - a) (Nat.zero_le _) (by omega)
          rw [Nat.add_sub_cancel' hi₂_ge] at hlt'; linarith
      dsimp only [Zidx]; rw [hg]; exact harg_shift
    have hidx : walkCoreGiantStart ε n (coupledWalk c n ω) = Zidx ω := by
      rw [hZ_eq]
      set i₁ := walkCoreGiantStart ε n (coupledWalk c n ω)
      set i₂ := earliestArgminOn (limitWalk c ω) a M
      have hi₁_ge : a ≤ i₁ := by
        dsimp only [i₁, walkCoreGiantStart, walkGiantStart]
        rw [hIeq]; exact earliestArgminOn_ge _ _ _
      have hi₂_ge : a ≤ i₂ := earliestArgminOn_ge _ _ _
      have hi₂_le : i₂ ≤ M := earliestArgminOn_le haM
      have hval : limitWalk c ω i₁ = limitWalk c ω i₂ := le_antisymm
        (by rw [← heqM i₁ hcore_le_M, ← heqM i₂ hi₂_le]
            dsimp only [i₁, walkCoreGiantStart, walkGiantStart]; rw [hIeq]
            exact earliestArgminOn_min hi₂_ge (hi₂_le.trans hMn))
        (earliestArgminOn_min hi₁_ge hcore_le_M)
      rcases lt_trichotomy i₁ i₂ with hlt | hEq | hgt
      · linarith [earliestArgminOn_lt (S := limitWalk c ω) (a := a) (b := M) hi₁_ge hlt]
      · exact hEq
      · have hlt' : coupledWalk c n ω i₁ < coupledWalk c n ω i₂ := by
          dsimp only [i₁, walkCoreGiantStart, walkGiantStart]; rw [hIeq]
          exact earliestArgminOn_lt hi₂_ge
            (by dsimp only [i₁, walkCoreGiantStart, walkGiantStart] at hgt; rwa [hIeq] at hgt)
        rw [heqM i₁ hcore_le_M, heqM i₂ hi₂_le] at hlt'; omega
    rcases hω with h1 | h2
    · exact h1 hidx
    · exact h2 (by rw [hidx, heqM _ (hidx ▸ hcore_le_M)])
  calc stdExpSpace _
      ≤ stdExpSpace (badTail M) +
          (stdExpSpace {ω | ∃ k ≤ M, coupledWalk c n ω k ≠ limitWalk c ω k} +
            stdExpSpace {ω | earliestArgminOn (coupledWalk c n ω) 0 ⌊ε * (n : ℝ)⌋₊ ≠
                limitGiantStart c ω ∨
              coupledWalk c n ω (earliestArgminOn (coupledWalk c n ω) 0 ⌊ε * (n : ℝ)⌋₊) ≠
                limitWalk c ω (limitGiantStart c ω)}) :=
        (measure_mono hsub).trans
          ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
    _ ≤ δ' / 2 + (δ' / 2 / 2 + δ' / 2 / 2) := add_le_add hM.le (add_le_add hne.le hI.le)
    _ = δ' := by rw [ENNReal.add_halves, ENNReal.add_halves]
    _ ≤ δ := min_le_left δ 1

/-! ### 4. First-Hitting-Time Coupling and `eq:cltgiant` -/

private lemma tendstoInMeasure_firstHitBelow_giant_sub {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε)
    (hε : ε < giantFraction c / 2) {a : ℕ → (ℕ → ℝ) → ℕ} {L : ℕ → (ℕ → ℝ) → ℤ}
    (ha_le : Tendsto (fun n : ℕ ↦ stdExpSpace {ω | ⌊ε * (n : ℝ)⌋₊ < a n ω}) atTop (𝓝 0))
    (hL_le : ∀ n ω, L n ω ≤ coupledWalk c n ω (a n ω))
    (hτ_gt : Tendsto (fun n : ℕ ↦
      stdExpSpace {ω | firstHitBelow (coupledWalk c n ω) (a n ω) (L n ω) ≤ ⌊ε * (n : ℝ)⌋₊})
      atTop (𝓝 0))
    (hL_small : ∀ η > 0,
      Tendsto (fun n : ℕ ↦ stdExpSpace {ω | η * √(n : ℝ) ≤ |(L n ω : ℝ)|}) atTop (𝓝 0)) :
    let β := giantFraction c
    let cStar := c * (1 - β)
    let βNN : ℝ≥0 := ⟨β, (giantFraction_pos hc).le⟩
    TendstoInMeasure stdExpSpace
      ((fun (n : ℕ) ω ↦ ((firstHitBelow (coupledWalk c n ω) (a n ω) (L n ω) : ℝ) - β * (n : ℝ)) /
          √(n : ℝ)) -
        (fun (n : ℕ) ω ↦ stdPoissonScaledCadlag (n : ℝ) ω βNN / (1 - cStar))) atTop 0 := by
  intro β cStar βNN
  have hβ0 : 0 < β := giantFraction_pos hc
  have hβ1 : β < 1 := giantFraction_lt_one hc
  have h1cStar : 0 < 1 - cStar := sub_pos.mpr (mul_one_sub_giantFraction_lt_one hc)
  have hεβ : ε < β := by linarith
  let κ : ℝ := fluidDrift c ε / (β - ε)
  have hκ_pos : 0 < κ := div_pos (fluidDrift_pos_of_lt_giantFraction hc hε0 hεβ) (sub_pos.mpr hεβ)
  let X (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
    ((firstHitBelow (coupledWalk c n ω) (a n ω) (L n ω) : ℝ) - β * (n : ℝ)) / √(n : ℝ)
  let Y (n : ℕ) (ω : ℕ → ℝ) : ℝ := stdPoissonScaledCadlag (n : ℝ) ω βNN / (1 - cStar)
  rw [tendstoInMeasure_iff_norm]
  intro γ hγ
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  let δ' : ℝ≥0∞ := min δ 1; have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  let γ' : ℝ := γ / 2; have hγ' : 0 < γ' := half_pos hγ
  let η : ℝ := (1 - cStar) * γ' / 5; have hη : 0 < η := by positivity
  obtain ⟨M₀, hM₀1, hS_tight⟩ := exists_tight_bound_of_tendstoInDistribution
    tendstoInDistribution_stdPoissonScaledCadlag_supNormAt_one (ENNReal.half_pos hδ'.ne')
  let A : ℝ := max (2 * M₀ / (1 - cStar) + γ' + 1) (4 * M₀ / κ + 1)
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let B : ℝ := A + 1
  let C_tay : ℝ := 4 * c ^ 2 + 2 * c ^ 2 * B ^ 2
  have hδ8 : 0 < δ' / 2 / 2 / 2 :=
    ENNReal.half_pos (ENNReal.half_pos (ENNReal.half_pos hδ'.ne').ne').ne'
  have hosc := (tendsto_window_poisson_osc_beta hc hA_pos hη).eventually (Iio_mem_nhds hδ8)
  have hL_ev := (hL_small (min M₀ η) (lt_min (zero_lt_one.trans_le hM₀1) hη)).eventually
    (Iio_mem_nhds hδ8)
  have ha_ev := ha_le.eventually (Iio_mem_nhds hδ8)
  have hτ_ev := hτ_gt.eventually (Iio_mem_nhds hδ8)
  rw [← eventually_atTop]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max (2 * c) 4)),
    tendsto_sqrt_atTop.eventually_ge_atTop
      (max (max (2 * c * B) (max 1 ((A + 2) / min (β - ε) (1 - β))))
        (max (C_tay / η + 1) ((1 - cStar) / η + 1))),
    hS_tight, hosc, hL_ev, ha_ev, hτ_ev]
    with n hn hrt hSn hos hLn han hτn
  have hn2c : 2 * c ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hcn : c ≤ (n : ℝ) := by linarith [zero_lt_one.trans hc]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [le_max_right (2 * c) 4]
  have hrt1 : 1 ≤ √(n : ℝ) :=
    (le_max_left 1 _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hrt))
  have hrt_pos : 0 < √(n : ℝ) := zero_lt_one.trans_le hrt1
  have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hCtay_lt : C_tay < η * √(n : ℝ) := by
    have h1 : C_tay / η + 1 ≤ √(n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hrt)
    have := mul_le_mul_of_nonneg_left h1 hη.le
    rw [mul_add, mul_div_cancel₀ _ hη.ne', mul_one] at this; linarith
  have h1cStar_lt : 1 - cStar < η * √(n : ℝ) := by
    have h1 : (1 - cStar) / η + 1 ≤ √(n : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hrt)
    have := mul_le_mul_of_nonneg_left h1 hη.le
    rw [mul_add, mul_div_cancel₀ _ hη.ne', mul_one] at this; linarith
  let k₂ : ℕ := ⌊β * (n : ℝ) - A * √(n : ℝ)⌋₊
  let k₃ : ℕ := ⌊β * (n : ℝ) + A * √(n : ℝ)⌋₊
  have hk₃_nn : 0 ≤ β * (n : ℝ) + A * √(n : ℝ) :=
    add_nonneg (mul_nonneg hβ0.le hn_pos.le) (mul_nonneg hA_pos.le hrt_pos.le)
  have hA_gap : (A + 2) * √(n : ℝ) ≤ min (β - ε) (1 - β) * (n : ℝ) := by
    have hmin_pos : 0 < min (β - ε) (1 - β) := lt_min (sub_pos.mpr hεβ) (sub_pos.mpr hβ1)
    have h1 : (A + 2) / min (β - ε) (1 - β) ≤ √(n : ℝ) :=
      (le_max_right 1 _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hrt))
    have h2 : A + 2 ≤ √(n : ℝ) * min (β - ε) (1 - β) := (div_le_iff₀ hmin_pos).mp h1
    calc (A + 2) * √(n : ℝ)
        ≤ (√(n : ℝ) * min (β - ε) (1 - β)) * √(n : ℝ) := mul_le_mul_of_nonneg_right h2 hrt_pos.le
      _ = min (β - ε) (1 - β) * (√(n : ℝ) * √(n : ℝ)) := by ring
      _ = min (β - ε) (1 - β) * (n : ℝ) := by rw [hsq]
  have hfl_lt_k₂ : ⌊ε * (n : ℝ)⌋₊ < k₂ := by
    rw [← Nat.cast_lt (α := ℝ)]
    have h1 : (⌊ε * (n : ℝ)⌋₊ : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (mul_nonneg hε0.le hn_pos.le)
    have h2 : β * (n : ℝ) - A * √(n : ℝ) - 1 < (k₂ : ℝ) :=
      sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
    have h3 : (A + 2) * √(n : ℝ) ≤ (β - ε) * (n : ℝ) :=
      hA_gap.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le)
    nlinarith only [h1, h2, h3, hrt1]
  have hk₃_le_2n : (k₃ : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (k₃ : ℝ) ≤ β * (n : ℝ) + A * √(n : ℝ) := Nat.floor_le hk₃_nn
    have h2 : (A + 2) * √(n : ℝ) ≤ (1 - β) * (n : ℝ) :=
      hA_gap.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le)
    nlinarith only [h1, h2, hrt_pos, hn_pos]
  have hsub : {ω | γ ≤ ‖(X - Y) n ω - 0‖} ⊆
      {ω | M₀ ≤ |SkorokhodSpace.supNormAt 1 (stdPoissonScaledCadlag (n : ℝ) ω)|} ∪
      ({ω | ∃ k ∈ Finset.Icc k₂ k₃,
          η ≤ |stdPoissonScaledCadlag (n : ℝ) ω
              (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k / (n : ℝ≥0)) -
            stdPoissonScaledCadlag (n : ℝ) ω βNN|} ∪
        ({ω | min M₀ η * √(n : ℝ) ≤ |(L n ω : ℝ)|} ∪
          ({ω | ⌊ε * (n : ℝ)⌋₊ < a n ω} ∪
            {ω | firstHitBelow (coupledWalk c n ω) (a n ω) (L n ω) ≤ ⌊ε * (n : ℝ)⌋₊}))) := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists, not_and] at hnot
    rcases hnot with ⟨hS_lt, hosc_lt, hL_lt, ha_ok, hτ_ok⟩
    have hS_M₀ : SkorokhodSpace.supNormAt 1 (stdPoissonScaledCadlag (n : ℝ) ω) < M₀ := by
      rwa [abs_of_nonneg (SkorokhodSpace.supNormAt_nonneg 1 _)] at hS_lt
    have hL_M₀ : |(L n ω : ℝ)| < M₀ * √(n : ℝ) :=
      hL_lt.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hrt_pos.le)
    have hL_η : |(L n ω : ℝ)| < η * √(n : ℝ) :=
      hL_lt.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hrt_pos.le)
    have hZβ_abs : |stdPoissonScaledCadlag (n : ℝ) ω βNN| < M₀ := by
      have hle : |stdPoissonScaledCadlag (n : ℝ) ω βNN| ≤
          SkorokhodSpace.supNormAt 1 (stdPoissonScaledCadlag (n : ℝ) ω) := by
        rw [← Real.norm_eq_abs]
        exact SkorokhodSpace.norm_le_supNormAt (show βNN ≤ 1 from hβ1.le) _
      exact hle.trans_lt hS_M₀
    have hY_abs : |Y n ω| < M₀ / (1 - cStar) := by
      dsimp only [Y]; rw [abs_div, abs_of_pos h1cStar]
      exact div_lt_div_of_pos_right hZβ_abs h1cStar
    have hW_eq (k : ℕ) : (coupledWalk c n ω k : ℝ) =
        stdPoissonScaledCadlag (n : ℝ) ω
            (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k / (n : ℝ≥0)) * √(n : ℝ) +
          ((lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k : ℝ) - (k : ℝ)) := by
      have hmul : (n : ℝ) * ((lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k / (n : ℝ≥0) : ℝ≥0) : ℝ) =
          (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k : ℝ) := by
        rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ hn_pos.ne']
      rw [coupledWalk_def, stdPoissonScaledCadlag_apply]
      simp only [hmul, Real.toNNReal_coe, Int.cast_sub, Int.cast_natCast]
      field_simp [hrt_pos.ne']; ring
    let b₁ : ℕ := ⌊β * (n : ℝ) + (Y n ω - γ') * √(n : ℝ)⌋₊
    let b₂ : ℕ := ⌊β * (n : ℝ) + (Y n ω + γ') * √(n : ℝ)⌋₊
    have hA1 : 2 * M₀ / (1 - cStar) + γ' + 1 ≤ A := le_max_left _ _
    have hA2 : 4 * M₀ / κ + 1 ≤ A := le_max_right _ _
    have hM₀_div_pos : 0 < M₀ / (1 - cStar) := div_pos (zero_lt_one.trans_le hM₀1) h1cStar
    have h2M : 2 * M₀ / (1 - cStar) = 2 * (M₀ / (1 - cStar)) := by ring
    have hY_lo : -A ≤ Y n ω - γ' := by
      linarith only [(abs_lt.mp hY_abs).1, h2M, hA1, hM₀_div_pos]
    have hY_hi : Y n ω + γ' ≤ A := by
      linarith only [(abs_lt.mp hY_abs).2, h2M, hA1, hM₀_div_pos]
    have hk₂_le_b₁ : k₂ ≤ b₁ := Nat.floor_mono (by nlinarith only [hY_lo, hrt_pos])
    have hb₁_le_b₂ : b₁ ≤ b₂ := Nat.floor_mono (by nlinarith only [hγ', hrt_pos])
    have hb₂_le_k₃ : b₂ ≤ k₃ := Nat.floor_mono (by nlinarith only [hY_hi, hrt_pos])
    have hwin_tay : ∀ k ∈ Finset.Icc k₂ k₃,
        |((lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k : ℝ) - (k : ℝ)) +
          (1 - cStar) * ((k : ℝ) - β * (n : ℝ))| ≤ C_tay := fun k hk ↦ by
      have hkwin : |(k : ℝ) - β * (n : ℝ)| ≤ B * √(n : ℝ) := by
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        have hlo : β * (n : ℝ) - A * √(n : ℝ) - 1 < (k₂ : ℝ) :=
          sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
        have hhi : (k₃ : ℝ) ≤ β * (n : ℝ) + A * √(n : ℝ) := Nat.floor_le hk₃_nn
        have hk1 : (k₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h1
        have hk2 : (k : ℝ) ≤ (k₃ : ℝ) := Nat.cast_le.mpr h2
        have hB_eq : B * √(n : ℝ) = A * √(n : ℝ) + √(n : ℝ) := by dsimp only [B]; ring
        rw [abs_le]
        exact ⟨by linarith only [hlo, hk1, hrt1, hB_eq],
          by linarith only [hhi, hk2, hrt_pos, hB_eq]⟩
      exact drift_window_taylor hc (by positivity : 0 < B) hn2c
        ((le_max_left _ _).trans ((le_max_left _ _).trans hrt))
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans hk₃_le_2n) hkwin
    have hW_gt_L : ∀ k, ⌊ε * (n : ℝ)⌋₊ < k → k ≤ b₁ → L n ω < coupledWalk c n ω k := by
      intro k hk_lo hk_hi
      by_cases hk_mid : k ≤ k₂
      · have hrate_le1 : lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k / (n : ℝ≥0) ≤ 1 := by
          rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_one,
            div_le_one hn_pos, coe_lukaRate, NNReal.coe_natCast]
          have h1p := pow_nonneg (sub_nonneg.mpr (unitInterval.le_one (sparseEdgeProb c n))) k
          nlinarith only [h1p, hn_pos]
        have hfluct : |stdPoissonScaledCadlag (n : ℝ) ω
            (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k / (n : ℝ≥0))| < M₀ := by
          have hle : |stdPoissonScaledCadlag (n : ℝ) ω
              (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k / (n : ℝ≥0))| ≤
              SkorokhodSpace.supNormAt 1 (stdPoissonScaledCadlag (n : ℝ) ω) := by
            rw [← Real.norm_eq_abs]; exact SkorokhodSpace.norm_le_supNormAt hrate_le1 _
          exact hle.trans_lt hS_M₀
        have ht_ge : ε ≤ (k : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]
          have hk1 : (⌊ε * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_lo
          linarith only [hk1, Nat.lt_floor_add_one (ε * (n : ℝ))]
        have hk_le_beta : (k : ℝ) ≤ β * (n : ℝ) - A * √(n : ℝ) :=
          (Nat.cast_le.mpr hk_mid).trans (Nat.floor_le (by
            have h3 : (A + 2) * √(n : ℝ) ≤ (β - ε) * (n : ℝ) :=
              hA_gap.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le)
            nlinarith only [h3, hrt_pos, hε0, hn_pos]))
        have ht_le : (k : ℝ) / (n : ℝ) ≤ β :=
          (div_le_iff₀ hn_pos).mpr (by nlinarith only [hk_le_beta, hA_pos, hrt_pos])
        have hD_ge : κ * A * √(n : ℝ) ≤
            (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k : ℝ) - (k : ℝ) := by
          have h1x : 0 ≤ 1 - c / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr hcn)
          have hpow : (1 - c / (n : ℝ)) ^ k ≤ Real.exp (-c * ((k : ℝ) / (n : ℝ))) := by
            calc (1 - c / (n : ℝ)) ^ k ≤ (Real.exp (-(c / (n : ℝ)))) ^ k :=
                  pow_le_pow_left₀ h1x (by linarith [Real.add_one_le_exp (-(c / (n : ℝ)))]) k
              _ = Real.exp (-c * ((k : ℝ) / (n : ℝ))) := by
                  rw [← Real.exp_nat_mul]; congr 1; ring
          have hsec := fluidDrift_ge_secant_Icc hc hεβ ht_ge ht_le
          have hDn : (n : ℝ) * fluidDrift c ((k : ℝ) / (n : ℝ)) ≤
              (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k : ℝ) - (k : ℝ) := by
            rw [coe_lukaRate, coe_sparseEdgeProb (zero_lt_one.trans hc).le hcn,
              NNReal.coe_natCast, fluidDrift_def]
            have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hpow 1) hn_pos.le
            have hcancel : (n : ℝ) * ((k : ℝ) / (n : ℝ)) = (k : ℝ) :=
              mul_div_cancel₀ _ hn_pos.ne'
            linarith only [hmul, hcancel]
          have hmul_sec : (n : ℝ) * (κ * (β - (k : ℝ) / (n : ℝ))) =
              κ * (β * (n : ℝ) - (k : ℝ)) := by field_simp [hn_pos.ne']
          have hstep1 := mul_le_mul_of_nonneg_left hsec hn_pos.le
          rw [hmul_sec] at hstep1
          nlinarith only [hstep1, hDn, hk_le_beta, hκ_pos]
        have hκA : 4 * M₀ ≤ κ * A := by
          have := mul_le_mul_of_nonneg_left hA2 hκ_pos.le
          rw [mul_add, mul_div_cancel₀ _ hκ_pos.ne', mul_one] at this
          linarith only [this, hκ_pos]
        have hreal : (L n ω : ℝ) < (coupledWalk c n ω k : ℝ) := by
          rw [hW_eq k]
          have hfl1 := (abs_lt.mp hfluct).1
          have hL2 := (abs_lt.mp hL_M₀).2
          nlinarith only [hfl1, hL2, hD_ge, hκA, hrt_pos, hM₀1]
        exact_mod_cast hreal
      · have hk_win : k ∈ Finset.Icc k₂ k₃ :=
          Finset.mem_Icc.mpr ⟨by omega, hk_hi.trans (hb₁_le_b₂.trans hb₂_le_k₃)⟩
        have hosc_k := (abs_lt.mp (hosc_lt k hk_win)).1
        have htay_k := (abs_le.mp (hwin_tay k hk_win)).1
        have hk_ub : (k : ℝ) ≤ β * (n : ℝ) + (Y n ω - γ') * √(n : ℝ) :=
          (Nat.cast_le.mpr hk_hi).trans (Nat.floor_le (by
            have h3 : (A + 2) * √(n : ℝ) ≤ (β - ε) * (n : ℝ) :=
              hA_gap.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le)
            nlinarith only [h3, hY_lo, hrt_pos, hε0, hn_pos]))
        have h1cStarY : (1 - cStar) * Y n ω = stdPoissonScaledCadlag (n : ℝ) ω βNN :=
          mul_div_cancel₀ _ h1cStar.ne'
        have h5η : (1 - cStar) * γ' = 5 * η := by dsimp only [η]; ring
        have hreal : (L n ω : ℝ) < (coupledWalk c n ω k : ℝ) := by
          rw [hW_eq k]
          have hL2 := (abs_lt.mp hL_η).2
          have hmul_osc := mul_lt_mul_of_pos_right hosc_k hrt_pos
          have hmul_k := mul_le_mul_of_nonneg_left
            (show (k : ℝ) - β * (n : ℝ) ≤ (Y n ω - γ') * √(n : ℝ) by linarith only [hk_ub])
            h1cStar.le
          have hmul_Y : (1 - cStar) * ((Y n ω - γ') * √(n : ℝ)) =
              stdPoissonScaledCadlag (n : ℝ) ω βNN * √(n : ℝ) - 5 * η * √(n : ℝ) := by
            rw [← mul_assoc, mul_sub, h1cStarY, h5η]; ring
          have hη_rt : 0 < η * √(n : ℝ) := mul_pos hη hrt_pos
          linarith only [hmul_osc, htay_k, hmul_k, hmul_Y, hL2, hCtay_lt, hη_rt]
        exact_mod_cast hreal
    set τ := firstHitBelow (coupledWalk c n ω) (a n ω) (L n ω)
    have hτ_gt_b₁ : b₁ < τ := by
      by_contra! hle
      have hgt := hW_gt_L τ hτ_ok hle
      have heq := firstHitBelow_eq (exists_coupledWalk_eq c n ω (hL_le n ω))
      dsimp only [τ] at hgt; omega
    have hX_gt : Y n ω - γ' < X n ω := by
      have hfl := Nat.lt_floor_add_one (β * (n : ℝ) + (Y n ω - γ') * √(n : ℝ))
      have hcast : (b₁ : ℝ) + 1 ≤ (τ : ℝ) := by exact_mod_cast hτ_gt_b₁
      dsimp only [X]; rw [lt_div_iff₀ hrt_pos]; linarith only [hfl, hcast]
    have hWb₂_le : coupledWalk c n ω b₂ ≤ L n ω := by
      have hb₂_win : b₂ ∈ Finset.Icc k₂ k₃ :=
        Finset.mem_Icc.mpr ⟨hk₂_le_b₁.trans hb₁_le_b₂, hb₂_le_k₃⟩
      have hosc_b₂ := (abs_lt.mp (hosc_lt b₂ hb₂_win)).2
      have htay_b₂ := (abs_le.mp (hwin_tay b₂ hb₂_win)).2
      have hb₂_lb : β * (n : ℝ) + (Y n ω + γ') * √(n : ℝ) - 1 < (b₂ : ℝ) :=
        sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
      have h1cStarY : (1 - cStar) * Y n ω = stdPoissonScaledCadlag (n : ℝ) ω βNN :=
        mul_div_cancel₀ _ h1cStar.ne'
      have h5η : (1 - cStar) * γ' = 5 * η := by dsimp only [η]; ring
      have hreal : (coupledWalk c n ω b₂ : ℝ) ≤ (L n ω : ℝ) := by
        rw [hW_eq b₂]
        have hL1 := (abs_lt.mp hL_η).1
        have hmul_osc := mul_lt_mul_of_pos_right hosc_b₂ hrt_pos
        have hmul_b₂ := mul_lt_mul_of_pos_left
          (show (Y n ω + γ') * √(n : ℝ) - 1 < (b₂ : ℝ) - β * (n : ℝ) by linarith only [hb₂_lb])
          h1cStar
        have hmul_Y : (1 - cStar) * ((Y n ω + γ') * √(n : ℝ) - 1) =
            stdPoissonScaledCadlag (n : ℝ) ω βNN * √(n : ℝ) + 5 * η * √(n : ℝ) - (1 - cStar) := by
          rw [mul_sub, mul_one, ← mul_assoc, mul_add, h1cStarY, h5η]; ring
        have hη_rt : 0 < η * √(n : ℝ) := mul_pos hη hrt_pos
        linarith only [hmul_osc, htay_b₂, hmul_b₂, hmul_Y, hL1, hCtay_lt, h1cStar_lt, hη_rt]
      exact_mod_cast hreal
    have hτ_le_b₂ : τ ≤ b₂ := by
      have ha_le_b₂ : a n ω ≤ b₂ :=
        (not_lt.mp ha_ok).trans (hfl_lt_k₂.le.trans (hk₂_le_b₁.trans hb₁_le_b₂))
      obtain ⟨i, hai, hib, hi⟩ := exists_eq_of_neg_one_le_step (neg_one_le_coupledWalk_sub c n ω)
        ha_le_b₂ (hL_le n ω) hWb₂_le
      exact (firstHitBelow_le hai hi).trans hib
    have hX_le : X n ω ≤ Y n ω + γ' := by
      have hb₂_ub : (b₂ : ℝ) ≤ β * (n : ℝ) + (Y n ω + γ') * √(n : ℝ) :=
        Nat.floor_le (by
          have h3 : (A + 2) * √(n : ℝ) ≤ (β - ε) * (n : ℝ) :=
            hA_gap.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le)
          nlinarith only [h3, hY_lo, hγ', hrt_pos, hε0, hn_pos])
      have hcast : (τ : ℝ) ≤ (b₂ : ℝ) := Nat.cast_le.mpr hτ_le_b₂
      dsimp only [X]; rw [div_le_iff₀ hrt_pos]; linarith only [hb₂_ub, hcast]
    have hdist : ‖(X - Y) n ω - 0‖ ≤ γ' := by
      simp only [Pi.sub_apply, sub_zero, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith only [hX_gt], by linarith only [hX_le]⟩
    have hge : γ ≤ ‖(X - Y) n ω - 0‖ := hω
    linarith only [hdist, hge, hγ, show γ' = γ / 2 from rfl]
  calc stdExpSpace {ω | γ ≤ ‖(X - Y) n ω - 0‖}
      ≤ stdExpSpace {ω | M₀ ≤ |SkorokhodSpace.supNormAt 1 (stdPoissonScaledCadlag (n : ℝ) ω)|} +
          (stdExpSpace {ω | ∃ k ∈ Finset.Icc k₂ k₃,
              η ≤ |stdPoissonScaledCadlag (n : ℝ) ω
                  (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k / (n : ℝ≥0)) -
                stdPoissonScaledCadlag (n : ℝ) ω βNN|} +
            (stdExpSpace {ω | min M₀ η * √(n : ℝ) ≤ |(L n ω : ℝ)|} +
              (stdExpSpace {ω | ⌊ε * (n : ℝ)⌋₊ < a n ω} +
                stdExpSpace {ω | firstHitBelow (coupledWalk c n ω) (a n ω) (L n ω) ≤
                  ⌊ε * (n : ℝ)⌋₊}))) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl ((measure_union_le _ _).trans
            (add_le_add le_rfl ((measure_union_le _ _).trans
              (add_le_add le_rfl (measure_union_le _ _)))))))
    _ ≤ δ' / 2 + (δ' / 2 / 2 / 2 + (δ' / 2 / 2 / 2 + (δ' / 2 / 2 / 2 + δ' / 2 / 2 / 2))) :=
        add_le_add hSn.le (add_le_add hos.le (add_le_add hLn.le (add_le_add han.le hτn.le)))
    _ = δ' / 2 + ((δ' / 2 / 2 / 2 + δ' / 2 / 2 / 2) + (δ' / 2 / 2 / 2 + δ' / 2 / 2 / 2)) := by
        ac_rfl
    _ = δ' := by rw [ENNReal.add_halves, ENNReal.add_halves, ENNReal.add_halves]
    _ ≤ δ := min_le_left δ 1

private lemma tendstoInMeasure_sub_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℝ} (hf : TendstoInMeasure P f atTop 0) (hg : TendstoInMeasure P g atTop 0) :
    TendstoInMeasure P (f - g) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have hsum := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le) fun n ↦
    (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
    Set.mem_union] at hω ⊢
  by_contra! hnot
  linarith [abs_sub (f n ω) (g n ω)]

private lemma tendstoInDistribution_of_coupled_clt {c : ℝ} (hc : 1 < c)
    {φ : ℕ → (ℕ → ℤ) → ℝ} (hφ : ∀ n, Measurable (φ n))
    (hsub : TendstoInMeasure stdExpSpace
      ((fun (n : ℕ) ω ↦ φ n (coupledWalk c n ω)) -
        (fun (n : ℕ) ω ↦
          stdPoissonScaledCadlag (n : ℝ) ω ⟨giantFraction c, (giantFraction_pos hc).le⟩ /
            (1 - c * (1 - giantFraction c)))) atTop 0) :
    TendstoInDistribution (fun (n : ℕ) g ↦ φ n (lukasiewiczWalk g)) atTop
      (fun ω ↦ gluedWienerPath ω ⟨giantFraction c, (giantFraction_pos hc).le⟩ /
        (1 - c * (1 - giantFraction c)))
      (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)) stdWienerInfinitePi := by
  let βNN : ℝ≥0 := ⟨giantFraction c, (giantFraction_pos hc).le⟩
  let cStar : ℝ := c * (1 - giantFraction c)
  have hY_dist : TendstoInDistribution
      (fun (n : ℕ) ω ↦ stdPoissonScaledCadlag (n : ℝ) ω βNN / (1 - cStar)) atTop
      (fun ω ↦ gluedWienerPath ω βNN / (1 - cStar)) (fun _ ↦ stdExpSpace) stdWienerInfinitePi :=
    (tendstoInDistribution_stdPoissonScaledCadlag_eval_pt βNN).continuous_comp
      (continuous_id.div_const (1 - cStar))
  have hX_dist := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun (n : ℕ) ω ↦ φ n (coupledWalk c n ω)) (fun ω ↦ gluedWienerPath ω βNN / (1 - cStar))
    hY_dist hsub (fun n ↦ ((hφ n).comp (measurable_coupledWalk_path c n)).aemeasurable)
  refine ⟨fun n ↦ ((hφ n).comp (measurable_pi_iff.mpr measurable_lukasiewiczWalk)).aemeasurable,
    hX_dist.aemeasurable_limit,
    hX_dist.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  have hid := ((identDistrib_lukasiewiczWalk_coupledWalk c n).comp (hφ n)).map_eq.symm
  simp only [Function.comp_def] at hid
  simpa using hid

private lemma tendstoInMeasure_coupled_giantEnd_sub {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε)
    (hε : ε < giantFraction c / 2) :
    TendstoInMeasure stdExpSpace
      ((fun (n : ℕ) ω ↦
          ((walkGiantEnd ε n (coupledWalk c n ω) : ℝ) - giantFraction c * (n : ℝ)) / √(n : ℝ)) -
        (fun (n : ℕ) ω ↦
          stdPoissonScaledCadlag (n : ℝ) ω ⟨giantFraction c, (giantFraction_pos hc).le⟩ /
            (1 - c * (1 - giantFraction c)))) atTop 0 := by
  let a (n : ℕ) (ω : ℕ → ℝ) : ℕ := walkGiantStart ε n (coupledWalk c n ω)
  let L (n : ℕ) (ω : ℕ → ℝ) : ℤ := coupledWalk c n ω (a n ω) - 1
  have ha_le : Tendsto (fun n : ℕ ↦ stdExpSpace {ω | ⌊ε * (n : ℝ)⌋₊ < a n ω}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hemp : {ω | ⌊ε * (n : ℝ)⌋₊ < a n ω} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h ↦ by
        have hle := earliestArgminOn_le (S := coupledWalk c n ω) (Nat.zero_le ⌊ε * (n : ℝ)⌋₊)
        change ⌊ε * (n : ℝ)⌋₊ < earliestArgminOn (coupledWalk c n ω) 0 ⌊ε * (n : ℝ)⌋₊ at h
        omega
    rw [hemp, measure_empty]
  have hτ_gt : Tendsto (fun n : ℕ ↦
      stdExpSpace {ω | firstHitBelow (coupledWalk c n ω) (a n ω) (L n ω) ≤ ⌊ε * (n : ℝ)⌋₊})
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hemp :
        {ω | firstHitBelow (coupledWalk c n ω) (a n ω) (L n ω) ≤ ⌊ε * (n : ℝ)⌋₊} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hle ↦ by
        have hhit := firstHitBelow_eq (exists_coupledWalk_eq c n ω (a := a n ω) (m := L n ω)
          (sub_le_self _ zero_le_one))
        have hmin := earliestArgminOn_min (S := coupledWalk c n ω) (a := 0) (b := ⌊ε * (n : ℝ)⌋₊)
          (Nat.zero_le _) hle
        dsimp only [a, walkGiantStart, L] at hhit hmin; omega
    rw [hemp, measure_empty]
  have hL_ne : Tendsto (fun n : ℕ ↦ stdExpSpace {ω |
      L n ω ≠ limitWalk c ω (limitGiantStart c ω) - 1}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_prob_coupled_giantStart_and_val hc hε0 hε) (fun _ ↦ bot_le) fun n ↦
        measure_mono fun ω hω ↦ Or.inr fun heq ↦ hω (by dsimp only [L, a, walkGiantStart]; omega)
  exact tendstoInMeasure_firstHitBelow_giant_sub hc hε0 hε ha_le
    (fun _ _ ↦ sub_le_self _ zero_le_one) hτ_gt
    fun η hη ↦ tendsto_prob_div_sqrt_of_eq_whp
      ((measurable_eval_at (measurable_limitWalk c) (measurable_limitGiantStart c)).sub
        measurable_const) hL_ne hη

private lemma tendstoInMeasure_coupled_coreGiantEnd_sub {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε)
    (hε : ε < giantFraction c / 2) :
    TendstoInMeasure stdExpSpace
      ((fun (n : ℕ) ω ↦
          ((walkCoreGiantEnd ε n (coupledWalk c n ω) : ℝ) - giantFraction c * (n : ℝ)) /
            √(n : ℝ)) -
        (fun (n : ℕ) ω ↦
          stdPoissonScaledCadlag (n : ℝ) ω ⟨giantFraction c, (giantFraction_pos hc).le⟩ /
            (1 - c * (1 - giantFraction c)))) atTop 0 := by
  let a (n : ℕ) (ω : ℕ → ℝ) : ℕ := walkCoreGiantStart ε n (coupledWalk c n ω)
  let L (n : ℕ) (ω : ℕ → ℝ) : ℤ := coupledWalk c n ω (a n ω) - 1
  have hI1_gt : Tendsto (fun n : ℕ ↦ stdExpSpace {ω |
      ⌊ε * (n : ℝ)⌋₊ < walkGiantStart ε n (coupledWalk c n ω) + 1}) atTop (𝓝 0) := by
    have hfl_top : Tendsto (fun n : ℕ ↦ ⌊ε * (n : ℝ)⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε0)
    have htail : Tendsto (fun n : ℕ ↦
        stdExpSpace {ω | ⌊ε * (n : ℝ)⌋₊ < limitGiantStart c ω + 1}) atTop (𝓝 0) := by
      have hM_lim : Tendsto (fun m : ℕ ↦ stdExpSpace {ω | m < limitGiantStart c ω + 1})
          atTop (𝓝 0) := by
        have h0 : stdExpSpace (⋂ m : ℕ, {ω | m < limitGiantStart c ω + 1}) = 0 := by
          have hemp : ⋂ m : ℕ, {ω | m < limitGiantStart c ω + 1} = ∅ := by
            ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_forall, not_lt]
            exact ⟨limitGiantStart c ω + 1, le_rfl⟩
          rw [hemp, measure_empty]
        simpa only [Function.comp_def, h0] using
          tendsto_measure_iInter_atTop
            (s := fun m : ℕ ↦ {ω | m < limitGiantStart c ω + 1})
            (fun m ↦ (measurableSet_lt measurable_const
              ((measurable_limitGiantStart c).add measurable_const)).nullMeasurableSet)
            (fun _ _ hm _ h ↦ lt_of_le_of_lt hm h) ⟨0, measure_ne_top stdExpSpace _⟩
      exact hM_lim.comp hfl_top
    have hsum := (tendsto_prob_coupled_giantStart_and_val hc hε0 hε).add htail
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
      fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    by_cases h : walkGiantStart ε n (coupledWalk c n ω) = limitGiantStart c ω
    · right; simpa only [Set.mem_ofPred_eq, h] using hω
    · exact Or.inl (Or.inl h)
  have ha_le : Tendsto (fun n : ℕ ↦ stdExpSpace {ω | ⌊ε * (n : ℝ)⌋₊ < a n ω}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hI1_gt (fun _ ↦ bot_le) fun n ↦
      measure_mono fun ω hω ↦ by
        change ⌊ε * (n : ℝ)⌋₊ < walkGiantStart ε n (coupledWalk c n ω) + 1
        by_contra! hle
        have hle' := earliestArgminOn_le (S := coupledWalk c n ω) hle
        change ⌊ε * (n : ℝ)⌋₊ <
          earliestArgminOn (coupledWalk c n ω) (walkGiantStart ε n (coupledWalk c n ω) + 1)
            ⌊ε * (n : ℝ)⌋₊ at hω
        omega
  have hτ_gt : Tendsto (fun n : ℕ ↦
      stdExpSpace {ω | firstHitBelow (coupledWalk c n ω) (a n ω) (L n ω) ≤ ⌊ε * (n : ℝ)⌋₊})
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hI1_gt (fun _ ↦ bot_le) fun n ↦
      measure_mono fun ω hle ↦ by
        change ⌊ε * (n : ℝ)⌋₊ < walkGiantStart ε n (coupledWalk c n ω) + 1
        by_contra! hI1
        have hhit := firstHitBelow_eq (exists_coupledWalk_eq c n ω (a := a n ω) (m := L n ω)
          (sub_le_self _ zero_le_one))
        have hge : walkGiantStart ε n (coupledWalk c n ω) + 1 ≤
            firstHitBelow (coupledWalk c n ω) (a n ω) (L n ω) :=
          (earliestArgminOn_ge _ _ _).trans (firstHitBelow_ge _ _ _)
        have hmin := earliestArgminOn_min (S := coupledWalk c n ω) hge hle
        dsimp only [a, walkCoreGiantStart, L] at hhit hmin; omega
  obtain ⟨_, Zval, _, hZval_meas, hcore_ne⟩ :=
    tendsto_prob_coupled_coreGiantStart_and_val hc hε0 hε
  have hL_ne : Tendsto (fun n : ℕ ↦ stdExpSpace {ω | L n ω ≠ Zval ω - 1}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcore_ne (fun _ ↦ bot_le) fun n ↦
      measure_mono fun ω hω ↦ Or.inr fun heq ↦ hω (by dsimp only [L, a]; omega)
  exact tendstoInMeasure_firstHitBelow_giant_sub hc hε0 hε ha_le
    (fun _ _ ↦ sub_le_self _ zero_le_one) hτ_gt
    fun η hη ↦ tendsto_prob_div_sqrt_of_eq_whp (hZval_meas.sub measurable_const) hL_ne hη

/-- **Equation `eq:cltgiant` (`arXiv:2211.01828`, line 266)**: for `c > 1` and
`0 < ε < β(c) / 2`, the rescaled giant excursion end index `(J^{(n)} - β(c) n) / √n` converges in
distribution to `B_{β(c)} / (1 - c^*)`, where `c^* = c (1 - β(c))`. -/
theorem eq_clt_giant_end {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε) (hε : ε < giantFraction c / 2) :
    TendstoInDistribution
      (fun (n : ℕ) g ↦ ((giantEndIndex ε n g : ℝ) - giantFraction c * (n : ℝ)) / √(n : ℝ))
      atTop
      (fun ω ↦ gluedWienerPath ω ⟨giantFraction c, (giantFraction_pos hc).le⟩ /
        (1 - c * (1 - giantFraction c)))
      (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)) stdWienerInfinitePi :=
  tendstoInDistribution_of_coupled_clt hc
    (fun n ↦ (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_walkGiantEnd ε n)).sub measurable_const).div_const _)
    (tendstoInMeasure_coupled_giantEnd_sub hc hε0 hε)

private lemma tendstoInMeasure_coupled_giantStart_div_sqrt {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε)
    (hε : ε < giantFraction c / 2) :
    TendstoInMeasure stdExpSpace
      (fun (n : ℕ) ω ↦ (walkGiantStart ε n (coupledWalk c n ω) : ℝ) / √(n : ℝ)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]; intro η hη
  have hne : Tendsto (fun n : ℕ ↦ stdExpSpace {ω |
      (walkGiantStart ε n (coupledWalk c n ω) : ℤ) ≠ (limitGiantStart c ω : ℤ)}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_prob_coupled_giantStart_and_val hc hε0 hε) (fun _ ↦ bot_le) fun n ↦
        measure_mono fun ω hω ↦ Or.inl fun h ↦ hω (congrArg Nat.cast h)
  have hdiv := tendsto_prob_div_sqrt_of_eq_whp
    ((measurable_of_countable (Nat.cast : ℕ → ℤ)).comp (measurable_limitGiantStart c)) hne hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measure_mono fun ω hω ↦ ?_
  have hrt : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, Int.cast_natCast,
    abs_div, abs_of_pos hrt, Nat.abs_cast] at hω ⊢
  exact (le_div_iff₀ hrt).mp hω

private lemma tendstoInMeasure_coupled_coreGiantStart_div_sqrt {c ε : ℝ} (hc : 1 < c)
    (hε0 : 0 < ε) (hε : ε < giantFraction c / 2) :
    TendstoInMeasure stdExpSpace
      (fun (n : ℕ) ω ↦ (walkCoreGiantStart ε n (coupledWalk c n ω) : ℝ) / √(n : ℝ)) atTop 0 := by
  obtain ⟨Zidx, _, hZidx_meas, _, hcore_ne⟩ :=
    tendsto_prob_coupled_coreGiantStart_and_val hc hε0 hε
  rw [tendstoInMeasure_iff_norm]; intro η hη
  have hne : Tendsto (fun n : ℕ ↦ stdExpSpace {ω |
      (walkCoreGiantStart ε n (coupledWalk c n ω) : ℤ) ≠ (Zidx ω : ℤ)}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcore_ne (fun _ ↦ bot_le) fun n ↦
      measure_mono fun ω hω ↦ Or.inl fun h ↦ hω (congrArg Nat.cast h)
  have hdiv := tendsto_prob_div_sqrt_of_eq_whp
    ((measurable_of_countable (Nat.cast : ℕ → ℤ)).comp hZidx_meas) hne hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measure_mono fun ω hω ↦ ?_
  have hrt : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, Int.cast_natCast,
    abs_div, abs_of_pos hrt, Nat.abs_cast] at hω ⊢
  exact (le_div_iff₀ hrt).mp hω

/-- **Giant stack-component size CLT (`arXiv:2211.01828`, lines 251 & 266)**: for `c > 1` and
`0 < ε < β(c) / 2`, the rescaled giant stack component size
`(|𝒞^{(n)}| - β(c) n) / √n = (J^{(n)} - I^{(n)} - β(c) n) / √n` converges in distribution to
`B_{β(c)} / (1 - c^*)`. -/
theorem eq_clt_giant_stack_size {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε)
    (hε : ε < giantFraction c / 2) :
    TendstoInDistribution
      (fun (n : ℕ) g ↦
        (((giantEndIndex ε n g - giantStartIndex ε n g : ℕ) : ℝ) - giantFraction c * (n : ℝ)) /
          √(n : ℝ))
      atTop
      (fun ω ↦ gluedWienerPath ω ⟨giantFraction c, (giantFraction_pos hc).le⟩ /
        (1 - c * (1 - giantFraction c)))
      (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)) stdWienerInfinitePi := by
  let φ (n : ℕ) (S : ℕ → ℤ) : ℝ :=
    (((walkGiantEnd ε n S - walkGiantStart ε n S : ℕ) : ℝ) - giantFraction c * (n : ℝ)) / √(n : ℝ)
  have hφ (n : ℕ) : Measurable (φ n) :=
    (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((measurable_walkGiantEnd ε n).sub (measurable_walkGiantStart ε n))).sub
      measurable_const).div_const _
  have hsub := tendstoInMeasure_sub_zero (tendstoInMeasure_coupled_giantEnd_sub hc hε0 hε)
    (tendstoInMeasure_coupled_giantStart_div_sqrt hc hε0 hε)
  have hsub_eq : ((fun (n : ℕ) ω ↦ φ n (coupledWalk c n ω)) -
      (fun (n : ℕ) ω ↦
        stdPoissonScaledCadlag (n : ℝ) ω ⟨giantFraction c, (giantFraction_pos hc).le⟩ /
          (1 - c * (1 - giantFraction c)))) =
      (((fun (n : ℕ) ω ↦
          ((walkGiantEnd ε n (coupledWalk c n ω) : ℝ) - giantFraction c * (n : ℝ)) / √(n : ℝ)) -
        (fun (n : ℕ) ω ↦
          stdPoissonScaledCadlag (n : ℝ) ω ⟨giantFraction c, (giantFraction_pos hc).le⟩ /
            (1 - c * (1 - giantFraction c)))) -
        (fun (n : ℕ) ω ↦ (walkGiantStart ε n (coupledWalk c n ω) : ℝ) / √(n : ℝ))) := by
    funext n ω
    simp only [Pi.sub_apply, φ]
    have hle : walkGiantStart ε n (coupledWalk c n ω) ≤ walkGiantEnd ε n (coupledWalk c n ω) :=
      firstHitBelow_ge _ _ _
    rw [Nat.cast_sub hle]; ring
  exact tendstoInDistribution_of_coupled_clt hc hφ (hsub_eq ▸ hsub)

/-- **Core giant sub-excursion end index CLT (`arXiv:2211.01828`, lines 252 & 266)**: for `c > 1`
and `0 < ε < β(c) / 2`, `(\tilde{J}^{(n)} - β(c) n) / √n` converges in distribution to
`B_{β(c)} / (1 - c^*)`. -/
theorem eq_clt_giant_core_end {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε)
    (hε : ε < giantFraction c / 2) :
    TendstoInDistribution
      (fun (n : ℕ) g ↦ ((coreGiantEndIndex ε n g : ℝ) - giantFraction c * (n : ℝ)) / √(n : ℝ))
      atTop
      (fun ω ↦ gluedWienerPath ω ⟨giantFraction c, (giantFraction_pos hc).le⟩ /
        (1 - c * (1 - giantFraction c)))
      (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)) stdWienerInfinitePi :=
  tendstoInDistribution_of_coupled_clt hc
    (fun n ↦ (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_walkCoreGiantEnd ε n)).sub measurable_const).div_const _)
    (tendstoInMeasure_coupled_coreGiantEnd_sub hc hε0 hε)

/-- **Core giant sub-excursion size CLT (`arXiv:2211.01828`, lines 252 & 266)**: for `c > 1` and
`0 < ε < β(c) / 2`, `(\tilde{J}^{(n)} - \tilde{I}^{(n)} - β(c) n) / √n` converges in distribution
to `B_{β(c)} / (1 - c^*)`. -/
theorem eq_clt_giant_core_subexcursion_size {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε)
    (hε : ε < giantFraction c / 2) :
    TendstoInDistribution
      (fun (n : ℕ) g ↦
        (((coreGiantEndIndex ε n g - coreGiantStartIndex ε n g : ℕ) : ℝ) -
          giantFraction c * (n : ℝ)) / √(n : ℝ))
      atTop
      (fun ω ↦ gluedWienerPath ω ⟨giantFraction c, (giantFraction_pos hc).le⟩ /
        (1 - c * (1 - giantFraction c)))
      (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)) stdWienerInfinitePi := by
  let φ (n : ℕ) (S : ℕ → ℤ) : ℝ :=
    (((walkCoreGiantEnd ε n S - walkCoreGiantStart ε n S : ℕ) : ℝ) -
      giantFraction c * (n : ℝ)) / √(n : ℝ)
  have hφ (n : ℕ) : Measurable (φ n) :=
    (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((measurable_walkCoreGiantEnd ε n).sub (measurable_walkCoreGiantStart ε n))).sub
      measurable_const).div_const _
  have hsub := tendstoInMeasure_sub_zero (tendstoInMeasure_coupled_coreGiantEnd_sub hc hε0 hε)
    (tendstoInMeasure_coupled_coreGiantStart_div_sqrt hc hε0 hε)
  have hsub_eq : ((fun (n : ℕ) ω ↦ φ n (coupledWalk c n ω)) -
      (fun (n : ℕ) ω ↦
        stdPoissonScaledCadlag (n : ℝ) ω ⟨giantFraction c, (giantFraction_pos hc).le⟩ /
          (1 - c * (1 - giantFraction c)))) =
      (((fun (n : ℕ) ω ↦
          ((walkCoreGiantEnd ε n (coupledWalk c n ω) : ℝ) - giantFraction c * (n : ℝ)) /
            √(n : ℝ)) -
        (fun (n : ℕ) ω ↦
          stdPoissonScaledCadlag (n : ℝ) ω ⟨giantFraction c, (giantFraction_pos hc).le⟩ /
            (1 - c * (1 - giantFraction c)))) -
        (fun (n : ℕ) ω ↦ (walkCoreGiantStart ε n (coupledWalk c n ω) : ℝ) / √(n : ℝ))) := by
    funext n ω
    simp only [Pi.sub_apply, φ]
    have hle : walkCoreGiantStart ε n (coupledWalk c n ω) ≤
        walkCoreGiantEnd ε n (coupledWalk c n ω) := firstHitBelow_ge _ _ _
    rw [Nat.cast_sub hle]; ring
  exact tendstoInDistribution_of_coupled_clt hc hφ (hsub_eq ▸ hsub)

/-- **Core giant component size CLT (`arXiv:2211.01828`, Section 2.2, line 266)**: for every
`c > 1`, the rescaled largest connected component size
`(maxComponentSize (coreGraph g) - β(c) n) / √n` under `G_{Poi}(n, c / n)` converges in
distribution to `B_{β(c)} / (1 - c^*)`, where `c^* = c (1 - β(c))` and `B` is standard Brownian
motion on `stdWienerInfinitePi`. -/
theorem eq_clt_giant_core_size {c : ℝ} (hc : 1 < c) :
    TendstoInDistribution
      (fun (n : ℕ) g ↦
        ((maxComponentSize (coreGraph g) : ℝ) - giantFraction c * (n : ℝ)) / √(n : ℝ))
      atTop
      (fun ω ↦ gluedWienerPath ω ⟨giantFraction c, (giantFraction_pos hc).le⟩ /
        (1 - c * (1 - giantFraction c)))
      (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)) stdWienerInfinitePi := by
  have hβ0 : 0 < giantFraction c := giantFraction_pos hc
  set ε : ℝ := giantFraction c / 4
  have hε0 : 0 < ε := by positivity
  have hε : ε < giantFraction c / 2 := by dsimp only [ε]; linarith
  let μ (n : ℕ) : Measure PoissonERGraph := poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)
  let U (n : ℕ) (g : PoissonERGraph) : ℝ :=
    (((giantEndIndex ε n g - giantStartIndex ε n g : ℕ) : ℝ) - giantFraction c * (n : ℝ)) / √(n : ℝ)
  let L (n : ℕ) (g : PoissonERGraph) : ℝ :=
    (((coreGiantEndIndex ε n g - coreGiantStartIndex ε n g : ℕ) : ℝ) -
      giantFraction c * (n : ℝ)) / √(n : ℝ)
  let Y (n : ℕ) (g : PoissonERGraph) : ℝ :=
    ((maxComponentSize (coreGraph g) : ℝ) - giantFraction c * (n : ℝ)) / √(n : ℝ)
  have hY_meas (n : ℕ) : AEMeasurable (Y n) (μ n) :=
    (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      measurable_maxComponentSize_coreGraph).sub measurable_const).div_const _ |>.aemeasurable
  have hUL_zero : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ μ n {g | η ≤ |U n g - L n g|}) atTop (𝓝 0) := by
    intro η hη
    let φU (n : ℕ) (S : ℕ → ℤ) : ℝ :=
      (((walkGiantEnd ε n S - walkGiantStart ε n S : ℕ) : ℝ) - giantFraction c * (n : ℝ)) / √(n : ℝ)
    let φL (n : ℕ) (S : ℕ → ℤ) : ℝ :=
      (((walkCoreGiantEnd ε n S - walkCoreGiantStart ε n S : ℕ) : ℝ) -
        giantFraction c * (n : ℝ)) / √(n : ℝ)
    have hφU (n : ℕ) : Measurable (φU n) :=
      (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        ((measurable_walkGiantEnd ε n).sub (measurable_walkGiantStart ε n))).sub
        measurable_const).div_const _
    have hφL (n : ℕ) : Measurable (φL n) :=
      (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        ((measurable_walkCoreGiantEnd ε n).sub (measurable_walkCoreGiantStart ε n))).sub
        measurable_const).div_const _
    have hdiff := tendstoInMeasure_sub_zero
      (tendstoInMeasure_sub_zero (tendstoInMeasure_coupled_giantEnd_sub hc hε0 hε)
        (tendstoInMeasure_coupled_giantStart_div_sqrt hc hε0 hε))
      (tendstoInMeasure_sub_zero (tendstoInMeasure_coupled_coreGiantEnd_sub hc hε0 hε)
        (tendstoInMeasure_coupled_coreGiantStart_div_sqrt hc hε0 hε))
    have hdiff_eq : ∀ n ω, ((((fun (n : ℕ) ω ↦
            ((walkGiantEnd ε n (coupledWalk c n ω) : ℝ) - giantFraction c * (n : ℝ)) / √(n : ℝ)) -
          (fun (n : ℕ) ω ↦
            stdPoissonScaledCadlag (n : ℝ) ω ⟨giantFraction c, hβ0.le⟩ /
              (1 - c * (1 - giantFraction c)))) -
          (fun (n : ℕ) ω ↦ (walkGiantStart ε n (coupledWalk c n ω) : ℝ) / √(n : ℝ))) -
        (((fun (n : ℕ) ω ↦
            ((walkCoreGiantEnd ε n (coupledWalk c n ω) : ℝ) -
              giantFraction c * (n : ℝ)) / √(n : ℝ)) -
          (fun (n : ℕ) ω ↦
            stdPoissonScaledCadlag (n : ℝ) ω ⟨giantFraction c, hβ0.le⟩ /
              (1 - c * (1 - giantFraction c)))) -
          (fun (n : ℕ) ω ↦ (walkCoreGiantStart ε n (coupledWalk c n ω) : ℝ) / √(n : ℝ)))) n ω =
        φU n (coupledWalk c n ω) - φL n (coupledWalk c n ω) := fun n ω ↦ by
      have hle1 : walkGiantStart ε n (coupledWalk c n ω) ≤ walkGiantEnd ε n (coupledWalk c n ω) :=
        firstHitBelow_ge _ _ _
      have hle2 : walkCoreGiantStart ε n (coupledWalk c n ω) ≤
          walkCoreGiantEnd ε n (coupledWalk c n ω) := firstHitBelow_ge _ _ _
      simp only [Pi.sub_apply, φU, φL]
      rw [Nat.cast_sub hle1, Nat.cast_sub hle2]; ring
    refine ((tendstoInMeasure_iff_norm.mp hdiff) η hη).congr fun n ↦ ?_
    have hmeas_diff : Measurable fun S : ℕ → ℤ ↦ |φU n S - φL n S| :=
      continuous_abs.measurable.comp ((hφU n).sub (hφL n))
    have h1 := ((identDistrib_lukasiewiczWalk_coupledWalk c n).comp hmeas_diff).measure_mem_eq
      (measurableSet_Ici (a := η))
    have h2 : stdExpSpace {ω | η ≤ |φU n (coupledWalk c n ω) - φL n (coupledWalk c n ω)|} =
        μ n {g | η ≤ |U n g - L n g|} := h1.symm
    rw [← h2]; congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs]
    rw [hdiff_eq n ω]
  have hsqueeze : Tendsto (fun n ↦ μ n {g |
      ¬ (coreGiantEndIndex ε n g - coreGiantStartIndex ε n g ≤ maxComponentSize (coreGraph g) ∧
        maxComponentSize (coreGraph g) ≤ giantEndIndex ε n g - giantStartIndex ε n g)})
      atTop (𝓝 0) := by
    let B₁ (n : ℕ) : Set PoissonERGraph :=
      {g | giantStartIndex ε n g + 1 ≤ ⌊ε * (n : ℝ)⌋₊ ∧ ⌊ε * (n : ℝ)⌋₊ < giantEndIndex ε n g}ᶜ
    let B₂ (n : ℕ) : Set PoissonERGraph :=
      {g | giantFraction c / 4 ≤ |(coreGiantEndIndex ε n g : ℝ) / (n : ℝ) - giantFraction c|}
    let B₃ (n : ℕ) : Set PoissonERGraph :=
      {g | giantFraction c / 4 ≤ (coreGiantStartIndex ε n g : ℝ) / (n : ℝ)}
    let B₄ (n : ℕ) : Set PoissonERGraph :=
      {g | giantFraction c / 4 ≤ (secondMaxComponentSize (coreGraph g) : ℝ) / (n : ℝ)}
    have hB₁ : Tendsto (fun n ↦ μ n (B₁ n)) atTop (𝓝 0) := by
      have hsub := ENNReal.Tendsto.sub tendsto_const_nhds
        (tendsto_prob_giantStartIndex_lt_horizon_lt_giantEndIndex hc hε0 hε)
        (Or.inl ENNReal.one_ne_top)
      rw [tsub_self] at hsub
      refine hsub.congr fun n ↦ (prob_compl_eq_one_sub ?_).symm
      exact (measurableSet_le ((measurable_giantStartIndex ε n).add measurable_const)
        measurable_const).inter (measurableSet_lt measurable_const (measurable_giantEndIndex ε n))
    have hsum : Tendsto (fun n ↦ μ n (B₁ n) + (μ n (B₂ n) + (μ n (B₃ n) + μ n (B₄ n))))
        atTop (𝓝 0) := by
      simpa only [add_zero] using hB₁.add
        ((tendsto_prob_coreGiantEndIndex_div hc hε0 hε hε0).add
          ((tendsto_prob_coreGiantStartIndex_div hc hε0 hε hε0).add
            (cor_giant_supercritical_second hc hε0)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsub : {g | ¬ (coreGiantEndIndex ε n g - coreGiantStartIndex ε n g ≤
          maxComponentSize (coreGraph g) ∧
          maxComponentSize (coreGraph g) ≤ giantEndIndex ε n g - giantStartIndex ε n g)} ⊆
        B₁ n ∪ (B₂ n ∪ (B₃ n ∪ B₄ n)) := by
      intro g hg
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not, not_le,
        B₁, B₂, B₃, B₄] at hnot
      rcases hnot with ⟨⟨hI1_le, hM_lt_J⟩, hJt_close, hIt_small, hsec_small⟩
      obtain ⟨_, hIt_lt_Jt, _, C₀, _, hC₀_ge, hC₀_le⟩ := argmin_excursion_component_card_ge g
        (fun j hj ↦ earliestArgminOn_lt (Nat.zero_le j) hj) hI1_le hM_lt_J
        (earliestArgminOn_ge _ _ _) (earliestArgminOn_le hI1_le)
        (fun j h1 h2 ↦ earliestArgminOn_lt h1 h2)
      change coreGiantStartIndex ε n g < coreGiantEndIndex ε n g at hIt_lt_Jt
      change coreGiantEndIndex ε n g - coreGiantStartIndex ε n g ≤ C₀.supp.ncard at hC₀_ge
      change C₀.supp.ncard ≤ giantEndIndex ε n g - giantStartIndex ε n g - 1 at hC₀_le
      have hlow : coreGiantEndIndex ε n g - coreGiantStartIndex ε n g ≤
          maxComponentSize (coreGraph g) := hC₀_ge.trans (le_maxComponentSize C₀)
      have hsec_lt_C₀ : secondMaxComponentSize (coreGraph g) < C₀.supp.ncard := by
        have hdiff_gt : giantFraction c / 2 <
            ((coreGiantEndIndex ε n g - coreGiantStartIndex ε n g : ℕ) : ℝ) / (n : ℝ) := by
          rw [Nat.cast_sub hIt_lt_Jt.le, sub_div]; linarith [(abs_lt.mp hJt_close).1, hIt_small]
        have hlt_real : (secondMaxComponentSize (coreGraph g) : ℝ) / (n : ℝ) <
            (C₀.supp.ncard : ℝ) / (n : ℝ) := by
          have := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hC₀_ge) hnR.le
          linarith
        exact Nat.cast_lt (α := ℝ).mp ((div_lt_div_iff_of_pos_right hnR).mp hlt_real)
      have hhi : maxComponentSize (coreGraph g) ≤
          giantEndIndex ε n g - giantStartIndex ε n g := by
        rw [maxComponentSize_le_iff]; intro C
        by_cases hC : C = C₀
        · subst hC; omega
        · have hmin := secondMaxComponentSize_le_iff.mp le_rfl C C₀ hC
          rcases min_cases C.supp.ncard C₀.supp.ncard with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
      exact hg ⟨hlow, hhi⟩
    calc μ n {g | ¬ (coreGiantEndIndex ε n g - coreGiantStartIndex ε n g ≤
            maxComponentSize (coreGraph g) ∧
            maxComponentSize (coreGraph g) ≤ giantEndIndex ε n g - giantStartIndex ε n g)}
      _ ≤ μ n (B₁ n ∪ (B₂ n ∪ (B₃ n ∪ B₄ n))) := measure_mono hsub
      _ ≤ μ n (B₁ n) + (μ n (B₂ n) + (μ n (B₃ n) + μ n (B₄ n))) :=
        (measure_union_le _ _).trans (add_le_add le_rfl
          ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge'
    (eq_clt_giant_stack_size hc hε0 hε) hY_meas fun η hη ↦ ?_
  have hsum : Tendsto (fun n ↦ μ n {g | η ≤ |U n g - L n g|} + μ n {g |
      ¬ (coreGiantEndIndex ε n g - coreGiantStartIndex ε n g ≤ maxComponentSize (coreGraph g) ∧
        maxComponentSize (coreGraph g) ≤ giantEndIndex ε n g - giantStartIndex ε n g)})
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hUL_zero η hη).add hsqueeze
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hrt : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  refine (measure_mono fun g hg ↦ ?_).trans (measure_union_le _ _)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_not] at hnot
  rcases hnot with ⟨hUL_lt, hlow, hhi⟩
  have hL_le_Y : L n g ≤ Y n g :=
    div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hlow) _) hrt.le
  have hY_le_U : Y n g ≤ U n g :=
    div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hhi) _) hrt.le
  have hYU : |Y n g - U n g| ≤ |U n g - L n g| := by
    rw [abs_of_nonpos (sub_nonpos.mpr hY_le_U),
      abs_of_nonneg (sub_nonneg.mpr (hL_le_Y.trans hY_le_U))]
    linarith
  have hge : η ≤ |Y n g - U n g| := by simpa only [Set.mem_ofPred_eq, Real.dist_eq] using hg
  linarith

end Papers.arxiv_2211_01828
