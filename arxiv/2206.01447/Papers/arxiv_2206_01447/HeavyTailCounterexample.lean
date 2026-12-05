module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laya Ghodrati, Victor M. Panaretos,
   "Minimax Rate for Optimal Transport Regression Between Distributions", arXiv:2206.01447v1,
   https://arxiv.org/abs/2206.01447. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01447.Defs
public import Papers.arxiv_2206_01447.IsotonicEmbedding
public import Papers.arxiv_2206_01447.FrechetLSEstimator

/-!
# Heavy-Tailed Counterexample to Literal Corollary 3.2

This module provides a formal Case-2 refutation of literal Corollary 3.2 of `arXiv:2206.01447v1`
(`paper.tex`, lines 187–192 and 210–212) under bare Model `(1)` and Assumptions 2.1–2.3
(`Defs.lean`) without compact-range or higher-moment tail restrictions on the additive noise
maps $T_{\epsilon_i}$.

## Main definitions

- `heavyTailWeight`, `heavyTailVal`, `heavyTailBaseMeasure`, `heavyTailMeasure`: a symmetric
  heavy-tailed $L^1$ probability measure on $\mathbb{R}$ with mean $0$ and polynomial right tail
  $\mathbb{P}(Z \ge 6N) \asymp N^{-5/4}$.
- `heavyTailNoise`, `heavyTailOTLaw`: an admissible `OTRegressionLaw 0 1 N` on the
  non-degenerate interval $\Omega = [0, 1]$ with $Q = \mathrm{Unif}([0, 1])$ and additive i.i.d.
  shifts $T_{\epsilon_i}(x) = x + Z_i$.
- `zeroIntervalMap`: the identically zero regression map $T_0 \equiv 0$ on $[0, 1]$.

## Main results

- `integrable_id_heavyTailMeasure`, `integral_abs_heavyTailMeasure_le`,
  `integral_id_heavyTailMeasure`, `heavyTailMeasure_tail_ge`, `heavyTailMeasure_tail_le`:
  integrability, unbiasedness, and two-sided $N^{-5/4}$ / $N^{-1}$ tail bounds for
  `heavyTailMeasure`.
- `diracFrechetLSEstimator_ae_isFrechetLSEstimator_heavyTail`: confirms that an almost-sure
  Fréchet least-squares estimator exists under `heavyTailOTLaw N`.
- `isFrechetLSEstimator_dirac_forcing`: deterministic outlier forcing showing
  $(T(X_{i_0}) : \mathbb{R}) = 1$ for any Fréchet least-squares minimizer when $Y_{i_0} \ge 6N$
  and $\sum_{j \neq i_0} |Y_j| \le 4N$.
- `heavyTail_ae_isFrechetLSEstimator_l2Risk_ge`: universal $\Omega(N^{-1/4})$ lower bound on
  both the $L^2(Q)$ and squared-$L^2(Q)$ risks of every a.s. Fréchet least-squares estimator
  under `heavyTailOTLaw N`.
- `not_frechetLS_l2Risk_le_const_mul_rpow_neg_one_third`,
  `not_frechetLS_l2SqRisk_le_const_mul_rpow_neg_two_thirds`,
  `diracFrechetLSEstimator_heavyTail_not_l2Risk_le`,
  `diracFrechetLSEstimator_heavyTail_not_l2SqRisk_le`: formal refutations of the literal
  $O(N^{-1/3})$ and $O(N^{-2/3})$ Corollary 3.2 rates under Assumptions 2.1–2.3 alone.
- `heavyTailOTLaw_admissible_nonvacuity`: unconditional non-vacuity witness on $[0, 1]$.

## References

- L. Ghodrati and V. M. Panaretos, "Minimax Rate for Optimal Transport Regression Between
  Distributions", `arXiv:2206.01447v1` (2022), Section 2 (Assumptions 2.1–2.3, lines 187–192)
  and Section 3 (Corollary 3.2, lines 210–212).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2206_01447

open scoped Papers.arxiv_2206_01447

/-! ### 1. Symmetric Heavy-Tailed $L^1$ Probability Law on $\mathbb{R}$ -/

section HeavyTailLaw

/-- Unnormalized dyadic weights $(31/64) \cdot (1/32)^k$ on `ℕ × Bool`. -/
@[expose] def heavyTailWeight (p : ℕ × Bool) : ℝ≥0∞ :=
  (31 : ℝ≥0∞) / 64 * (1 / 32 : ℝ≥0∞) ^ p.1

/-- Signed dyadic support values $\pm 16^k$ on `ℕ × Bool`. -/
@[expose] def heavyTailVal (p : ℕ × Bool) : ℝ :=
  if p.2 then (16 : ℝ) ^ p.1 else -(16 : ℝ) ^ p.1

/-- Symmetric discrete base probability measure on `ℕ × Bool`. -/
@[expose] def heavyTailBaseMeasure : Measure (ℕ × Bool) :=
  Measure.count.withDensity heavyTailWeight

/-- Symmetric heavy-tailed $L^1$ probability measure on $\mathbb{R}$ with zero mean and
$\mathbb{P}(Z \ge 6N) \asymp N^{-5/4}$. -/
@[expose] def heavyTailMeasure : Measure ℝ :=
  heavyTailBaseMeasure.map heavyTailVal

private lemma ennreal_eq_of_toReal_eq {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : a.toReal = b.toReal) : a = b :=
  (ENNReal.toReal_eq_toReal_iff' ha hb).mp h

private lemma ennreal_one_sub_inv32 : (1 : ℝ≥0∞) - 1 / 32 = 31 / 32 := by
  have hle : (1 : ℝ≥0∞) / 32 ≤ 1 := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; norm_num
  refine ennreal_eq_of_toReal_eq (by finiteness) (by finiteness) ?_
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

/-- `heavyTailBaseMeasure` is a probability measure on `ℕ × Bool`. -/
scoped instance isProbabilityMeasure_heavyTailBaseMeasure :
    IsProbabilityMeasure heavyTailBaseMeasure := by
  refine ⟨?_⟩
  rw [heavyTailBaseMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_count, tsum_prod']
  have hpair : ∀ k : ℕ, ∑' b : Bool, heavyTailWeight (k, b) =
      (31 : ℝ≥0∞) / 32 * (1 / 32 : ℝ≥0∞) ^ k := fun k ↦ by
    rw [tsum_fintype, Fintype.sum_bool]
    simp only [heavyTailWeight, ← add_mul]
    congr 1
    refine ennreal_eq_of_toReal_eq (by finiteness) (by finiteness) ?_
    simp only [← two_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    norm_num
  simp_rw [hpair, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [ennreal_one_sub_inv32, ENNReal.inv_div (by norm_num) (by norm_num)]
  refine ennreal_eq_of_toReal_eq (by finiteness) ENNReal.one_ne_top ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

/-- `heavyTailMeasure` is a probability measure on $\mathbb{R}$. -/
scoped instance isProbabilityMeasure_heavyTailMeasure :
    IsProbabilityMeasure heavyTailMeasure :=
  ⟨by rw [heavyTailMeasure, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma lintegral_ofReal_abs_heavyTailVal :
    ∫⁻ p : ℕ × Bool, ENNReal.ofReal |heavyTailVal p| ∂heavyTailBaseMeasure = 31 / 16 := by
  rw [heavyTailBaseMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
    (measurable_of_countable _), lintegral_count, tsum_prod']
  have hterm : ∀ k : ℕ, ∀ b : Bool,
      (heavyTailWeight * fun p ↦ ENNReal.ofReal |heavyTailVal p|) (k, b) =
        (31 : ℝ≥0∞) / 64 * (1 / 2 : ℝ≥0∞) ^ k := fun k b ↦ by
    have habs : |heavyTailVal (k, b)| = (16 : ℝ) ^ k := by
      cases b <;> simp [heavyTailVal, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ k)]
    simp only [Pi.mul_apply, heavyTailWeight, habs, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 16)]
    rw [show ENNReal.ofReal (16 : ℝ) = (16 : ℝ≥0∞) by norm_num, mul_assoc, ← mul_pow]
    congr 2
    exact ennreal_eq_of_toReal_eq (by finiteness) (by finiteness) (by simp; norm_num)
  have hpair : ∀ k : ℕ,
      ∑' b : Bool, (heavyTailWeight * fun p ↦ ENNReal.ofReal |heavyTailVal p|) (k, b) =
        (31 : ℝ≥0∞) / 32 * (1 / 2 : ℝ≥0∞) ^ k := fun k ↦ by
    simp_rw [hterm k, tsum_fintype, Fintype.sum_bool, ← two_mul, ← mul_assoc]
    congr 1
    exact ennreal_eq_of_toReal_eq (by finiteness) (by finiteness) (by simp; norm_num)
  simp_rw [hpair, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hle : (1 : ℝ≥0∞) / 2 ≤ 1 := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; norm_num
  have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 :=
    ennreal_eq_of_toReal_eq (by finiteness) (by finiteness) (by
      rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      norm_num)
  rw [hsub, show ((1 / 2 : ℝ≥0∞))⁻¹ = 2 from by simp]
  refine ennreal_eq_of_toReal_eq (by finiteness) (by finiteness) ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  norm_num

/-- The identity map $z \mapsto z$ is integrable under `heavyTailMeasure`. -/
theorem integrable_id_heavyTailMeasure : Integrable (fun z : ℝ ↦ z) heavyTailMeasure := by
  refine (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_of_countable heavyTailVal).aemeasurable).mpr
    ⟨(measurable_of_countable heavyTailVal).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]; simp_rw [Real.eNorm_eq_ofReal_abs]
  change ∫⁻ p : ℕ × Bool, ENNReal.ofReal |heavyTailVal p| ∂heavyTailBaseMeasure < ∞
  rw [lintegral_ofReal_abs_heavyTailVal]
  exact ENNReal.div_lt_top (by norm_num) (by norm_num)

/-- Exact first absolute moment $\int |z|\,\mathrm{d}\mu = 31/16$ of `heavyTailMeasure`. -/
theorem integral_abs_heavyTailMeasure : ∫ z : ℝ, |z| ∂heavyTailMeasure = 31 / 16 := by
  rw [heavyTailMeasure, integral_map (measurable_of_countable _).aemeasurable
    continuous_abs.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (measurable_of_countable _).aestronglyMeasurable, lintegral_ofReal_abs_heavyTailVal]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]

/-- Upper bound $\int |z|\,\mathrm{d}\mu \le 2$ on the first absolute moment of
`heavyTailMeasure`. -/
theorem integral_abs_heavyTailMeasure_le : ∫ z : ℝ, |z| ∂heavyTailMeasure ≤ 2 := by
  rw [integral_abs_heavyTailMeasure]; norm_num

/-- `heavyTailMeasure` has mean zero: $\int z\,\mathrm{d}\mu = 0$. -/
theorem integral_id_heavyTailMeasure : ∫ z : ℝ, z ∂heavyTailMeasure = 0 := by
  let flipEquiv : ℕ × Bool ≃ᵐ ℕ × Bool :=
    { toFun := fun p ↦ (p.1, !p.2), invFun := fun p ↦ (p.1, !p.2)
      left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
      right_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  have hmp : MeasurePreserving flipEquiv heavyTailBaseMeasure heavyTailBaseMeasure := by
    refine ⟨measurable_of_countable _, ?_⟩
    ext s _
    rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete),
      heavyTailBaseMeasure, withDensity_apply _ (MeasurableSet.of_discrete),
      withDensity_apply _ (MeasurableSet.of_discrete),
      ← lintegral_indicator (MeasurableSet.of_discrete),
      ← lintegral_indicator (MeasurableSet.of_discrete), lintegral_count, lintegral_count,
      ← flipEquiv.toEquiv.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : p ∈ s
    · rw [Set.indicator_of_mem (by simpa [flipEquiv] using hp), Set.indicator_of_mem hp]; rfl
    · rw [Set.indicator_of_notMem (by simpa [flipEquiv] using hp), Set.indicator_of_notMem hp]
  have h1 : ∫ z : ℝ, z ∂heavyTailMeasure =
      ∫ p : ℕ × Bool, heavyTailVal p ∂heavyTailBaseMeasure :=
    integral_map (measurable_of_countable _).aemeasurable measurable_id.aestronglyMeasurable
  have h2 : ∫ p : ℕ × Bool, heavyTailVal (flipEquiv p) ∂heavyTailBaseMeasure =
      ∫ p : ℕ × Bool, heavyTailVal p ∂heavyTailBaseMeasure := hmp.integral_comp' heavyTailVal
  have h3 : (fun p : ℕ × Bool ↦ heavyTailVal (flipEquiv p)) = fun p ↦ -heavyTailVal p := by
    ext ⟨_, b⟩; cases b <;> simp [flipEquiv, heavyTailVal]
  rw [h3, integral_neg] at h2
  linarith

private lemma exists_pow16_minimal {N : ℕ} (hN : 1 ≤ N) :
    ∃ k₀ : ℕ, 6 * N ≤ 16 ^ k₀ ∧ 16 ^ k₀ < 96 * N ∧ ∀ k : ℕ, 6 * N ≤ 16 ^ k → k₀ ≤ k := by
  have hex : ∃ k : ℕ, 6 * N ≤ 16 ^ k := ⟨6 * N, calc 6 * N ≤ 2 ^ (6 * N) := Nat.lt_two_pow_self.le
    _ ≤ 16 ^ (6 * N) := Nat.pow_le_pow_left (by norm_num) _⟩
  classical
  have hk₀_ge : 6 * N ≤ 16 ^ Nat.find hex := Nat.find_spec hex
  have hk₀_pos : 1 ≤ Nat.find hex :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at hk₀_ge; omega
  have hk₀_prev : 16 ^ (Nat.find hex - 1) < 6 * N := by
    by_contra hnot
    exact Nat.find_min hex (Nat.sub_lt hk₀_pos Nat.one_pos) (not_lt.mp hnot)
  have hk₀_lt : 16 ^ Nat.find hex < 96 * N := calc
    16 ^ Nat.find hex = 16 ^ (Nat.find hex - 1 + 1) := by congr 1; omega
    _ = 16 ^ (Nat.find hex - 1) * 16 := pow_succ 16 (Nat.find hex - 1)
    _ < (6 * N) * 16 := Nat.mul_lt_mul_of_pos_right hk₀_prev (by norm_num)
    _ = 96 * N := by ring
  exact ⟨Nat.find hex, hk₀_ge, hk₀_lt, fun k hk ↦ by
    by_contra hlt; exact Nat.find_min hex (not_le.mp hlt) hk⟩

private lemma tsum_heavyTailWeight_ge (k₀ : ℕ) :
    ∑' k : ℕ, (if k₀ ≤ k then heavyTailWeight (k, true) else 0) =
      (1 / 2 : ℝ≥0∞) * (1 / 32 : ℝ≥0∞) ^ k₀ := by
  let g : ℕ → ℝ≥0∞ := fun k ↦ if k₀ ≤ k then heavyTailWeight (k, true) else 0
  change ∑' k : ℕ, g k = _
  have hsplit : ∑' k : ℕ, g k = (∑ k ∈ Finset.range k₀, g k) + ∑' m : ℕ, g (m + k₀) :=
    ((CompleteLattice.summable (f := fun m ↦ g (m + k₀))).hasSum.sum_range_add
      (k := k₀)).tsum_eq
  have hzero : ∑ k ∈ Finset.range k₀, g k = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      ite_eq_right_iff.mpr fun hle ↦ False.elim ((Finset.mem_range.mp hk).not_ge hle)
  have hshift : (∑' m : ℕ, g (m + k₀)) =
      ((31 : ℝ≥0∞) / 64 * (1 / 32 : ℝ≥0∞) ^ k₀) * ∑' m : ℕ, (1 / 32 : ℝ≥0∞) ^ m := by
    rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    simp only [g, Nat.le_add_left k₀ m, ↓reduceIte, heavyTailWeight, pow_add]; ring
  have hcoeff : (31 : ℝ≥0∞) / 64 * ((1 : ℝ≥0∞) - 1 / 32)⁻¹ = 1 / 2 := by
    rw [ennreal_one_sub_inv32, ENNReal.inv_div (by norm_num) (by norm_num)]
    refine ennreal_eq_of_toReal_eq (by finiteness) (by finiteness) ?_
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  rw [hsplit, hzero, zero_add, hshift, ENNReal.tsum_geometric, mul_assoc,
    mul_comm ((1 / 32 : ℝ≥0∞) ^ k₀), ← mul_assoc, hcoeff]

private lemma heavyTailMeasure_Ici_eq {N : ℕ} (hN : 1 ≤ N) :
    ∃ k₀ : ℕ, 6 * N ≤ 16 ^ k₀ ∧ 16 ^ k₀ < 96 * N ∧
      heavyTailMeasure {z : ℝ | 6 * (N : ℝ) ≤ z} =
        (1 / 2 : ℝ≥0∞) * (1 / 32 : ℝ≥0∞) ^ k₀ := by
  obtain ⟨k₀, hk₀_ge, hk₀_lt, hk₀_min⟩ := exists_pow16_minimal hN
  have hpre : heavyTailVal ⁻¹' {z : ℝ | 6 * (N : ℝ) ≤ z} =
      {p : ℕ × Bool | p.2 = true ∧ k₀ ≤ p.1} := by
    ext ⟨k, b⟩; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; constructor
    · intro hle; cases b with
      | false =>
        exfalso; simp only [heavyTailVal, Bool.false_eq_true, ↓reduceIte] at hle
        have hpos : (0 : ℝ) < 6 * (N : ℝ) := by positivity
        have hneg : -(16 : ℝ) ^ k ≤ 0 := by linarith [(by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ k)]
        linarith
      | true =>
        refine ⟨rfl, ?_⟩; simp only [heavyTailVal, ↓reduceIte] at hle
        exact hk₀_min k (by exact_mod_cast hle)
    · rintro ⟨rfl, hk⟩; simp only [heavyTailVal, ↓reduceIte]
      exact_mod_cast hk₀_ge.trans (Nat.pow_le_pow_right (by norm_num) hk)
  refine ⟨k₀, hk₀_ge, hk₀_lt, ?_⟩
  have hIci_meas : MeasurableSet {z : ℝ | 6 * (N : ℝ) ≤ z} := measurableSet_Ici
  rw [heavyTailMeasure, Measure.map_apply (measurable_of_countable _) hIci_meas,
    hpre, heavyTailBaseMeasure, withDensity_apply _ (MeasurableSet.of_discrete),
    ← lintegral_indicator (MeasurableSet.of_discrete), lintegral_count, tsum_prod']
  have hbool : ∀ k : ℕ,
      ∑' b : Bool, ({p : ℕ × Bool | p.2 = true ∧ k₀ ≤ p.1}.indicator heavyTailWeight) (k, b) =
        if k₀ ≤ k then heavyTailWeight (k, true) else 0 := fun k ↦ by
    rw [tsum_fintype, Fintype.sum_bool]
    by_cases hk : k₀ ≤ k <;> simp only [hk, Set.indicator_of_mem, Set.indicator_of_notMem,
      Set.mem_ofPred_eq, and_self, and_true, and_false, Bool.false_eq_true,
      not_false_eq_true, add_zero, ↓reduceIte]
  simp_rw [hbool]
  exact tsum_heavyTailWeight_ge k₀

/-- Polynomial $N^{-5/4}$ lower bound on the upper tail $\mathbb{P}(Z \ge 6N)$ of
`heavyTailMeasure` for all $N \ge 1$. -/
theorem heavyTailMeasure_tail_ge {N : ℕ} (hN : 1 ≤ N) :
    (31 / (64 * 96 ^ 2 : ℝ)) * (N : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      (heavyTailMeasure {z : ℝ | 6 * (N : ℝ) ≤ z}).toReal := by
  obtain ⟨k₀, _, hk₀_lt, hmeas⟩ := heavyTailMeasure_Ici_eq hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_eq : ((32 : ℝ) ^ k₀) ^ 4 = ((16 : ℝ) ^ k₀) ^ 5 := by
    calc ((32 : ℝ) ^ k₀) ^ 4 = ((2 : ℝ) ^ 5) ^ (k₀ * 4) := by rw [← pow_mul]; norm_num
      _ = (2 : ℝ) ^ (5 * (k₀ * 4)) := (pow_mul _ _ _).symm
      _ = (2 : ℝ) ^ (4 * (k₀ * 5)) := by congr 1; ring
      _ = ((2 : ℝ) ^ 4) ^ (k₀ * 5) := pow_mul _ _ _
      _ = ((16 : ℝ) ^ k₀) ^ 5 := by rw [pow_mul]; norm_num
  have hlt_real : (16 : ℝ) ^ k₀ < 96 * (N : ℝ) := by exact_mod_cast hk₀_lt
  let B : ℝ := (96 : ℝ) ^ 2 * (N : ℝ) ^ (5 / 4 : ℝ)
  have hB_pow : B ^ 4 = (96 : ℝ) ^ 8 * (N : ℝ) ^ 5 := by
    dsimp only [B]
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul hN_pos.le]; norm_num
  have h32_le : (32 : ℝ) ^ k₀ ≤ B := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [hpow_eq, hB_pow]
    calc ((16 : ℝ) ^ k₀) ^ 5 ≤ (96 * (N : ℝ)) ^ 5 := by gcongr
      _ = (96 : ℝ) ^ 5 * (N : ℝ) ^ 5 := mul_pow _ _ _
      _ ≤ (96 : ℝ) ^ 8 * (N : ℝ) ^ 5 := by gcongr <;> norm_num
  rw [hmeas, ENNReal.toReal_mul, ENNReal.toReal_pow]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
  have hinv_le : B⁻¹ ≤ ((32 : ℝ) ^ k₀)⁻¹ := inv_anti₀ (by positivity) h32_le
  have hB_inv : B⁻¹ = (1 / (96 ^ 2 : ℝ)) * (N : ℝ) ^ (-(5 / 4 : ℝ)) := by
    dsimp only [B]; rw [mul_inv, Real.rpow_neg hN_pos.le]; ring
  calc (31 / (64 * 96 ^ 2 : ℝ)) * (N : ℝ) ^ (-(5 / 4 : ℝ))
      ≤ (2 : ℝ)⁻¹ * (1 / (96 ^ 2 : ℝ)) * (N : ℝ) ^ (-(5 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (2 : ℝ)⁻¹ * B⁻¹ := by rw [hB_inv]; ring
    _ ≤ (2 : ℝ)⁻¹ * ((32 : ℝ) ^ k₀)⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by norm_num)

/-- $O(N^{-1})$ upper bound $\mathbb{P}(Z \ge 6N) \le \frac{1}{12N}$ on the upper tail of
`heavyTailMeasure` for all $N \ge 1$. -/
theorem heavyTailMeasure_tail_le {N : ℕ} (hN : 1 ≤ N) :
    (heavyTailMeasure {z : ℝ | 6 * (N : ℝ) ≤ z}).toReal ≤ 1 / (12 * (N : ℝ)) := by
  obtain ⟨k₀, hk₀_ge, _, hmeas⟩ := heavyTailMeasure_Ici_eq hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hmeas, ENNReal.toReal_mul, ENNReal.toReal_pow]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
  have h32_ge : 6 * (N : ℝ) ≤ (32 : ℝ) ^ k₀ :=
    (by exact_mod_cast hk₀_ge : 6 * (N : ℝ) ≤ (16 : ℝ) ^ k₀).trans
      (pow_le_pow_left₀ (by positivity) (by norm_num) k₀)
  calc (2 : ℝ)⁻¹ * ((32 : ℝ) ^ k₀)⁻¹ ≤ (2 : ℝ)⁻¹ * (6 * (N : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h32_ge) (by norm_num)
    _ = (12 * (N : ℝ))⁻¹ := by rw [← mul_inv_rev]; congr 1; ring

end HeavyTailLaw

/-! ### 2. Admissible Heavy-Tailed OT Regression Law `heavyTailOTLaw` -/

section HeavyTailModel

/-- Additive i.i.d. heavy-tailed noise process $T_{\epsilon_i}(\omega)(x) = x + \omega_i$
satisfying `AssumptionNoise 0 1 N (Fin N → ℝ)`. -/
@[expose] def heavyTailNoise (N : ℕ) : AssumptionNoise 0 1 N (Fin N → ℝ) where
  prob := Measure.pi fun _ : Fin N ↦ heavyTailMeasure
  isProb := Measure.pi.instIsProbabilityMeasure _
  errMap := fun i ω x ↦ (x : ℝ) + ω i
  mono := fun _ _ _ _ hxy ↦ by
    have hxy' : (_ : ℝ) ≤ (_ : ℝ) := Subtype.coe_le_coe.mpr hxy
    linarith
  measurable_uncurry := fun i ↦
    (continuous_subtype_val.measurable.comp measurable_snd).add
      ((measurable_pi_apply i).comp measurable_fst)
  indep :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ (z : ℝ) (x : DomainInterval 0 1) ↦ (x : ℝ) + z)
      fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_const.add measurable_id
  identDistrib := fun i j ↦ by
    have hmap : ∀ k : Fin N,
        Measure.map (fun (ω : Fin N → ℝ) (x : DomainInterval 0 1) ↦ (x : ℝ) + ω k)
          (Measure.pi fun _ : Fin N ↦ heavyTailMeasure) =
          heavyTailMeasure.map (fun z (x : DomainInterval 0 1) ↦ (x : ℝ) + z) := fun k ↦ by
      have hg : Measurable (fun z (x : DomainInterval 0 1) ↦ (x : ℝ) + z) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_const.add measurable_id
      rw [show (fun (ω : Fin N → ℝ) (x : DomainInterval 0 1) ↦ (x : ℝ) + ω k) =
          (fun z (x : DomainInterval 0 1) ↦ (x : ℝ) + z) ∘ (fun ω : Fin N → ℝ ↦ ω k) from rfl,
        ← Measure.map_map hg (measurable_pi_apply k),
        (measurePreserving_eval (fun _ : Fin N ↦ heavyTailMeasure) k).map_eq]
    rw [hmap i, hmap j]
  unbiased := fun i ↦ Filter.Eventually.of_forall fun x _ ↦ by
    have hpres := measurePreserving_eval (fun _ : Fin N ↦ heavyTailMeasure) i
    have hint_eval : Integrable (fun ω : Fin N → ℝ ↦ ω i)
        (Measure.pi fun _ : Fin N ↦ heavyTailMeasure) := by
      refine (integrable_map_measure measurable_id.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp ?_
      rw [hpres.map_eq]; exact integrable_id_heavyTailMeasure
    rw [integral_add (integrable_const x) hint_eval, integral_const,
      ← integral_map (f := fun z : ℝ ↦ z) (φ := fun ω : Fin N → ℝ ↦ ω i)
        (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable,
      hpres.map_eq, integral_id_heavyTailMeasure]
    simp

/-- `IsProbabilityMeasure` instance for `(heavyTailNoise N).prob`. -/
scoped instance isProbabilityMeasure_heavyTailNoise_prob (N : ℕ) :
    IsProbabilityMeasure (heavyTailNoise N).prob :=
  (heavyTailNoise N).isProb

private lemma lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Type*} [MeasurableSpace E]
    {μ : Fin n → Measure E} [∀ i, SigmaFinite (μ i)]
    {f : Fin n → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → E, ∏ i : Fin n, f i (x i) ∂(Measure.pi μ) =
      ∏ i : Fin n, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm
    calc ∫⁻ x : Fin (n + 1) → E, ∏ i : Fin (n + 1), f i (x i) ∂(Measure.pi μ)
        = ∫⁻ p : E × (Fin n → E), f 0 p.1 * ∏ i : Fin n, f (Fin.succ i) (p.2 i)
            ∂((μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ)) := by
          rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
          refine lintegral_congr fun p ↦ ?_
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
      _ = (∫⁻ x, f 0 x ∂(μ 0)) *
            ∫⁻ y : Fin n → E, ∏ i : Fin n, f (Fin.succ i) (y i)
              ∂(Measure.pi fun i : Fin n ↦ μ i.succ) :=
          lintegral_prod_mul (hf 0).aemeasurable
            (Finset.measurable_prod Finset.univ fun (i : Fin n) _ ↦
              (hf (Fin.succ i)).comp (measurable_pi_apply i)).aemeasurable
      _ = ∏ i : Fin (n + 1), ∫⁻ x, f i x ∂(μ i) := by
          rw [ih fun i ↦ hf i.succ, Fin.prod_univ_succ]

private lemma pi_map_prod_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (N : ℕ) (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α × β → γ} (hf : Measurable f) :
    Measure.pi (fun _ : Fin N ↦ (μ.prod ν).map f) =
      ((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)).map
        (fun p i ↦ f (p.1 i, p.2 i)) := by
  have : IsProbabilityMeasure ((μ.prod ν).map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let φ : (Fin N → α) × (Fin N → β) → (Fin N → γ) := fun p i ↦ f (p.1 i, p.2 i)
  have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦
    hf.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hφ (MeasurableSet.univ_pi hs),
    Measure.prod_apply ((MeasurableSet.univ_pi hs).preimage hφ)]
  have hslice : ∀ x : Fin N → α,
      (Measure.pi fun _ : Fin N ↦ ν) (Prod.mk x ⁻¹' (φ ⁻¹' Set.univ.pi s)) =
        ∏ i : Fin N, ν (Prod.mk (x i) ⁻¹' (f ⁻¹' s i)) := fun x ↦ by
    rw [show Prod.mk x ⁻¹' (φ ⁻¹' Set.univ.pi s) =
        Set.univ.pi fun i : Fin N ↦ Prod.mk (x i) ⁻¹' (f ⁻¹' s i) from by ext y; simp [φ],
      Measure.pi_pi]
  simp_rw [hslice]
  rw [lintegral_fin_nat_prod_eq_prod
    (fun i ↦ measurable_measure_prodMk_left ((hs i).preimage hf))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply hf (hs i), Measure.prod_apply ((hs i).preimage hf)]

private lemma diracSampleEmbed_apply (N : ℕ) (s : Fin N → DomainInterval 0 1 × ℝ) (i : Fin N) :
    diracSampleEmbed N s i = (diracRegressor (s i).1, diracResponse (s i).2) :=
  rfl

private lemma diracUniformRegressorLaw_apply {S : Set (RegressorSpace 0 1)}
    (hS : MeasurableSet S) :
    diracUniformRegressorLaw S = unitIntervalUniform (diracRegressor ⁻¹' S) := by
  change (unitIntervalUniform.map diracRegressor) S = _
  exact Measure.map_apply measurable_diracRegressor hS

private lemma heavyTailOTLaw_sampleLaw_eq (N : ℕ)
    {Q : Measure (DomainInterval 0 1)} (T₀ : optimalTransportMapSet 0 1 Q) :
    ((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).prod (heavyTailNoise N).prob).map
        (diracSampleEmbed N ∘ fun p i ↦ (p.1 i, (T₀.1 (p.1 i) : ℝ) + p.2 i)) =
      Measure.map
        (fun p : (Fin N → RegressorSpace 0 1) × (Fin N → ℝ) ↦
          fun i ↦ (p.1 i, pushforwardMonotoneError ((heavyTailNoise N).mono i p.2)
            (pushforwardRegressor T₀.2 (p.1 i))))
        ((Measure.pi fun _ : Fin N ↦ diracUniformRegressorLaw).prod
          (heavyTailNoise N).prob) := by
  have hT₀ : Measurable T₀.1 := measurable_of_mem_optimalTransportMapSet T₀.2
  let ψ : (Fin N → DomainInterval 0 1) → (Fin N → RegressorSpace 0 1) :=
    fun X i ↦ diracRegressor (X i)
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun i ↦ measurable_diracRegressor.comp (measurable_pi_apply i)
  have hpi_reg : Measure.pi (fun _ : Fin N ↦ diracUniformRegressorLaw) =
      (Measure.pi fun _ : Fin N ↦ unitIntervalUniform).map ψ := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hψ (MeasurableSet.univ_pi hs),
      show ψ ⁻¹' Set.univ.pi s = Set.univ.pi fun i : Fin N ↦ diracRegressor ⁻¹' s i from by
        ext X; simp [ψ],
      Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ (diracUniformRegressorLaw_apply (hs i)).symm
  let F : (Fin N → RegressorSpace 0 1) × (Fin N → ℝ) →
      Fin N → RegressorSpace 0 1 × ResponseSpace :=
    fun p i ↦ (p.1 i, pushforwardMonotoneError ((heavyTailNoise N).mono i p.2)
      (pushforwardRegressor T₀.2 (p.1 i)))
  have hF : Measurable F := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      (((heavyTailNoise N).measurable_pushforwardMonotoneError i).comp
        (measurable_snd.prodMk ((measurable_pushforwardRegressor T₀.2).comp
          ((measurable_pi_apply i).comp measurable_fst))))
  have hcomp : F ∘ Prod.map ψ id =
      diracSampleEmbed N ∘ fun p i ↦ (p.1 i, (T₀.1 (p.1 i) : ℝ) + p.2 i) := by
    funext p i; refine Prod.ext rfl ?_
    simp only [Function.comp_apply, F, Prod.map_fst, ψ, diracSampleEmbed_apply]
    rw [pushforwardRegressor_dirac T₀.2 (p.1 i), pushforwardMonotoneError_dirac]; rfl
  symm
  calc Measure.map F ((Measure.pi fun _ : Fin N ↦ diracUniformRegressorLaw).prod
        (heavyTailNoise N).prob)
      = Measure.map F (((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).map ψ).prod
          ((heavyTailNoise N).prob.map id)) := by rw [hpi_reg, Measure.map_id]
    _ = Measure.map F (((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).prod
          (heavyTailNoise N).prob).map (Prod.map ψ id)) := by
          rw [Measure.map_prod_map _ _ hψ measurable_id]
    _ = ((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).prod
          (heavyTailNoise N).prob).map (F ∘ Prod.map ψ id) :=
          Measure.map_map hF (hψ.prodMap measurable_id)
    _ = _ := by rw [hcomp]

/-- Concrete heavy-tailed Dirac optimal transport regression model (`OTRegressionLaw 0 1 N`)
satisfying Model `(1)` and Assumptions 2.1–2.3 on $\Omega = [0, 1]$ with
$Q = \mathrm{Unif}([0, 1])$. -/
@[expose] def heavyTailOTLaw (N : ℕ) : OTRegressionLaw 0 1 N where
  hab := zero_le_one
  regressorLaw := diracUniformRegressorLaw
  isProb_regressorLaw := isProbabilityMeasure_diracUniformRegressorLaw
  Ω₀ := Fin N → ℝ
  instMeas_Ω₀ := inferInstance
  noise := heavyTailNoise N
  domains := fun T₀ ↦
    let hT₀ : Measurable T₀.1 := measurable_of_mem_optimalTransportMapSet T₀.2
    let f : DomainInterval 0 1 × ℝ → RegressorSpace 0 1 × ResponseSpace :=
      fun q ↦ (diracRegressor q.1, diracResponse ((T₀.1 q.1 : ℝ) + q.2))
    have hf : Measurable f :=
      (measurable_diracRegressor.comp measurable_fst).prodMk
        (measurable_diracResponse.comp
          ((continuous_subtype_val.measurable.comp (hT₀.comp measurable_fst)).add measurable_snd))
    { hab := zero_le_one
      pairLaw := (unitIntervalUniform.prod heavyTailMeasure).map f
      isProb_pairLaw := ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
      sampleLaw :=
        ((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).prod (heavyTailNoise N).prob).map
          (diracSampleEmbed N ∘ fun p i ↦ (p.1 i, (T₀.1 (p.1 i) : ℝ) + p.2 i))
      sampleLaw_eq := by
        change ((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).prod
            (Measure.pi fun _ : Fin N ↦ heavyTailMeasure)).map
            (fun p i ↦ f (p.1 i, p.2 i)) =
          Measure.pi fun _ : Fin N ↦ (unitIntervalUniform.prod heavyTailMeasure).map f
        exact (pi_map_prod_eq N unitIntervalUniform heavyTailMeasure hf).symm }
  sampleLaw_eq := fun T₀ ↦ by
    dsimp only
    exact heavyTailOTLaw_sampleLaw_eq N T₀

private lemma heavyTailOTLaw_regressorLaw (N : ℕ) :
    (heavyTailOTLaw N).regressorLaw = diracUniformRegressorLaw :=
  rfl

private lemma heavyTailOTLaw_sampleLaw (N : ℕ)
    (T₀ : optimalTransportMapSet 0 1 (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)) :
    (heavyTailOTLaw N).sampleLaw T₀ =
      ((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).prod (heavyTailNoise N).prob).map
        (diracSampleEmbed N ∘ fun p i ↦ (p.1 i, (T₀.1 (p.1 i) : ℝ) + p.2 i)) :=
  rfl

/-- The identically zero regression map $T_0 \equiv 0$ on $[0, 1]$. -/
@[expose] def zeroIntervalMap : DomainInterval 0 1 → DomainInterval 0 1 :=
  fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩

/-- `zeroIntervalMap` belongs to the parameter class $\mathcal{T}$ of `heavyTailOTLaw N`
(`AssumptionMaps`). -/
theorem zeroIntervalMap_mem_heavyTail (N : ℕ) :
    zeroIntervalMap ∈
      optimalTransportMapSet 0 1 (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw) := by
  rw [heavyTailOTLaw_regressorLaw, avgRegressorMeasure_diracUniformRegressorLaw]
  exact mem_optimalTransportMapSet_unitIntervalUniform_iff.mpr fun _ _ _ ↦ le_rfl

private lemma measure_real_eq_of_Iic_rat (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ q : ℚ, μ (Set.Iic (q : ℝ)) = ν (Set.Iic (q : ℝ))) : μ = ν :=
  Measure.ext_of_generateFrom_of_iUnion (⋃ a : ℚ, {Set.Iic (a : ℝ)})
    (fun n : ℕ ↦ Set.Iic ((n : ℚ) : ℝ)) Real.borel_eq_generateFrom_Iic_rat
    Real.isPiSystem_Iic_rat
    (Set.iUnion_eq_univ_iff.mpr fun x ↦
      let ⟨n, hn⟩ := exists_nat_ge x; ⟨n, by simpa using hn⟩)
    (fun n ↦ Set.mem_iUnion.mpr ⟨(n : ℚ), rfl⟩) (fun _ ↦ measure_ne_top μ _) fun s hs ↦ by
      obtain ⟨q, rfl⟩ := Set.mem_iUnion.mp hs; exact h q

private lemma probabilityMeasure_real_eq_of_Iic_rat (μ ν : ProbabilityMeasure ℝ)
    (h : ∀ q : ℚ, (μ : Measure ℝ) (Set.Iic (q : ℝ)) = (ν : Measure ℝ) (Set.Iic (q : ℝ))) :
    μ = ν :=
  ProbabilityMeasure.toMeasure_injective (measure_real_eq_of_Iic_rat μ ν h)

private lemma measure_domainInterval_eq_of_Iic_rat (μ ν : Measure (DomainInterval 0 1))
    [IsFiniteMeasure μ]
    (h : ∀ q : ℚ, μ (Subtype.val ⁻¹' Set.Iic (q : ℝ)) = ν (Subtype.val ⁻¹' Set.Iic (q : ℝ))) :
    μ = ν := by
  refine (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective ?_
  refine measure_real_eq_of_Iic_rat (μ.map Subtype.val) (ν.map Subtype.val) fun q ↦ ?_
  rw [Measure.map_apply continuous_subtype_val.measurable measurableSet_Iic,
    Measure.map_apply continuous_subtype_val.measurable measurableSet_Iic]
  exact h q

private lemma probabilityMeasure_domainInterval_eq_of_Iic_rat
    (μ ν : ProbabilityMeasure (DomainInterval 0 1))
    (h : ∀ q : ℚ, (μ : Measure (DomainInterval 0 1)) (Subtype.val ⁻¹' Set.Iic (q : ℝ)) =
      (ν : Measure (DomainInterval 0 1)) (Subtype.val ⁻¹' Set.Iic (q : ℝ))) : μ = ν :=
  ProbabilityMeasure.toMeasure_injective (measure_domainInterval_eq_of_Iic_rat μ ν h)

/-- Under `(heavyTailOTLaw N).sampleLaw T₀`, `diracFrechetLSEstimator N` is a Fréchet
least-squares estimator almost surely. -/
theorem diracFrechetLSEstimator_ae_isFrechetLSEstimator_heavyTail (N : ℕ)
    (T₀ : optimalTransportMapSet 0 1 (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)) :
    ∀ᵐ sample ∂((heavyTailOTLaw N).sampleLaw T₀),
      @IsFrechetLSEstimator 0 1 N
        (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
        (fun i ↦ (sample i).1) (fun i ↦ (sample i).2)
        (diracFrechetLSEstimator N sample) := by
  let S : Set (Fin N → RegressorSpace 0 1 × ResponseSpace) :=
    {sample | diracSampleEmbed N (diracUnembedSample N sample) = sample}
  have hS_eq : S = ⋂ i : Fin N,
      (⋂ q : ℚ, (fun sample : Fin N → RegressorSpace 0 1 × ResponseSpace ↦
        ((TauCeti.WassersteinSpace.toProbabilityMeasure
            (diracSampleEmbed N (diracUnembedSample N sample) i).1 :
            Measure (DomainInterval 0 1)) (Subtype.val ⁻¹' Set.Iic (q : ℝ)),
         (TauCeti.WassersteinSpace.toProbabilityMeasure (sample i).1 :
            Measure (DomainInterval 0 1)) (Subtype.val ⁻¹' Set.Iic (q : ℝ)))) ⁻¹'
          Set.diagonal ℝ≥0∞) ∩
      (⋂ q : ℚ, (fun sample : Fin N → RegressorSpace 0 1 × ResponseSpace ↦
        ((TauCeti.WassersteinSpace.toProbabilityMeasure
            (diracSampleEmbed N (diracUnembedSample N sample) i).2 : Measure ℝ)
            (Set.Iic (q : ℝ)),
         (TauCeti.WassersteinSpace.toProbabilityMeasure (sample i).2 : Measure ℝ)
            (Set.Iic (q : ℝ)))) ⁻¹' Set.diagonal ℝ≥0∞) := by
    ext sample
    simp only [S, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_diagonal_iff,
      Set.mem_ofPred_eq, funext_iff, Prod.ext_iff, TauCeti.WassersteinSpace.ext_iff]
    refine forall_congr' fun i ↦ and_congr ?_ ?_
    · exact ⟨fun h q ↦ by rw [h], fun h ↦ probabilityMeasure_domainInterval_eq_of_Iic_rat _ _ h⟩
    · exact ⟨fun h q ↦ by rw [h], fun h ↦ probabilityMeasure_real_eq_of_Iic_rat _ _ h⟩
  have hS_meas : MeasurableSet S := by
    have hmDom : ∀ {f : (Fin N → RegressorSpace 0 1 × ResponseSpace) → RegressorSpace 0 1}
        (hf : Measurable f) (q : ℚ), Measurable fun sample ↦
          (TauCeti.WassersteinSpace.toProbabilityMeasure (f sample) :
            Measure (DomainInterval 0 1)) (Subtype.val ⁻¹' Set.Iic (q : ℝ)) := fun hf q ↦
      (Measure.measurable_coe (measurableSet_Iic.preimage continuous_subtype_val.measurable)).comp
        (measurable_subtype_coe.comp
          (TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp hf))
    have hmResp : ∀ {f : (Fin N → RegressorSpace 0 1 × ResponseSpace) → ResponseSpace}
        (hf : Measurable f) (q : ℚ), Measurable fun sample ↦
          (TauCeti.WassersteinSpace.toProbabilityMeasure (f sample) : Measure ℝ)
            (Set.Iic (q : ℝ)) := fun hf q ↦
      (Measure.measurable_coe measurableSet_Iic).comp
        (measurable_subtype_coe.comp
          (TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp hf))
    have hemb : Measurable (diracSampleEmbed N ∘ diracUnembedSample N) :=
      (measurable_diracSampleEmbed N).comp (measurable_diracUnembedSample N)
    rw [hS_eq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.inter
      (MeasurableSet.iInter fun q ↦ measurableSet_diagonal.preimage
        ((hmDom (measurable_fst.comp ((measurable_pi_apply i).comp hemb)) q).prodMk
          (hmDom (measurable_fst.comp (measurable_pi_apply i)) q)))
      (MeasurableSet.iInter fun q ↦ measurableSet_diagonal.preimage
        ((hmResp (measurable_snd.comp ((measurable_pi_apply i).comp hemb)) q).prodMk
          (hmResp (measurable_snd.comp (measurable_pi_apply i)) q)))
  let φ : (Fin N → DomainInterval 0 1) × (Fin N → ℝ) → Fin N → DomainInterval 0 1 × ℝ :=
    fun p i ↦ (p.1 i, (T₀.1 (p.1 i) : ℝ) + p.2 i)
  have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      (((continuous_subtype_val.measurable.comp
        (measurable_of_mem_optimalTransportMapSet T₀.2)).comp
          ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd))
  have hS_ae : ∀ᵐ sample ∂((heavyTailOTLaw N).sampleLaw T₀), sample ∈ S := by
    rw [ae_iff, heavyTailOTLaw_sampleLaw]
    change (((Measure.pi fun _ : Fin N ↦ unitIntervalUniform).prod
        (heavyTailNoise N).prob).map (diracSampleEmbed N ∘ φ)) Sᶜ = 0
    rw [← Measure.map_map (measurable_diracSampleEmbed N) hφ,
      Measure.map_apply (measurable_diracSampleEmbed N) hS_meas.compl,
      show diracSampleEmbed N ⁻¹' Sᶜ = ∅ from
        Set.ext fun s ↦ by simp [S, diracUnembedSample_diracSampleEmbed],
      measure_empty]
  filter_upwards [hS_ae] with sample hsample
  have hfls : @IsFrechetLSEstimator 0 1 N
      (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
      (fun i ↦ (diracSampleEmbed N (diracUnembedSample N sample) i).1)
      (fun i ↦ (diracSampleEmbed N (diracUnembedSample N sample) i).2)
      (diracFrechetLSEstimator N (diracSampleEmbed N (diracUnembedSample N sample))) := by
    rw [heavyTailOTLaw_regressorLaw, avgRegressorMeasure_diracUniformRegressorLaw,
      diracFrechetLSEstimator_diracSampleEmbed]
    exact diracIsoLSE_isFrechetLSEstimator N _ _
  rwa [show diracSampleEmbed N (diracUnembedSample N sample) = sample from hsample] at hfls

end HeavyTailModel

/-! ### 3. Deterministic Forcing and $\Omega(N^{-1/4})$ Risk Lower Bound -/

section ForcingAndRefutation

/-- **Deterministic outlier forcing lemma**: if $Y_{i_0} \ge 6N$ and
$\sum_{j \neq i_0} |Y_j| \le 4N$, then every Fréchet least-squares estimator $T$ on
$\{(\delta_{X_i}, \delta_{Y_i})\}_{i=1}^N$ satisfies $T(X_{i_0}) = 1$. -/
theorem isFrechetLSEstimator_dirac_forcing {N : ℕ}
    (X : Fin N → DomainInterval 0 1) (Y : Fin N → ℝ) (i₀ : Fin N)
    (hYi₀ : 6 * (N : ℝ) ≤ Y i₀)
    (hYrest : ∑ j ∈ Finset.univ.erase i₀, |Y j| ≤ 4 * (N : ℝ))
    {T : DomainInterval 0 1 → DomainInterval 0 1}
    (hT : IsFrechetLSEstimator (Q := unitIntervalUniform)
      (fun i ↦ diracRegressor (X i)) (fun i ↦ diracResponse (Y i)) T) :
    (T (X i₀) : ℝ) = 1 := by
  obtain ⟨hT_mem, hT_min⟩ := hT
  have hT_mono : Monotone T := mem_optimalTransportMapSet_unitIntervalUniform_iff.mp hT_mem
  have hN : 1 ≤ N := Nat.succ_le_of_lt i₀.pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  by_contra hne
  have hlt1 : (T (X i₀) : ℝ) < 1 := lt_of_le_of_ne (T (X i₀)).2.2 hne
  let T_star : DomainInterval 0 1 → DomainInterval 0 1 :=
    fun x ↦ if X i₀ ≤ x then ⟨1, right_mem_Icc.mpr zero_le_one⟩ else T x
  have hT_star_mono : Monotone T_star := fun x y hxy ↦ by
    dsimp only [T_star]
    by_cases hx : X i₀ ≤ x
    · simp [hx, hx.trans hxy]
    · by_cases hy : X i₀ ≤ y
      · simp only [hx, hy, ↓reduceIte]; exact Subtype.coe_le_coe.mp (T x).2.2
      · simp [hx, hy, hT_mono hxy]
  have hopt := hT_min (mem_optimalTransportMapSet_unitIntervalUniform_iff.mpr hT_star_mono)
  rw [frechetLeastSquaresObj_dirac, frechetLeastSquaresObj_dirac] at hopt
  have hsum_le : ∑ j : Fin N, ((T (X j) : ℝ) - Y j) ^ 2 ≤
      ∑ j : Fin N, ((T_star (X j) : ℝ) - Y j) ^ 2 := le_of_mul_le_mul_left hopt (by positivity)
  let u₀ : ℝ := (T (X i₀) : ℝ)
  have hu₀_pos : 0 < 1 - u₀ := sub_pos.mpr hlt1
  have h_i₀ : ((T_star (X i₀) : ℝ) - Y i₀) ^ 2 - ((T (X i₀) : ℝ) - Y i₀) ^ 2 ≤
      -(1 - u₀) * (12 * (N : ℝ) - 2) := by
    rw [show (T_star (X i₀) : ℝ) = 1 from by simp [T_star]]
    have h1 : 1 + u₀ ≤ 2 := by linarith [(T (X i₀)).2.2]
    have h2 : 12 * (N : ℝ) ≤ 2 * Y i₀ := by linarith
    nlinarith
  have h_j : ∀ j ∈ Finset.univ.erase i₀,
      ((T_star (X j) : ℝ) - Y j) ^ 2 - ((T (X j) : ℝ) - Y j) ^ 2 ≤
        (1 - u₀) * (2 * (|Y j| + 1)) := fun j _ ↦ by
    by_cases hj : X i₀ ≤ X j
    · rw [show (T_star (X j) : ℝ) = 1 from by simp [T_star, hj]]
      let u : ℝ := (T (X j) : ℝ)
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr (T (X j)).2.2
      have h1u_le : 1 - u ≤ 1 - u₀ := sub_le_sub_left (Subtype.coe_le_coe.mpr (hT_mono hj)) 1
      have hmid : 1 + u - 2 * Y j ≤ 2 * (|Y j| + 1) := by linarith [neg_le_abs (Y j)]
      rw [show (1 - Y j) ^ 2 - (u - Y j) ^ 2 = (1 - u) * (1 + u - 2 * Y j) by ring]
      exact (mul_le_mul_of_nonneg_left hmid h1u).trans
        (mul_le_mul_of_nonneg_right h1u_le (by positivity))
    · simp only [T_star, hj, ↓reduceIte, sub_self]; positivity
  have hcard : ((Finset.univ.erase i₀).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, Nat.cast_sub hN,
      Nat.cast_one]
  have hsum_rest : ∑ j ∈ Finset.univ.erase i₀,
      (((T_star (X j) : ℝ) - Y j) ^ 2 - ((T (X j) : ℝ) - Y j) ^ 2) ≤
      (1 - u₀) * (10 * (N : ℝ) - 2) := by
    calc ∑ j ∈ Finset.univ.erase i₀,
          (((T_star (X j) : ℝ) - Y j) ^ 2 - ((T (X j) : ℝ) - Y j) ^ 2)
        ≤ ∑ j ∈ Finset.univ.erase i₀, (1 - u₀) * (2 * (|Y j| + 1)) := Finset.sum_le_sum h_j
      _ = (1 - u₀) * (2 * ∑ j ∈ Finset.univ.erase i₀, |Y j| +
            2 * ((Finset.univ.erase i₀).card : ℝ)) := by
          simp_rw [← Finset.mul_sum, mul_add, Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul]
          ring
      _ ≤ (1 - u₀) * (2 * (4 * (N : ℝ)) + 2 * ((N : ℝ) - 1)) := by rw [hcard]; gcongr
      _ = (1 - u₀) * (10 * (N : ℝ) - 2) := by ring
  have hdiff : ∑ j : Fin N, ((T_star (X j) : ℝ) - Y j) ^ 2 -
      ∑ j : Fin N, ((T (X j) : ℝ) - Y j) ^ 2 < 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hneg : -(1 - u₀) * (12 * (N : ℝ) - 2) + (1 - u₀) * (10 * (N : ℝ) - 2) < 0 := by
      rw [show -(1 - u₀) * (12 * (N : ℝ) - 2) + (1 - u₀) * (10 * (N : ℝ) - 2) =
          -(2 * (N : ℝ) * (1 - u₀)) by ring]
      nlinarith
    exact (add_le_add h_i₀ hsum_rest).trans_lt hneg
  linarith

private lemma integrable_unitIntervalUniform_of_bound {μ : Measure (DomainInterval 0 1)}
    [IsFiniteMeasure μ] {f : DomainInterval 0 1 → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hb x)

private lemma unitIntervalUniform_apply {S : Set (DomainInterval 0 1)} (hS : MeasurableSet S) :
    unitIntervalUniform S = volume.restrict (Set.Icc (0 : ℝ) 1) (Subtype.val '' S) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr ht)
    _ hS

private lemma l2IntervalDist_sq_ge_half_of_val_one {T : DomainInterval 0 1 → DomainInterval 0 1}
    (hT : Monotone T) {x₀ : DomainInterval 0 1} (hx₀ : (x₀ : ℝ) ≤ 1 / 2)
    (hTx₀ : (T x₀ : ℝ) = 1) :
    1 / 2 ≤ l2IntervalDist unitIntervalUniform T zeroIntervalMap ^ 2 := by
  rw [l2IntervalDist_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  let S : Set (DomainInterval 0 1) := {x | (1 / 2 : ℝ) ≤ (x : ℝ)}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const continuous_subtype_val.measurable
  have hint : Integrable (fun x : DomainInterval 0 1 ↦
      ((T x : ℝ) - (zeroIntervalMap x : ℝ)) ^ 2) unitIntervalUniform :=
    integrable_unitIntervalUniform_of_bound
      (((continuous_subtype_val.measurable.comp hT.measurable).sub
        measurable_const).pow_const 2) (C := 1) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 := (T x).2.1; have h2 := (T x).2.2
      have h3 : (zeroIntervalMap x : ℝ) = 0 := rfl
      rw [h3]; nlinarith
  have hS_vol : unitIntervalUniform S = 1 / 2 := by
    have himg : Subtype.val '' S = Set.Icc (1 / 2 : ℝ) 1 := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.2.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨y, by linarith, h2⟩, h1, rfl⟩
    rw [unitIntervalUniform_apply hS_meas, himg, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_left (by norm_num)), Real.volume_Icc]
    exact ennreal_eq_of_toReal_eq (by finiteness) (by finiteness) (by simp; norm_num)
  calc (1 / 2 : ℝ) = (unitIntervalUniform S).toReal := by rw [hS_vol]; norm_num
    _ = ∫ x in S, (1 : ℝ) ∂unitIntervalUniform := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    _ = ∫ x in S, ((T x : ℝ) - (zeroIntervalMap x : ℝ)) ^ 2 ∂unitIntervalUniform := by
        refine setIntegral_congr_fun hS_meas fun x hx ↦ ?_
        have hTx : (T x : ℝ) = 1 := le_antisymm (T x).2.2
          (hTx₀.symm.trans_le (Subtype.coe_le_coe.mpr (hT (Subtype.coe_le_coe.mp (hx₀.trans hx)))))
        rw [hTx, show (zeroIntervalMap x : ℝ) = 0 from rfl]; norm_num
    _ ≤ ∫ x, ((T x : ℝ) - (zeroIntervalMap x : ℝ)) ^ 2 ∂unitIntervalUniform :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

private def dyadicPt (k m : ℕ) : DomainInterval 0 1 :=
  ⟨min 1 ((m : ℝ) / (2 : ℝ) ^ k), ⟨le_min zero_le_one (by positivity), min_le_left 1 _⟩⟩

private def dyadicIdx (k : ℕ) (x : ℝ) : ℕ :=
  min (2 ^ k - 1) (Nat.floor (x * (2 : ℝ) ^ k))

private lemma dyadicIdx_lt (k : ℕ) (x : ℝ) : dyadicIdx k x < 2 ^ k :=
  (min_le_left _ _).trans_lt (Nat.sub_lt Nat.one_le_two_pow Nat.one_pos)

private lemma measurable_dyadicIdx (k : ℕ) :
    Measurable fun x : DomainInterval 0 1 ↦ dyadicIdx k (x : ℝ) :=
  measurable_const.min
    (Nat.floor_mono.measurable.comp (continuous_subtype_val.measurable.mul measurable_const))

private lemma measurable_dyadicPt_dyadicIdx (k : ℕ) :
    Measurable fun x : DomainInterval 0 1 ↦ dyadicPt k (dyadicIdx k (x : ℝ)) :=
  (measurable_of_countable (dyadicPt k)).comp (measurable_dyadicIdx k)

private lemma dyadicPt_dyadicIdx_tendsto {x : DomainInterval 0 1} (hx1 : (x : ℝ) < 1) :
    Tendsto (fun k : ℕ ↦ (dyadicPt k (dyadicIdx k (x : ℝ)) : ℝ)) atTop (𝓝 (x : ℝ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨K, fun k hk ↦ ?_⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hfl_lt : Nat.floor ((x : ℝ) * (2 : ℝ) ^ k) < 2 ^ k := by
    rw [Nat.floor_lt (mul_nonneg x.2.1 h2pos.le)]
    exact_mod_cast (by nlinarith : (x : ℝ) * 2 ^ k < 2 ^ k)
  have hidx : dyadicIdx k (x : ℝ) = Nat.floor ((x : ℝ) * (2 : ℝ) ^ k) :=
    min_eq_right (Nat.le_sub_one_of_lt hfl_lt)
  have hdiv_le : (dyadicIdx k (x : ℝ) : ℝ) / (2 : ℝ) ^ k ≤ (x : ℝ) := by
    rw [hidx, div_le_iff₀ h2pos]; exact Nat.floor_le (mul_nonneg x.2.1 h2pos.le)
  have hpt : (dyadicPt k (dyadicIdx k (x : ℝ)) : ℝ) = (dyadicIdx k (x : ℝ) : ℝ) / (2 : ℝ) ^ k :=
    min_eq_right (hdiv_le.trans x.2.2)
  have hlt_succ : (x : ℝ) * (2 : ℝ) ^ k < (dyadicIdx k (x : ℝ) : ℝ) + 1 := by
    rw [hidx]; exact Nat.lt_floor_add_one _
  have hsub : (x : ℝ) - (dyadicPt k (dyadicIdx k (x : ℝ)) : ℝ) < (1 / 2 : ℝ) ^ k := by
    rw [hpt, one_div, inv_pow]
    have hdiv : ((x : ℝ) - (dyadicIdx k (x : ℝ) : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ k < 1 := by
      have hne : (2 : ℝ) ^ k ≠ 0 := h2pos.ne'
      calc ((x : ℝ) - (dyadicIdx k (x : ℝ) : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ k
          = (x : ℝ) * (2 : ℝ) ^ k - (dyadicIdx k (x : ℝ) : ℝ) := by field_simp
        _ < 1 := by linarith
    exact ((lt_div_iff₀ h2pos).mpr hdiv).trans_eq (one_div _)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hpt ▸ hdiv_le))]
  exact hsub.trans_le ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_lt hK).le

private lemma measurable_approx_l2_sq {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → DomainInterval 0 1 → DomainInterval 0 1)
    (hF_meas : ∀ x, Measurable fun ω ↦ F ω x)
    {T₀ : DomainInterval 0 1 → DomainInterval 0 1} (hT₀ : Measurable T₀) (k : ℕ) :
    Measurable fun ω ↦
      ∫ x : DomainInterval 0 1,
        ((F ω (dyadicPt k (dyadicIdx k (x : ℝ))) : ℝ) - (T₀ x : ℝ)) ^ 2
        ∂unitIntervalUniform := by
  let cell (m : ℕ) : Set (DomainInterval 0 1) := {x | dyadicIdx k (x : ℝ) = m}
  have hcell_meas : ∀ m : ℕ, MeasurableSet (cell m) := fun m ↦
    (measurable_dyadicIdx k) (measurableSet_singleton m)
  have hsplit : ∀ ω : Ω,
      (fun x : DomainInterval 0 1 ↦
        ((F ω (dyadicPt k (dyadicIdx k (x : ℝ))) : ℝ) - (T₀ x : ℝ)) ^ 2) =
        fun x ↦ ∑ m ∈ Finset.range (2 ^ k),
          (cell m).indicator (fun y ↦ ((F ω (dyadicPt k m) : ℝ) - (T₀ y : ℝ)) ^ 2) x := by
    intro ω; ext x
    rw [Finset.sum_eq_single (dyadicIdx k (x : ℝ))]
    · simp [cell]
    · intro m _ hm; simp [cell, Ne.symm hm]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (dyadicIdx_lt k (x : ℝ))))
  have hterm_int : ∀ (ω : Ω) (m : ℕ),
      Integrable (fun x : DomainInterval 0 1 ↦
        (cell m).indicator (fun y ↦ ((F ω (dyadicPt k m) : ℝ) - (T₀ y : ℝ)) ^ 2) x)
        unitIntervalUniform := fun ω m ↦
    integrable_unitIntervalUniform_of_bound (Measurable.indicator
      ((measurable_const.sub (continuous_subtype_val.measurable.comp hT₀)).pow_const 2)
      (hcell_meas m)) (C := 1) fun x ↦ by
        rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
        by_cases hx : x ∈ cell m
        · simp only [Set.indicator_of_mem hx]
          have h1 := (F ω (dyadicPt k m)).2.1; have h2 := (F ω (dyadicPt k m)).2.2
          have h3 := (T₀ x).2.1; have h4 := (T₀ x).2.2; nlinarith
        · simp [hx]
  have heq_sum : (fun ω : Ω ↦
      ∫ x : DomainInterval 0 1,
        ((F ω (dyadicPt k (dyadicIdx k (x : ℝ))) : ℝ) - (T₀ x : ℝ)) ^ 2
        ∂unitIntervalUniform) =
      fun ω ↦ ∑ m ∈ Finset.range (2 ^ k),
        ((F ω (dyadicPt k m) : ℝ) ^ 2 * (unitIntervalUniform (cell m)).toReal -
          2 * (F ω (dyadicPt k m) : ℝ) *
            (∫ x in cell m, (T₀ x : ℝ) ∂unitIntervalUniform) +
          ∫ x in cell m, (T₀ x : ℝ) ^ 2 ∂unitIntervalUniform) := by
    ext ω; simp_rw [hsplit ω]; rw [integral_finsetSum _ fun m _ ↦ hterm_int ω m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_indicator (hcell_meas m)]
    have hT₀_int : Integrable (fun y : DomainInterval 0 1 ↦ (T₀ y : ℝ))
        (unitIntervalUniform.restrict (cell m)) :=
      integrable_unitIntervalUniform_of_bound (continuous_subtype_val.measurable.comp hT₀)
        (C := 1) fun y ↦ by rw [abs_of_nonneg (T₀ y).2.1]; exact (T₀ y).2.2
    have hT₀_sq : Integrable (fun y : DomainInterval 0 1 ↦ (T₀ y : ℝ) ^ 2)
        (unitIntervalUniform.restrict (cell m)) :=
      integrable_unitIntervalUniform_of_bound
        ((continuous_subtype_val.measurable.comp hT₀).pow_const 2) (C := 1) fun y ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]
          have h1 := (T₀ y).2.1; have h2 := (T₀ y).2.2; nlinarith
    have hsub_int : Integrable (fun y : DomainInterval 0 1 ↦
        (F ω (dyadicPt k m) : ℝ) ^ 2 - 2 * (F ω (dyadicPt k m) : ℝ) * (T₀ y : ℝ))
        (unitIntervalUniform.restrict (cell m)) :=
      (integrable_const _).sub (by
        simpa only [mul_assoc] using hT₀_int.const_mul (2 * (F ω (dyadicPt k m) : ℝ)))
    calc ∫ y in cell m, ((F ω (dyadicPt k m) : ℝ) - (T₀ y : ℝ)) ^ 2 ∂unitIntervalUniform
        = ∫ y in cell m, ((F ω (dyadicPt k m) : ℝ) ^ 2 -
            2 * (F ω (dyadicPt k m) : ℝ) * (T₀ y : ℝ)) + (T₀ y : ℝ) ^ 2
            ∂unitIntervalUniform :=
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
      _ = (∫ y in cell m, ((F ω (dyadicPt k m) : ℝ) ^ 2 -
              2 * (F ω (dyadicPt k m) : ℝ) * (T₀ y : ℝ)) ∂unitIntervalUniform) +
            ∫ y in cell m, (T₀ y : ℝ) ^ 2 ∂unitIntervalUniform :=
          integral_add hsub_int hT₀_sq
      _ = ((∫ _y in cell m, (F ω (dyadicPt k m) : ℝ) ^ 2 ∂unitIntervalUniform) -
              ∫ y in cell m, (2 * (F ω (dyadicPt k m) : ℝ)) * (T₀ y : ℝ)
                ∂unitIntervalUniform) +
            ∫ y in cell m, (T₀ y : ℝ) ^ 2 ∂unitIntervalUniform := by
          rw [integral_sub (integrable_const _) (hT₀_int.const_mul _)]
      _ = (F ω (dyadicPt k m) : ℝ) ^ 2 * (unitIntervalUniform (cell m)).toReal -
            2 * (F ω (dyadicPt k m) : ℝ) *
              (∫ x in cell m, (T₀ x : ℝ) ∂unitIntervalUniform) +
            ∫ x in cell m, (T₀ x : ℝ) ^ 2 ∂unitIntervalUniform := by
          rw [integral_const_mul, integral_const, Measure.real_def, Measure.restrict_apply_univ,
            smul_eq_mul, mul_comm (unitIntervalUniform (cell m)).toReal]
  rw [heq_sum]
  refine Finset.measurable_sum (Finset.range (2 ^ k)) fun m _ ↦ ?_
  have hFm : Measurable fun ω : Ω ↦ (F ω (dyadicPt k m) : ℝ) :=
    continuous_subtype_val.measurable.comp (hF_meas (dyadicPt k m))
  exact (((hFm.pow_const 2).mul measurable_const).sub
    ((measurable_const.mul hFm).mul measurable_const)).add measurable_const

private lemma tendsto_approx_l2_sq {T₀ : DomainInterval 0 1 → DomainInterval 0 1}
    (hT₀ : Measurable T₀) (f : DomainInterval 0 1 → DomainInterval 0 1) (hf : Monotone f) :
    Tendsto
      (fun k : ℕ ↦ ∫ x : DomainInterval 0 1,
        ((f (dyadicPt k (dyadicIdx k (x : ℝ))) : ℝ) - (T₀ x : ℝ)) ^ 2 ∂unitIntervalUniform)
      atTop
      (𝓝 (∫ x : DomainInterval 0 1, ((f x : ℝ) - (T₀ x : ℝ)) ^ 2 ∂unitIntervalUniform)) := by
  have hmono_ext : Monotone (extendIntervalMap f) := fun a b hab ↦ by
    simp only [extendIntervalMap_def, zero_le_one, ↓reduceDIte]
    exact Subtype.coe_le_coe.mpr
      (hf (Subtype.coe_le_coe.mp (max_le_max le_rfl (min_le_min le_rfl hab))))
  have hBad_cnt : ({x : DomainInterval 0 1 |
      ¬ ContinuousAt (extendIntervalMap f) (x : ℝ)} ∪
      {x : DomainInterval 0 1 | (x : ℝ) = 1}).Countable :=
    (hmono_ext.countable_not_continuousAt.preimage Subtype.val_injective).union
      ((Set.countable_singleton (1 : ℝ)).preimage Subtype.val_injective)
  have : NullSingletonClass unitIntervalUniform := ⟨fun x ↦ by
    rw [unitIntervalUniform_apply (measurableSet_singleton x), Set.image_singleton,
      Measure.restrict_apply (measurableSet_singleton (x : ℝ))]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton⟩
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ (((continuous_subtype_val.measurable.comp
      (hf.measurable.comp (measurable_dyadicPt_dyadicIdx k))).sub
      (continuous_subtype_val.measurable.comp hT₀)).pow_const 2).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := (f (dyadicPt k (dyadicIdx k (x : ℝ)))).2.1
      have h2 := (f (dyadicPt k (dyadicIdx k (x : ℝ)))).2.2
      have h3 := (T₀ x).2.1; have h4 := (T₀ x).2.2; nlinarith) ?_
  filter_upwards [hBad_cnt.ae_notMem unitIntervalUniform] with x hx
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hx
  have hpt_tend := dyadicPt_dyadicIdx_tendsto (lt_of_le_of_ne x.2.2 hx.2)
  have happ_tend : Tendsto (fun k : ℕ ↦ (f (dyadicPt k (dyadicIdx k (x : ℝ))) : ℝ))
      atTop (𝓝 (f x : ℝ)) := by
    have heq : (fun k : ℕ ↦ (f (dyadicPt k (dyadicIdx k (x : ℝ))) : ℝ)) =
        fun k ↦ extendIntervalMap f (dyadicPt k (dyadicIdx k (x : ℝ)) : ℝ) := by
      ext k; simp only [extendIntervalMap_coe]
    rw [heq, ← extendIntervalMap_coe f x]; exact hx.1.tendsto.comp hpt_tend
  exact (happ_tend.sub_const (T₀ x : ℝ)).pow 2

/-- For any pointwise measurable family of monotone maps $F(\omega) : [0, 1] \to [0, 1]$ and
any measurable target $T_0$, the $L^2(\mathrm{Unif}([0, 1]))$ distance
$\omega \mapsto \|F(\omega) - T_0\|_{L^2(Q)}$ is measurable. -/
theorem measurable_l2IntervalDist_of_monotone {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → DomainInterval 0 1 → DomainInterval 0 1)
    (hF_mono : ∀ ω, Monotone (F ω))
    (hF_meas : ∀ x, Measurable fun ω ↦ F ω x)
    {T₀ : DomainInterval 0 1 → DomainInterval 0 1} (hT₀ : Measurable T₀) :
    Measurable fun ω ↦ l2IntervalDist unitIntervalUniform (F ω) T₀ := by
  simp_rw [l2IntervalDist_def]
  exact (measurable_of_tendsto_metrizable (measurable_approx_l2_sq F hF_meas hT₀)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_approx_l2_sq hT₀ (F ω) (hF_mono ω))).sqrt

private lemma heavyTail_good_event_prob {N : ℕ} (hN : 1 ≤ N) :
    let μX : Measure (Fin N → DomainInterval 0 1) := Measure.pi fun _ ↦ unitIntervalUniform
    let μω : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ heavyTailMeasure
    let E : Fin N → Set ((Fin N → DomainInterval 0 1) × (Fin N → ℝ)) := fun i ↦
      {p | (p.1 i : ℝ) ≤ 1 / 2 ∧ 6 * (N : ℝ) ≤ p.2 i ∧
        ∑ j ∈ Finset.univ.erase i, |p.2 j| ≤ 4 * (N : ℝ) ∧ ∀ j < i, p.2 j < 6 * (N : ℝ)}
    (∀ i, MeasurableSet (E i)) ∧
      (31 / (64 * 96 ^ 2 * 6 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        (μX.prod μω (⋃ i : Fin N, E i)).toReal := by
  intro μX μω E
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE_meas : ∀ i : Fin (n + 1), MeasurableSet (E i) := fun i ↦ by
    have hmX : Measurable fun p : (Fin (n + 1) → DomainInterval 0 1) × (Fin (n + 1) → ℝ) ↦
        (p.1 i : ℝ) :=
      continuous_subtype_val.measurable.comp ((measurable_pi_apply i).comp measurable_fst)
    have hmω : ∀ j : Fin (n + 1),
        Measurable fun p : (Fin (n + 1) → DomainInterval 0 1) × (Fin (n + 1) → ℝ) ↦ p.2 j :=
      fun j ↦ (measurable_pi_apply j).comp measurable_snd
    change MeasurableSet
      ({p : (Fin (n + 1) → DomainInterval 0 1) × (Fin (n + 1) → ℝ) | (p.1 i : ℝ) ≤ 1 / 2} ∩
        ({p | 6 * ((n + 1 : ℕ) : ℝ) ≤ p.2 i} ∩
          ({p | ∑ j ∈ Finset.univ.erase i, |p.2 j| ≤ 4 * ((n + 1 : ℕ) : ℝ)} ∩
            {p | ∀ j < i, p.2 j < 6 * ((n + 1 : ℕ) : ℝ)})))
    refine (measurableSet_le hmX measurable_const).inter
      ((measurableSet_le measurable_const (hmω i)).inter
        ((measurableSet_le (Finset.measurable_sum _ fun j _ ↦
          continuous_abs.measurable.comp (hmω j)) measurable_const).inter ?_))
    rw [show {p : (Fin (n + 1) → DomainInterval 0 1) × (Fin (n + 1) → ℝ) |
        ∀ j < i, p.2 j < 6 * ((n + 1 : ℕ) : ℝ)} =
        ⋂ j : Fin (n + 1), ⋂ (_ : j < i), {p | p.2 j < 6 * ((n + 1 : ℕ) : ℝ)} from by ext; simp]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (hmω j) measurable_const
  have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun i j hij ↦ by
    dsimp only; rw [Set.disjoint_left]; intro p hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact not_le_of_gt (hpj.2.2.2 i hlt) hpi.2.1
    · exact not_le_of_gt (hpi.2.2.2 j hgt) hpj.2.1
  have hC_prob : ∀ i : Fin (n + 1),
      μX {X : Fin (n + 1) → DomainInterval 0 1 | (X i : ℝ) ≤ 1 / 2} = 1 / 2 := fun i ↦ by
    let S_half : Set (DomainInterval 0 1) := {x | (x : ℝ) ≤ 1 / 2}
    have hS_meas : MeasurableSet S_half :=
      measurableSet_le continuous_subtype_val.measurable measurable_const
    dsimp only [μX]
    rw [show {X : Fin (n + 1) → DomainInterval 0 1 | (X i : ℝ) ≤ 1 / 2} =
        Function.eval i ⁻¹' S_half from rfl,
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ unitIntervalUniform) i).measure_preimage
        hS_meas.nullMeasurableSet,
      unitIntervalUniform_apply hS_meas]
    have himg : Subtype.val '' S_half = Set.Icc (0 : ℝ) (1 / 2) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.2.1, hx⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨y, h1, by linarith⟩, h2, rfl⟩
    rw [himg, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]
    exact ennreal_eq_of_toReal_eq (by finiteness) (by finiteness) (by simp)
  let μω' : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ heavyTailMeasure
  have hEi_ge : ∀ i : Fin (n + 1),
      (31 / (64 * 96 ^ 2 * 6 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        (μX.prod μω (E i)).toReal := fun i ↦ by
    let C : Set (Fin (n + 1) → DomainInterval 0 1) := {X | (X i : ℝ) ≤ 1 / 2}
    let B : Set (Fin (n + 1) → ℝ) := {ω | 6 * ((n + 1 : ℕ) : ℝ) ≤ ω i ∧
      ∑ j ∈ Finset.univ.erase i, |ω j| ≤ 4 * ((n + 1 : ℕ) : ℝ) ∧
      ∀ j < i, ω j < 6 * ((n + 1 : ℕ) : ℝ)}
    rw [show E i = C ×ˢ B from by ext p; simp [E, C, B], Measure.prod_prod, hC_prob i]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ heavyTailMeasure) i
    let A : Set ℝ := {z | 6 * ((n + 1 : ℕ) : ℝ) ≤ z}
    have hA_meas : MeasurableSet A := measurableSet_Ici
    let G_sum : Set (Fin n → ℝ) := {ω' | ∑ k : Fin n, |ω' k| ≤ 4 * ((n + 1 : ℕ) : ℝ)}
    let G_prev : Set (Fin n → ℝ) :=
      {ω' | ∀ k : Fin n, i.succAbove k < i → ω' k < 6 * ((n + 1 : ℕ) : ℝ)}
    have hG_sum_meas : MeasurableSet G_sum := measurableSet_le
      (Finset.measurable_sum _ fun k _ ↦ continuous_abs.measurable.comp (measurable_pi_apply k))
      measurable_const
    have hG_prev_meas : MeasurableSet G_prev := by
      rw [show G_prev = ⋂ k : Fin n, ⋂ (_ : i.succAbove k < i),
          {ω' | ω' k < 6 * ((n + 1 : ℕ) : ℝ)} from by ext; simp [G_prev]]
      exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (measurable_pi_apply k) measurable_const
    have hB_pre : B = e ⁻¹' (A ×ˢ (G_sum ∩ G_prev)) := by
      ext ω
      have he1 : (e ω).1 = ω i := rfl
      have he2 : ∀ k : Fin n, (e ω).2 k = ω (i.succAbove k) := fun _ ↦ rfl
      have hsum_eq : ∑ j ∈ Finset.univ.erase i, |ω j| = ∑ k : Fin n, |(e ω).2 k| := by
        have h := Fin.sum_univ_succAbove (fun j ↦ |ω j|) i
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |ω j|) (Finset.mem_univ i)] at h
        simp only [he2]; linarith
      have hprev_iff : (∀ j < i, ω j < 6 * ((n + 1 : ℕ) : ℝ)) ↔
          (∀ k : Fin n, i.succAbove k < i → (e ω).2 k < 6 * ((n + 1 : ℕ) : ℝ)) := by
        constructor
        · intro h k hk; rw [he2]; exact h _ hk
        · intro h j hj; obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj.ne
          rw [← hk, ← he2 k]; exact h k (hk ▸ hj)
      change (6 * ((n + 1 : ℕ) : ℝ) ≤ ω i ∧
          ∑ j ∈ Finset.univ.erase i, |ω j| ≤ 4 * ((n + 1 : ℕ) : ℝ) ∧
          ∀ j < i, ω j < 6 * ((n + 1 : ℕ) : ℝ)) ↔
        6 * ((n + 1 : ℕ) : ℝ) ≤ (e ω).1 ∧
          (∑ k : Fin n, |(e ω).2 k| ≤ 4 * ((n + 1 : ℕ) : ℝ) ∧
            ∀ k : Fin n, i.succAbove k < i → (e ω).2 k < 6 * ((n + 1 : ℕ) : ℝ))
      rw [he1, hsum_eq, hprev_iff]
    have hB_eq : μω B = heavyTailMeasure A * μω' (G_sum ∩ G_prev) := by
      dsimp only [μω, μω']
      rw [hB_pre, hmp.measure_preimage
        ((hA_meas.prod (hG_sum_meas.inter hG_prev_meas)).nullMeasurableSet), Measure.prod_prod]
    rw [hB_eq, ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hG_sum_compl : (μω' G_sumᶜ).toReal ≤ 31 / 64 := by
      have hint_k : ∀ k : Fin n, Integrable (fun ω' : Fin n → ℝ ↦ |ω' k|) μω' := fun k ↦ by
        refine (integrable_map_measure continuous_abs.aestronglyMeasurable
          (measurable_pi_apply k).aemeasurable).mp ?_
        rw [(measurePreserving_eval (fun _ : Fin n ↦ heavyTailMeasure) k).map_eq]
        exact integrable_id_heavyTailMeasure.abs
      have hS_int : ∫ ω' : Fin n → ℝ, ∑ k : Fin n, |ω' k| ∂μω' = (n : ℝ) * (31 / 16) := by
        rw [integral_finsetSum _ fun k _ ↦ hint_k k]
        have heach : ∀ k : Fin n, ∫ ω' : Fin n → ℝ, |ω' k| ∂μω' = 31 / 16 := fun k ↦ by
          have hmap : (Measure.pi fun _ : Fin n ↦ heavyTailMeasure).map
              (fun ω' : Fin n → ℝ ↦ ω' k) = heavyTailMeasure :=
            (measurePreserving_eval (fun _ : Fin n ↦ heavyTailMeasure) k).map_eq
          dsimp only [μω']
          rw [← integral_map (f := fun z : ℝ ↦ |z|) (φ := fun ω' : Fin n → ℝ ↦ ω' k)
              (measurable_pi_apply k).aemeasurable continuous_abs.aestronglyMeasurable,
            hmap, integral_abs_heavyTailMeasure]
        simp only [heach, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (f := fun ω' : Fin n → ℝ ↦ ∑ k : Fin n, |ω' k|)
        (Filter.Eventually.of_forall fun ω' ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k) (4 * ((n + 1 : ℕ) : ℝ))
      rw [hS_int, Measure.real_def] at hmarkov
      have hsub : G_sumᶜ ⊆ {ω' : Fin n → ℝ | 4 * ((n + 1 : ℕ) : ℝ) ≤ ∑ k : Fin n, |ω' k|} :=
        fun _ hω' ↦ by
          dsimp only [G_sum, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω' ⊢
          exact (not_le.mp hω').le
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hmul : (4 * ((n + 1 : ℕ) : ℝ)) *
          (μω' {ω' : Fin n → ℝ | 4 * ((n + 1 : ℕ) : ℝ) ≤ ∑ k : Fin n, |ω' k|}).toReal ≤
          (4 * ((n + 1 : ℕ) : ℝ)) * (31 / 64) :=
        hmarkov.trans ((mul_le_mul_of_nonneg_right hn_le (by norm_num)).trans_eq (by ring))
      exact (ENNReal.toReal_mono (measure_ne_top μω' _) (measure_mono hsub)).trans
        (le_of_mul_le_mul_left hmul (by positivity))
    have hG_prev_compl : (μω' G_prevᶜ).toReal ≤ 1 / 12 := by
      have hsub : G_prevᶜ ⊆ ⋃ k : Fin n, {ω' : Fin n → ℝ | 6 * ((n + 1 : ℕ) : ℝ) ≤ ω' k} := by
        intro ω' hω'
        simp only [G_prev, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω'
        obtain ⟨k, _, hk⟩ := hω'; exact Set.mem_iUnion.mpr ⟨k, hk⟩
      have hub : μω' G_prevᶜ ≤ (n : ℝ≥0∞) * heavyTailMeasure A := by
        dsimp only [μω']
        calc (Measure.pi fun _ : Fin n ↦ heavyTailMeasure) G_prevᶜ
            ≤ ∑ k : Fin n, (Measure.pi fun _ : Fin n ↦ heavyTailMeasure)
                {ω' : Fin n → ℝ | 6 * ((n + 1 : ℕ) : ℝ) ≤ ω' k} :=
              (measure_mono hsub).trans
                (measure_iUnion_fintype_le (Measure.pi fun _ : Fin n ↦ heavyTailMeasure) _)
          _ = ∑ _k : Fin n, heavyTailMeasure A := Finset.sum_congr rfl fun k _ ↦ by
              rw [show {ω' : Fin n → ℝ | 6 * ((n + 1 : ℕ) : ℝ) ≤ ω' k} =
                  Function.eval k ⁻¹' A from rfl]
              exact (measurePreserving_eval (fun _ : Fin n ↦ heavyTailMeasure) k).measure_preimage
                hA_meas.nullMeasurableSet
          _ = (n : ℝ≥0∞) * heavyTailMeasure A := by simp
      have hto : (μω' G_prevᶜ).toReal ≤ (n : ℝ) * (heavyTailMeasure A).toReal := by
        simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono (by finiteness) hub
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      calc (μω' G_prevᶜ).toReal ≤ (n : ℝ) * (heavyTailMeasure A).toReal := hto
        _ ≤ ((n + 1 : ℕ) : ℝ) * (1 / (12 * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul hn_le (heavyTailMeasure_tail_le (N := n + 1) (by omega))
              ENNReal.toReal_nonneg (by positivity)
        _ = 1 / 12 := by field_simp
    have hG_inter_ge : 1 / 3 ≤ (μω' (G_sum ∩ G_prev)).toReal := by
      have h1 : (μω' (G_sum ∩ G_prev)).toReal + (μω' (G_sum ∩ G_prev)ᶜ).toReal = 1 := by
        have h := congrArg ENNReal.toReal
          (measure_add_measure_compl (hG_sum_meas.inter hG_prev_meas) (μ := μω'))
        simpa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using h
      have hu : (μω' (G_sum ∩ G_prev)ᶜ).toReal ≤ (μω' G_sumᶜ).toReal + (μω' G_prevᶜ).toReal := by
        have h := ENNReal.toReal_mono (by finiteness)
          ((Set.compl_inter _ _ ▸ measure_union_le G_sumᶜ G_prevᶜ :
            μω' (G_sum ∩ G_prev)ᶜ ≤ μω' G_sumᶜ + μω' G_prevᶜ))
        rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
      linarith
    have hA_ge := heavyTailMeasure_tail_ge (N := n + 1) (by omega)
    rw [show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 from by simp]
    calc (31 / (64 * 96 ^ 2 * 6 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))
        = (1 / 2 : ℝ) * (((31 / (64 * 96 ^ 2 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) *
            (1 / 3)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((heavyTailMeasure A).toReal * (μω' (G_sum ∩ G_prev)).toReal) := by
          gcongr
  refine ⟨hE_meas, ?_⟩
  rw [measure_iUnion hE_disj hE_meas, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  have hpow : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) =
      ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
    conv_lhs => rw [show -(1 / 4 : ℝ) = 1 + -(5 / 4 : ℝ) by norm_num, Real.rpow_add hN_pos,
      Real.rpow_one]
  calc (31 / (64 * 96 ^ 2 * 6 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))
      = ∑ _i : Fin (n + 1),
          (31 / (64 * 96 ^ 2 * 6 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [hpow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    _ ≤ ∑ i : Fin (n + 1), (μX.prod μω (E i)).toReal := Finset.sum_le_sum fun i _ ↦ hEi_ge i

private lemma l2IntervalDist_unitInterval_le_one
    (T₁ T₂ : DomainInterval 0 1 → DomainInterval 0 1) :
    l2IntervalDist unitIntervalUniform T₁ T₂ ≤ 1 := by
  rw [l2IntervalDist_def]
  refine Real.sqrt_le_one.mpr ?_
  calc ∫ x, ((T₁ x : ℝ) - (T₂ x : ℝ)) ^ 2 ∂unitIntervalUniform
      ≤ ∫ _x, (1 : ℝ) ∂unitIntervalUniform :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const 1) (Filter.Eventually.of_forall fun x ↦ by
            have h1 := (T₁ x).2.1; have h2 := (T₁ x).2.2
            have h3 := (T₂ x).2.1; have h4 := (T₂ x).2.2; nlinarith)
    _ = 1 := by simp

/-- **$\Omega(N^{-1/4})$ risk lower bound for EVERY a.s. Fréchet least-squares estimator under
`heavyTailOTLaw N`**: for any $N \ge 1$ and any measurable estimator $\hat{T}_N$ valued in
$\mathcal{T}$ that satisfies `IsFrechetLSEstimator` almost surely under `heavyTailOTLaw N`, both
its $L^2(Q)$ risk and its squared-$L^2(Q)$ risk against `zeroIntervalMap` are at least
$\frac{31}{64 \cdot 96^2 \cdot 12} N^{-1/4}$. -/
theorem heavyTail_ae_isFrechetLSEstimator_l2Risk_ge {N : ℕ} (hN : 1 ≤ N)
    (est : (Fin N → RegressorSpace 0 1 × ResponseSpace) →
      DomainInterval 0 1 → DomainInterval 0 1)
    (hest_mem : ∀ sample, est sample ∈
      optimalTransportMapSet 0 1 (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw))
    (hest_meas : ∀ x, Measurable fun sample ↦ est sample x)
    (hest_fls : ∀ᵐ sample ∂((heavyTailOTLaw N).sampleLaw
        ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩),
      @IsFrechetLSEstimator 0 1 N
        (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
        (fun i ↦ (sample i).1) (fun i ↦ (sample i).2) (est sample)) :
    (31 / (64 * 96 ^ 2 * 12 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      ∫ sample, l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
        (est sample) zeroIntervalMap
        ∂((heavyTailOTLaw N).sampleLaw
          ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩) ∧
    (31 / (64 * 96 ^ 2 * 12 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      ∫ sample, l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
        (est sample) zeroIntervalMap ^ 2
        ∂((heavyTailOTLaw N).sampleLaw
          ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩) := by
  have hQ : avgRegressorMeasure (heavyTailOTLaw N).regressorLaw = unitIntervalUniform := by
    rw [heavyTailOTLaw_regressorLaw, avgRegressorMeasure_diracUniformRegressorLaw]
  have hest_mono : ∀ sample, Monotone (est sample) := fun sample ↦
    mem_optimalTransportMapSet_unitIntervalUniform_iff.mp (hQ ▸ hest_mem sample)
  have hl2_meas : Measurable fun sample ↦
      l2IntervalDist unitIntervalUniform (est sample) zeroIntervalMap :=
    measurable_l2IntervalDist_of_monotone est hest_mono hest_meas measurable_const
  let μX : Measure (Fin N → DomainInterval 0 1) := Measure.pi fun _ ↦ unitIntervalUniform
  let μω : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ heavyTailMeasure
  let P : Measure ((Fin N → DomainInterval 0 1) × (Fin N → ℝ)) := μX.prod μω
  let embed : (Fin N → DomainInterval 0 1) × (Fin N → ℝ) →
      Fin N → RegressorSpace 0 1 × ResponseSpace :=
    fun p ↦ diracSampleEmbed N (fun i ↦ (p.1 i, p.2 i))
  have hembed_meas : Measurable embed :=
    (measurable_diracSampleEmbed N).comp (measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hsample_eq : (heavyTailOTLaw N).sampleLaw
      ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩ = P.map embed := by
    rw [heavyTailOTLaw_sampleLaw]; congr 1; funext p i
    simp only [Function.comp_apply, embed, diracSampleEmbed_apply]
    have hz : (zeroIntervalMap (p.1 i) : ℝ) = 0 := rfl
    change (diracRegressor (p.1 i), diracResponse ((zeroIntervalMap (p.1 i) : ℝ) + p.2 i)) =
      (diracRegressor (p.1 i), diracResponse (p.2 i))
    rw [hz, zero_add]
  have hfls_P : ∀ᵐ p ∂P, @IsFrechetLSEstimator 0 1 N unitIntervalUniform
      (fun i ↦ diracRegressor (p.1 i)) (fun i ↦ diracResponse (p.2 i)) (est (embed p)) := by
    rw [hsample_eq] at hest_fls
    filter_upwards [ae_of_ae_map hembed_meas.aemeasurable hest_fls] with p hp; rwa [hQ] at hp
  obtain ⟨hE_meas, hE_prob⟩ := heavyTail_good_event_prob hN
  let U : Set ((Fin N → DomainInterval 0 1) × (Fin N → ℝ)) := ⋃ i : Fin N,
    {p | (p.1 i : ℝ) ≤ 1 / 2 ∧ 6 * (N : ℝ) ≤ p.2 i ∧
      ∑ j ∈ Finset.univ.erase i, |p.2 j| ≤ 4 * (N : ℝ) ∧ ∀ j < i, p.2 j < 6 * (N : ℝ)}
  have hint_sq_P : Integrable
      (fun p ↦ l2IntervalDist unitIntervalUniform (est (embed p)) zeroIntervalMap ^ 2) P :=
    Integrable.of_bound ((hl2_meas.comp hembed_meas).pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have := l2IntervalDist_nonneg unitIntervalUniform (est (embed p)) zeroIntervalMap
        have := l2IntervalDist_unitInterval_le_one (est (embed p)) zeroIntervalMap; nlinarith)
  have hl2_eq : ∀ sample,
      l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
        (est sample) zeroIntervalMap =
      l2IntervalDist unitIntervalUniform (est sample) zeroIntervalMap := fun _ ↦ by rw [hQ]
  have hsq_ge : (31 / (64 * 96 ^ 2 * 12 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      ∫ sample, l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
        (est sample) zeroIntervalMap ^ 2
        ∂((heavyTailOTLaw N).sampleLaw ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩) := by
    simp_rw [hl2_eq]
    rw [hsample_eq,
      integral_map hembed_meas.aemeasurable (hl2_meas.pow_const 2).aestronglyMeasurable]
    have hres_ge : (1 / 2 : ℝ) * (P U).toReal ≤
        ∫ p in U, l2IntervalDist unitIntervalUniform (est (embed p)) zeroIntervalMap ^ 2 ∂P := by
      rw [show (1 / 2 : ℝ) * (P U).toReal = ∫ _p in U, (1 / 2 : ℝ) ∂P by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]]
      refine integral_mono_ae (integrable_const _)
        (hint_sq_P.mono_measure Measure.restrict_le_self) ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.iUnion hE_meas), ae_restrict_of_ae hfls_P]
        with p hpU hp_fls
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hpU
      exact l2IntervalDist_sq_ge_half_of_val_one (hest_mono (embed p)) hi₀.1
        (isFrechetLSEstimator_dirac_forcing p.1 p.2 i₀ hi₀.2.1 hi₀.2.2.1 hp_fls)
    calc (31 / (64 * 96 ^ 2 * 12 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ))
        = (1 / 2 : ℝ) * ((31 / (64 * 96 ^ 2 * 6 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ (1 / 2 : ℝ) * (P U).toReal := mul_le_mul_of_nonneg_left hE_prob (by norm_num)
      _ ≤ ∫ p in U, l2IntervalDist unitIntervalUniform (est (embed p)) zeroIntervalMap ^ 2 ∂P :=
          hres_ge
      _ ≤ ∫ p, l2IntervalDist unitIntervalUniform (est (embed p)) zeroIntervalMap ^ 2 ∂P :=
          setIntegral_le_integral hint_sq_P (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hl2_ge_sq : ∫ sample, l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
        (est sample) zeroIntervalMap ^ 2
        ∂((heavyTailOTLaw N).sampleLaw ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩) ≤
      ∫ sample, l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
        (est sample) zeroIntervalMap
        ∂((heavyTailOTLaw N).sampleLaw ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩) := by
    have := (heavyTailOTLaw N).isProb_sampleLaw ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩
    simp_rw [hl2_eq]
    refine integral_mono
      (Integrable.of_bound (hl2_meas.pow_const 2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun sample ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have := l2IntervalDist_nonneg unitIntervalUniform (est sample) zeroIntervalMap
          have := l2IntervalDist_unitInterval_le_one (est sample) zeroIntervalMap; nlinarith))
      (Integrable.of_bound hl2_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun sample ↦ by
          rw [Real.norm_of_nonneg (l2IntervalDist_nonneg _ _ _)]
          exact l2IntervalDist_unitInterval_le_one _ _))
      fun sample ↦ by
        have := l2IntervalDist_nonneg unitIntervalUniform (est sample) zeroIntervalMap
        have := l2IntervalDist_unitInterval_le_one (est sample) zeroIntervalMap; nlinarith
  exact ⟨hsq_ge.trans hl2_ge_sq, hsq_ge⟩

private lemma not_rpow_neg_one_fourth_le_of_le_neg_one_third {p : ℝ} (hp : p ≤ -(1 / 3 : ℝ))
    (f : ℕ → ℝ) (hf : ∀ {N : ℕ}, 1 ≤ N →
      (31 / (64 * 96 ^ 2 * 12 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ f N) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N → f N ≤ C * (N : ℝ) ^ p := by
  rintro ⟨C, hC, hrate⟩
  let c : ℝ := 31 / (64 * 96 ^ 2 * 12 : ℝ)
  have hc : 0 < c := by norm_num [c]
  let M : ℕ := Nat.ceil (C / c) + 1
  have hM_pos : 1 ≤ M := by omega
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCM : C < c * (M : ℝ) := ((div_lt_iff₀ hc).mp (calc
    C / c ≤ (Nat.ceil (C / c) : ℝ) := Nat.le_ceil _
    _ < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self (Nat.ceil (C / c)))).trans_eq (mul_comm _ _)
  let N : ℕ := M ^ 12
  have hN : 1 ≤ N := one_le_pow₀ hM_pos
  have hle : c * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ C * (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    (hf hN).trans ((hrate hN).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hp)
        hC.le))
  have hpow4 : (N : ℝ) ^ (-(1 / 4 : ℝ)) = ((M : ℝ) ^ 3)⁻¹ := by
    dsimp only [N]; push_cast
    rw [← Real.rpow_natCast (M : ℝ) 12, ← Real.rpow_mul hM_real.le]; norm_num
  have hpow3 : (N : ℝ) ^ (-(1 / 3 : ℝ)) = ((M : ℝ) ^ 4)⁻¹ := by
    dsimp only [N]; push_cast
    rw [← Real.rpow_natCast (M : ℝ) 12, ← Real.rpow_mul hM_real.le]; norm_num
  rw [hpow4, hpow3] at hle
  have hcontr : C * ((M : ℝ) ^ 4)⁻¹ < c * ((M : ℝ) ^ 3)⁻¹ :=
    (mul_lt_mul_of_pos_right hCM (by positivity)).trans_eq (by field_simp)
  linarith

/-- **Formal Case-2 refutation of literal Corollary 3.2 ($L^2(Q)$ risk rate $N^{-1/3}$)**:
under bare Model `(1)` and Assumptions 2.1–2.3 (`heavyTailOTLaw N`), no constant $C > 0$ allows
an a.s. Fréchet least-squares estimator to achieve worst-case $L^2(Q)$ risk $C N^{-1/3}$ across
all $N \ge 1$. -/
theorem not_frechetLS_l2Risk_le_const_mul_rpow_neg_one_third :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∃ est : (Fin N → RegressorSpace 0 1 × ResponseSpace) →
        DomainInterval 0 1 → DomainInterval 0 1,
        (∀ sample, est sample ∈
          optimalTransportMapSet 0 1 (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)) ∧
        (∀ x, Measurable fun sample ↦ est sample x) ∧
        (∀ᵐ sample ∂((heavyTailOTLaw N).sampleLaw
            ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩),
          @IsFrechetLSEstimator 0 1 N
            (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
            (fun i ↦ (sample i).1) (fun i ↦ (sample i).2) (est sample)) ∧
        (∀ T₀ : optimalTransportMapSet 0 1
            (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw),
          ∫ sample, l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
            (est sample) T₀.1 ∂((heavyTailOTLaw N).sampleLaw T₀) ≤
            C * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by
  rintro ⟨C, hC, hrate⟩
  let f : ℕ → ℝ := fun N ↦ if hN : 1 ≤ N then
    ∫ sample, l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
      ((hrate hN).choose sample) zeroIntervalMap
      ∂((heavyTailOTLaw N).sampleLaw ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩)
    else 0
  refine not_rpow_neg_one_fourth_le_of_le_neg_one_third le_rfl f
    (fun {N} hN ↦ ?_) ⟨C, hC, fun {N} hN ↦ ?_⟩
  · simp only [f, hN, ↓reduceDIte]; have hs := (hrate hN).choose_spec
    exact (heavyTail_ae_isFrechetLSEstimator_l2Risk_ge hN _ hs.1 hs.2.1 hs.2.2.1).1
  · simp only [f, hN, ↓reduceDIte]
    exact (hrate hN).choose_spec.2.2.2 ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩

/-- **Formal Case-2 refutation of literal Corollary 3.2 (squared-$L^2(Q)$ risk rate $N^{-2/3}$)**:
under bare Model `(1)` and Assumptions 2.1–2.3 (`heavyTailOTLaw N`), no constant $C > 0$ allows
an a.s. Fréchet least-squares estimator to achieve worst-case squared-$L^2(Q)$ risk $C N^{-2/3}$
across all $N \ge 1$. -/
theorem not_frechetLS_l2SqRisk_le_const_mul_rpow_neg_two_thirds :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∃ est : (Fin N → RegressorSpace 0 1 × ResponseSpace) →
        DomainInterval 0 1 → DomainInterval 0 1,
        (∀ sample, est sample ∈
          optimalTransportMapSet 0 1 (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)) ∧
        (∀ x, Measurable fun sample ↦ est sample x) ∧
        (∀ᵐ sample ∂((heavyTailOTLaw N).sampleLaw
            ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩),
          @IsFrechetLSEstimator 0 1 N
            (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
            (fun i ↦ (sample i).1) (fun i ↦ (sample i).2) (est sample)) ∧
        (∀ T₀ : optimalTransportMapSet 0 1
            (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw),
          ∫ sample, l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
            (est sample) T₀.1 ^ 2 ∂((heavyTailOTLaw N).sampleLaw T₀) ≤
            C * (N : ℝ) ^ (-(2 / 3 : ℝ))) := by
  rintro ⟨C, hC, hrate⟩
  let f : ℕ → ℝ := fun N ↦ if hN : 1 ≤ N then
    ∫ sample, l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
      ((hrate hN).choose sample) zeroIntervalMap ^ 2
      ∂((heavyTailOTLaw N).sampleLaw ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩)
    else 0
  refine not_rpow_neg_one_fourth_le_of_le_neg_one_third (p := -(2 / 3 : ℝ)) (by norm_num) f
    (fun {N} hN ↦ ?_) ⟨C, hC, fun {N} hN ↦ ?_⟩
  · simp only [f, hN, ↓reduceDIte]; have hs := (hrate hN).choose_spec
    exact (heavyTail_ae_isFrechetLSEstimator_l2Risk_ge hN _ hs.1 hs.2.1 hs.2.2.1).2
  · simp only [f, hN, ↓reduceDIte]
    exact (hrate hN).choose_spec.2.2.2 ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩

private lemma diracFrechetLSEstimator_mem_heavyTail (N : ℕ)
    (sample : Fin N → RegressorSpace 0 1 × ResponseSpace) :
    diracFrechetLSEstimator N sample ∈
      optimalTransportMapSet 0 1 (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw) := by
  rw [heavyTailOTLaw_regressorLaw, avgRegressorMeasure_diracUniformRegressorLaw]
  exact diracIsoLSE_mem_optimalTransportMapSet N _ _

/-- Concrete refutation showing `diracFrechetLSEstimator` does not attain an $O(N^{-1/3})$
$L^2(Q)$ risk rate under `heavyTailOTLaw N`. -/
theorem diracFrechetLSEstimator_heavyTail_not_l2Risk_le :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∫ sample, l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
        (diracFrechetLSEstimator N sample) zeroIntervalMap
        ∂((heavyTailOTLaw N).sampleLaw ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩) ≤
        C * (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
  not_rpow_neg_one_fourth_le_of_le_neg_one_third le_rfl _ fun {N} hN ↦
    (heavyTail_ae_isFrechetLSEstimator_l2Risk_ge hN (diracFrechetLSEstimator N)
      (diracFrechetLSEstimator_mem_heavyTail N) (diracFrechetLSEstimator_measurable N)
      (diracFrechetLSEstimator_ae_isFrechetLSEstimator_heavyTail N _)).1

/-- Concrete refutation showing `diracFrechetLSEstimator` does not attain an $O(N^{-2/3})$
squared-$L^2(Q)$ risk rate under `heavyTailOTLaw N`. -/
theorem diracFrechetLSEstimator_heavyTail_not_l2SqRisk_le :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∫ sample, l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
        (diracFrechetLSEstimator N sample) zeroIntervalMap ^ 2
        ∂((heavyTailOTLaw N).sampleLaw ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩) ≤
        C * (N : ℝ) ^ (-(2 / 3 : ℝ)) :=
  not_rpow_neg_one_fourth_le_of_le_neg_one_third (p := -(2 / 3 : ℝ)) (by norm_num) _
    fun {N} hN ↦
      (heavyTail_ae_isFrechetLSEstimator_l2Risk_ge hN (diracFrechetLSEstimator N)
        (diracFrechetLSEstimator_mem_heavyTail N) (diracFrechetLSEstimator_measurable N)
        (diracFrechetLSEstimator_ae_isFrechetLSEstimator_heavyTail N _)).2

/-- Unconditional non-vacuity witness on the non-degenerate interval $\Omega = [0, 1]$:
for every $N \ge 1$, `heavyTailOTLaw N` has uniform average regressor measure $Q$, satisfies
`AssumptionMaps 0 1 unitIntervalUniform zeroIntervalMap`, admits the almost-sure Fréchet
least-squares estimator `diracFrechetLSEstimator N`, and incurs strictly positive $L^2(Q)$ and
squared-$L^2(Q)$ risk at `zeroIntervalMap`. -/
theorem heavyTailOTLaw_admissible_nonvacuity {N : ℕ} (hN : 1 ≤ N) :
    (0 : ℝ) < 1 ∧
    avgRegressorMeasure (heavyTailOTLaw N).regressorLaw = unitIntervalUniform ∧
    AssumptionMaps 0 1 unitIntervalUniform zeroIntervalMap ∧
    (∀ T₀ : optimalTransportMapSet 0 1 (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw),
      ∀ᵐ sample ∂((heavyTailOTLaw N).sampleLaw T₀),
        @IsFrechetLSEstimator 0 1 N
          (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
          (fun i ↦ (sample i).1) (fun i ↦ (sample i).2)
          (diracFrechetLSEstimator N sample)) ∧
    0 < ∫ sample, l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
      (diracFrechetLSEstimator N sample) zeroIntervalMap
      ∂((heavyTailOTLaw N).sampleLaw ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩) ∧
    0 < ∫ sample, l2IntervalDist (avgRegressorMeasure (heavyTailOTLaw N).regressorLaw)
      (diracFrechetLSEstimator N sample) zeroIntervalMap ^ 2
      ∂((heavyTailOTLaw N).sampleLaw ⟨zeroIntervalMap, zeroIntervalMap_mem_heavyTail N⟩) := by
  have hQ : avgRegressorMeasure (heavyTailOTLaw N).regressorLaw = unitIntervalUniform := by
    rw [heavyTailOTLaw_regressorLaw, avgRegressorMeasure_diracUniformRegressorLaw]
  have hmaps : AssumptionMaps 0 1 unitIntervalUniform zeroIntervalMap := by
    have h := zeroIntervalMap_mem_heavyTail N; rwa [hQ] at h
  have hge := heavyTail_ae_isFrechetLSEstimator_l2Risk_ge hN (diracFrechetLSEstimator N)
    (diracFrechetLSEstimator_mem_heavyTail N) (diracFrechetLSEstimator_measurable N)
    (diracFrechetLSEstimator_ae_isFrechetLSEstimator_heavyTail N _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < (31 / (64 * 96 ^ 2 * 12 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  exact ⟨zero_lt_one, hQ, hmaps, diracFrechetLSEstimator_ae_isFrechetLSEstimator_heavyTail N,
    hpos.trans_le hge.1, hpos.trans_le hge.2⟩

end ForcingAndRefutation

end Papers.arxiv_2206_01447
