module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Perfect partitions of a
   random set of integers", arXiv:2210.00656, https://arxiv.org/abs/2210.00656, DOI:
   https://doi.org/10.1017/jpr.2026.10086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00656.Combinatorics
public import Papers.arxiv_2210_00656.CharFunBounds
public import Papers.arxiv_2210_00656.PhaseThresholds

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Second-Moment Peripheral Contraction, Tuple Decomposition, and Gaussian Tail Bounds

Proves under standard Lean axioms the peripheral contraction bounds, even-tuple decomposition,
local Gaussian covariance decay, and negligible peripheral-and-tail integral estimates for the
second moment of `perfectPartitionCount` in Boris Pittel, *Perfect partitions of a random set of
integers* (`arXiv:2210.00656`, `main.tex`, Section 4,
lines 1080–1181).

## Main declarations
* `secondMomentFarSet`, `coarsePairRegion`, `norm_covKernel_le_of_not_mem_coarsePairRegion`,
  `setIntegral_not_mem_coarsePairRegion_le`, `scaledEvenTuple`, `secondMomentScaledCoord`,
  `two_mul_dvd_scaledEvenTuple_sub`, `secondMomentDecayConst`, `evenZeroSumBox2`,
  `secondMomentCentralSet`, `exists_setIntegral_coarsePairRegion_sdiff_secondMomentCentralSet_le`,
  `tendsto_setIntegral_sdiff_secondMomentCentralSet_div`, `not_singlePair_prov_witness_three`.

## Formalization Notes
* **Line 1169 (`\eqref{prov}`)**: Bounding one pair on `D_\varepsilon` gives `2(ν - 1) /
  log((1 - ν⁻²)⁻¹)` (`not_singlePair_prov_witness_three` witnesses at `ν = 3`, `M = expScaleSeq
  (1 / 20)` that `(1 - ε)^n M(n)^4 → ∞` for every `ε < 1 / 9` even though `lim (n / log M) = 20 >
  secondMomentThreshold 3`). By the `2 × 2` difference identity (`2 ≤ ν`), one large reduced
  coordinate forces a second distinct pair
  (`exists_two_pairs_norm_charFun_le_of_not_mem_coarsePairRegion`), giving
  `ν^2 (1 - 2 ν^{-2} (1 - η))` (`norm_covKernel_le_of_not_mem_coarsePairRegion`) and proving
  `\eqref{per}` down to `secondMomentThreshold ν`.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Matrix

namespace Papers.arxiv_2210_00656

private lemma norm_covKernel_le_doubleSum (ν M : ℕ) (x x' : Fin ν → ℝ) :
    ‖∫ t, perfectCharKernel ν x t * starRingEnd ℂ (perfectCharKernel ν x' t)
      ∂uniformIccMeasure M‖ ≤ ∑ q : Fin ν × Fin ν,
        ‖uniformIccCharFun M (partDiffCoord ν x q.1 - partDiffCoord ν x' q.2)‖ := by
  rw [integral_perfectCharKernel_mul_conj_uniformIccMeasure, ← Fintype.sum_prod_type']
  exact norm_sum_le _ _

private lemma integrableOn_covKernel_pow (ν n M : ℕ) :
    IntegrableOn (fun p : (Fin ν → ℝ) × (Fin ν → ℝ) ↦ ‖∫ t, perfectCharKernel ν p.1 t *
      starRingEnd ℂ (perfectCharKernel ν p.2 t) ∂uniformIccMeasure M‖ ^ n)
      (fourierCube ν ×ˢ fourierCube ν) volume :=
  (((continuous_integral_perfectCharKernel_mul_conj ν M).norm).pow n
    ).continuousOn.integrableOn_compact ((isCompact_fourierCube ν).prod (isCompact_fourierCube ν))

private lemma setIntegral_covKernel_pow_le {ν n M : ℕ} {S : Set ((Fin ν → ℝ) × (Fin ν → ℝ))}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ fourierCube ν ×ˢ fourierCube ν) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ p ∈ S, ‖∫ t, perfectCharKernel ν p.1 t *
      starRingEnd ℂ (perfectCharKernel ν p.2 t) ∂uniformIccMeasure M‖ ≤ B) :
    ∫ p in S, ‖∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
      ∂uniformIccMeasure M‖ ^ n ≤ (2 * Real.pi) ^ (2 * ν) * B ^ n := by
  have hvol : volume (fourierCube ν ×ˢ fourierCube ν) =
      ENNReal.ofReal ((2 * Real.pi) ^ (2 * ν)) := by
    rw [show (volume : Measure ((Fin ν → ℝ) × (Fin ν → ℝ))) = volume.prod volume from rfl,
      Measure.prod_prod, volume_fourierCube, ← ENNReal.ofReal_mul (by positivity), ← pow_add,
      ← two_mul ν]
  have hfin : volume (fourierCube ν ×ˢ fourierCube ν) < ⊤ := hvol ▸ ENNReal.ofReal_lt_top
  refine (setIntegral_mono_on ((integrableOn_covKernel_pow ν n M).mono_set hS_sub)
    (integrableOn_const (lt_of_le_of_lt (measure_mono hS_sub) hfin).ne) hS_meas
    fun p hp ↦ pow_le_pow_left₀ (norm_nonneg _) (hB p hp) n).trans ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def]
  exact mul_le_mul_of_nonneg_right ((ENNReal.toReal_mono hfin.ne (measure_mono hS_sub)).trans_eq
    (by rw [hvol, ENNReal.toReal_ofReal (by positivity)])) (pow_nonneg hB0 n)

/-- Single-pair far region where some cross frequency has `‖uniformIccCharFun M‖ ≤ 1 - ε ν^2`. -/
noncomputable def secondMomentFarSet (ν M : ℕ) (ε : ℝ) : Set ((Fin ν → ℝ) × (Fin ν → ℝ)) :=
  {p ∈ fourierCube ν ×ˢ fourierCube ν | ∃ a b : Fin ν,
    ‖uniformIccCharFun M (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b)‖ ≤ 1 - ε * (ν : ℝ) ^ 2}
/-- Unfolding lemma for `secondMomentFarSet`. -/
lemma secondMomentFarSet_def (ν M : ℕ) (ε : ℝ) : secondMomentFarSet ν M ε =
    {p ∈ fourierCube ν ×ˢ fourierCube ν | ∃ a b : Fin ν,
      ‖uniformIccCharFun M (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b)‖ ≤
        1 - ε * (ν : ℝ) ^ 2} := rfl
/-- `secondMomentFarSet ν M ε` lies inside `fourierCube ν ×ˢ fourierCube ν`. -/
theorem secondMomentFarSet_subset (ν M : ℕ) (ε : ℝ) :
    secondMomentFarSet ν M ε ⊆ fourierCube ν ×ˢ fourierCube ν := fun _ hp ↦ hp.1
/-- `secondMomentFarSet ν M ε` is Borel measurable. -/
theorem measurableSet_secondMomentFarSet (ν M : ℕ) (ε : ℝ) :
    MeasurableSet (secondMomentFarSet ν M ε) := by
  rw [show secondMomentFarSet ν M ε = (fourierCube ν ×ˢ fourierCube ν) ∩ ⋃ a : Fin ν, ⋃ b : Fin ν,
    {p | ‖uniformIccCharFun M (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b)‖ ≤
      1 - ε * (ν : ℝ) ^ 2} by ext; simp [secondMomentFarSet]]
  exact ((measurableSet_fourierCube ν).prod (measurableSet_fourierCube ν)).inter <|
    MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦ (isClosed_le
      (((continuous_uniformIccCharFun M).comp (((continuous_partDiffCoord ν a).comp
        continuous_fst).sub ((continuous_partDiffCoord ν b).comp continuous_snd))).norm)
      continuous_const).measurableSet

/-- On `secondMomentFarSet ν M ε`, the covariance kernel has modulus at most `ν^2 (1 - ε)`. -/
theorem norm_covKernel_le_of_mem_secondMomentFarSet {ν M : ℕ} {ε : ℝ}
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ secondMomentFarSet ν M ε) :
    ‖∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
      ∂uniformIccMeasure M‖ ≤ (ν : ℝ) ^ 2 * (1 - ε) := by
  obtain ⟨_, a₀, b₀, hab₀⟩ := hp; refine (norm_covKernel_le_doubleSum ν M p.1 p.2).trans ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (a₀, b₀))]
  have hrest := (Finset.sum_le_sum (s := Finset.univ.erase (a₀, b₀)) fun q _ ↦
    norm_uniformIccCharFun_le_one M (partDiffCoord ν p.1 q.1 - partDiffCoord ν p.2 q.2)).trans_eq
    (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_sub (Nat.mul_pos a₀.pos a₀.pos)]; push_cast; ring : _ = (ν : ℝ) ^ 2 - 1)
  linarith

/-- Normalized integral bound over `secondMomentFarSet ν M ε` when `ε ≤ 1`. -/
theorem setIntegral_secondMomentFarSet_le (ν n M : ℕ) {ε : ℝ} (hε : ε ≤ 1) :
    ((2 * Real.pi) ^ (2 * ν))⁻¹ * ∫ p in secondMomentFarSet ν M ε,
      ‖∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
        ∂uniformIccMeasure M‖ ^ n ≤ (ν : ℝ) ^ (2 * n) * (1 - ε) ^ n :=
  (mul_le_mul_of_nonneg_left (setIntegral_covKernel_pow_le (measurableSet_secondMomentFarSet ν M ε)
    (secondMomentFarSet_subset ν M ε) (mul_nonneg (sq_nonneg _) (by linarith))
    fun _ ↦ norm_covKernel_le_of_mem_secondMomentFarSet) (by positivity)).trans_eq
    (by rw [inv_mul_cancel_left₀ (by positivity), mul_pow, ← pow_mul])

/-- Coarse central pair region where all cross reduced coordinates are at most `3π / (M η)`. -/
noncomputable def coarsePairRegion (ν M : ℕ) (η : ℝ) : Set ((Fin ν → ℝ) × (Fin ν → ℝ)) :=
  {p ∈ fourierCube ν ×ˢ fourierCube ν | ∀ a b : Fin ν,
    |reducedCoord (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b)| ≤ 3 * Real.pi / ((M : ℝ) * η)}
/-- Unfolding lemma for `coarsePairRegion`. -/
lemma coarsePairRegion_def (ν M : ℕ) (η : ℝ) : coarsePairRegion ν M η =
    {p ∈ fourierCube ν ×ˢ fourierCube ν | ∀ a b : Fin ν,
      |reducedCoord (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b)| ≤
        3 * Real.pi / ((M : ℝ) * η)} := rfl
/-- `coarsePairRegion ν M η` lies inside `fourierCube ν ×ˢ fourierCube ν`. -/
theorem coarsePairRegion_subset (ν M : ℕ) (η : ℝ) :
    coarsePairRegion ν M η ⊆ fourierCube ν ×ˢ fourierCube ν := fun _ hp ↦ hp.1
/-- `coarsePairRegion ν M η` is Borel measurable. -/
theorem measurableSet_coarsePairRegion (ν M : ℕ) (η : ℝ) :
    MeasurableSet (coarsePairRegion ν M η) := by
  rw [show coarsePairRegion ν M η = (fourierCube ν ×ˢ fourierCube ν) ∩ ⋂ a : Fin ν, ⋂ b : Fin ν,
    {p | |reducedCoord (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b)| ≤
      3 * Real.pi / ((M : ℝ) * η)} by ext; simp [coarsePairRegion]]
  exact ((measurableSet_fourierCube ν).prod (measurableSet_fourierCube ν)).inter <|
    MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      (continuous_abs.measurable.comp <| measurable_reducedCoord.comp <|
        ((continuous_partDiffCoord ν a).measurable.comp measurable_fst).sub
          ((continuous_partDiffCoord ν b).measurable.comp measurable_snd)) measurableSet_Iic

/-- Evenness of `|reducedCoord ·|` on `ℝ`. -/
theorem abs_reducedCoord_neg (y : ℝ) : |reducedCoord (-y)| = |reducedCoord y| := by
  have hle : ∀ t : ℝ, |reducedCoord (-t)| ≤ |reducedCoord t| := fun t ↦
    (abs_reducedCoord_le_abs_sub_even_pi (even_nearestEvenPiMultiple t).neg).trans_eq <| by
      rw [reducedCoord_def, Int.cast_neg, show -t - -(nearestEvenPiMultiple t : ℝ) * Real.pi =
        -(t - (nearestEvenPiMultiple t : ℝ) * Real.pi) by ring, abs_neg]
  exact le_antisymm (hle y) (by simpa using hle (-y))

/-- Subadditivity of `|reducedCoord ·|` on `ℝ`. -/
theorem abs_reducedCoord_add_le (y₁ y₂ : ℝ) :
    |reducedCoord (y₁ + y₂)| ≤ |reducedCoord y₁| + |reducedCoord y₂| :=
  (abs_reducedCoord_le_abs_sub_even_pi
    ((even_nearestEvenPiMultiple y₁).add (even_nearestEvenPiMultiple y₂))).trans <| by
    rw [Int.cast_add, show y₁ + y₂ - ((nearestEvenPiMultiple y₁ : ℝ) +
      (nearestEvenPiMultiple y₂ : ℝ)) * Real.pi = reducedCoord y₁ + reducedCoord y₂ by
        simp only [reducedCoord_def]; ring]; exact abs_add_le _ _

private lemma coarsePairRegion_swap {ν M : ℕ} {η : ℝ} {p : (Fin ν → ℝ) × (Fin ν → ℝ)}
    (hp : p ∈ coarsePairRegion ν M η) : p.swap ∈ coarsePairRegion ν M η :=
  ⟨⟨hp.1.2, hp.1.1⟩, fun b a ↦ by
    rw [show partDiffCoord ν p.swap.1 b - partDiffCoord ν p.swap.2 a =
      -(partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) by simp [Prod.swap], abs_reducedCoord_neg]
    exact hp.2 a b⟩
private lemma exists_ne_fin {ν : ℕ} (hν : 2 ≤ ν) (a : Fin ν) : ∃ a' : Fin ν, a' ≠ a :=
  if ha : a.val = 0 then ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp [ha] at this⟩
  else ⟨⟨0, by omega⟩, fun h ↦ ha (congrArg Fin.val h).symm⟩
private lemma norm_charFun_le_of_pi_div_lt {M : ℕ} (hM : 1 ≤ M) {η y : ℝ} (hη : 0 < η)
    (hy : Real.pi / ((M : ℝ) * η) < |reducedCoord y|) : ‖uniformIccCharFun M y‖ ≤ η := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hpos : 0 < Real.pi / ((M : ℝ) * η) := by positivity
  rw [← uniformIccCharFun_reducedCoord M y]
  refine (norm_uniformIccCharFun_le_pi_div hM (abs_pos.mp (lt_trans hpos hy))
    (abs_reducedCoord_le_pi y)).trans ((div_le_iff₀ (mul_pos hM0 (lt_trans hpos hy))).mpr ?_)
  linarith [mul_lt_mul_of_pos_left hy (mul_pos hM0 hη),
    show (M : ℝ) * η * (Real.pi / ((M : ℝ) * η)) = Real.pi by field_simp]

/-- Outside `coarsePairRegion ν M η`, two distinct index pairs have `‖uniformIccCharFun M‖ ≤ η`. -/
theorem exists_two_pairs_norm_charFun_le_of_not_mem_coarsePairRegion
    {ν M : ℕ} (hν : 2 ≤ ν) (hM : 1 ≤ M) {η : ℝ} (hη : 0 < η) {p : (Fin ν → ℝ) × (Fin ν → ℝ)}
    (hp : p ∈ (fourierCube ν ×ˢ fourierCube ν) \ coarsePairRegion ν M η) :
    ∃ q₁ q₂ : Fin ν × Fin ν, q₁ ≠ q₂ ∧
      ‖uniformIccCharFun M (partDiffCoord ν p.1 q₁.1 - partDiffCoord ν p.2 q₁.2)‖ ≤ η ∧
      ‖uniformIccCharFun M (partDiffCoord ν p.1 q₂.1 - partDiffCoord ν p.2 q₂.2)‖ ≤ η := by
  have hnot : ¬ ∀ a b : Fin ν, |reducedCoord (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b)| ≤
      3 * Real.pi / ((M : ℝ) * η) := fun hall ↦ hp.2 ⟨hp.1, hall⟩
  push Not at hnot; obtain ⟨a₀, b₀, hab₀⟩ := hnot
  obtain ⟨a₁, ha₁⟩ := exists_ne_fin hν a₀; obtain ⟨b₁, hb₁⟩ := exists_ne_fin hν b₀
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hthr : 0 < Real.pi / ((M : ℝ) * η) := by positivity
  let d : Fin ν → Fin ν → ℝ := fun a b ↦ partDiffCoord ν p.1 a - partDiffCoord ν p.2 b
  have h3eq : 3 * Real.pi / ((M : ℝ) * η) = 3 * (Real.pi / ((M : ℝ) * η)) := by ring
  have h00 : 3 * Real.pi / ((M : ℝ) * η) < |reducedCoord (d a₀ b₀)| := hab₀
  have hq₁ := norm_charFun_le_of_pi_div_lt hM hη (y := d a₀ b₀) (by linarith)
  have htri : |reducedCoord (d a₀ b₀)| ≤
      |reducedCoord (d a₀ b₁)| + |reducedCoord (d a₁ b₁)| + |reducedCoord (d a₁ b₀)| := by
    rw [show d a₀ b₀ = (d a₀ b₁ + -d a₁ b₁) + d a₁ b₀ by simp only [d]; ring]
    linarith [abs_reducedCoord_add_le (d a₀ b₁ + -d a₁ b₁) (d a₁ b₀),
      abs_reducedCoord_add_le (d a₀ b₁) (-d a₁ b₁), abs_reducedCoord_neg (d a₁ b₁)]
  by_cases h01 : Real.pi / ((M : ℝ) * η) < |reducedCoord (d a₀ b₁)|
  · exact ⟨(a₀, b₀), (a₀, b₁), fun h ↦ hb₁ (Prod.mk.inj h).2.symm, hq₁,
      norm_charFun_le_of_pi_div_lt hM hη h01⟩
  · by_cases h11 : Real.pi / ((M : ℝ) * η) < |reducedCoord (d a₁ b₁)|
    · exact ⟨(a₀, b₀), (a₁, b₁), fun h ↦ ha₁ (Prod.mk.inj h).1.symm, hq₁,
        norm_charFun_le_of_pi_div_lt hM hη h11⟩
    · exact ⟨(a₀, b₀), (a₁, b₀), fun h ↦ ha₁ (Prod.mk.inj h).1.symm, hq₁,
        norm_charFun_le_of_pi_div_lt hM hη (by linarith)⟩

/-- Sharp two-pair contraction bound outside `coarsePairRegion ν M η`. -/
theorem norm_covKernel_le_of_not_mem_coarsePairRegion
    {ν M : ℕ} (hν : 2 ≤ ν) (hM : 1 ≤ M) {η : ℝ} (hη : 0 < η) {p : (Fin ν → ℝ) × (Fin ν → ℝ)}
    (hp : p ∈ (fourierCube ν ×ˢ fourierCube ν) \ coarsePairRegion ν M η) :
    ‖∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
      ∂uniformIccMeasure M‖ ≤ (ν : ℝ) ^ 2 * (1 - 2 * ((ν : ℝ) ^ 2)⁻¹ * (1 - η)) := by
  obtain ⟨q₁, q₂, hne, hq₁, hq₂⟩ :=
    exists_two_pairs_norm_charFun_le_of_not_mem_coarsePairRegion hν hM hη hp
  have hν_sq : 4 ≤ ν * ν := Nat.mul_le_mul hν hν
  refine (norm_covKernel_le_doubleSum ν M p.1 p.2).trans ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₁),
    ← Finset.add_sum_erase (Finset.univ.erase q₁) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ q₂⟩)]
  have hrest := (Finset.sum_le_sum (s := (Finset.univ.erase q₁).erase q₂) fun q _ ↦
    norm_uniformIccCharFun_le_one M (partDiffCoord ν p.1 q.1 - partDiffCoord ν p.2 q.2)).trans_eq
    (by rw [Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ q₂⟩),
          Finset.card_erase_of_mem (Finset.mem_univ q₁), Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, mul_one, show ν * ν - 1 - 1 = ν * ν - 2 by omega,
          Nat.cast_sub (by omega : 2 ≤ ν * ν)]; push_cast; ring : _ = (ν : ℝ) ^ 2 - 2)
  have hν0 : (ν : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  linarith [show η + (η + ((ν : ℝ) ^ 2 - 2)) =
    (ν : ℝ) ^ 2 * (1 - 2 * ((ν : ℝ) ^ 2)⁻¹ * (1 - η)) by field_simp; ring]

/-- Normalized integral bound over `(fourierCube ν ×ˢ fourierCube ν) \ coarsePairRegion ν M η`. -/
theorem setIntegral_not_mem_coarsePairRegion_le
    {ν n M : ℕ} (hν : 2 ≤ ν) (hM : 1 ≤ M) {η : ℝ} (hη : 0 < η) :
    ((2 * Real.pi) ^ (2 * ν))⁻¹ * ∫ p in (fourierCube ν ×ˢ fourierCube ν) \ coarsePairRegion ν M η,
      ‖∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
        ∂uniformIccMeasure M‖ ^ n ≤
        (ν : ℝ) ^ (2 * n) * (1 - 2 * ((ν : ℝ) ^ 2)⁻¹ * (1 - η)) ^ n := by
  have hν2 : (4 : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν]
  have hB0 : 0 ≤ (ν : ℝ) ^ 2 * (1 - 2 * ((ν : ℝ) ^ 2)⁻¹ * (1 - η)) := by
    have : (ν : ℝ) ^ 2 ≠ 0 := by linarith
    rw [show (ν : ℝ) ^ 2 * (1 - 2 * ((ν : ℝ) ^ 2)⁻¹ * (1 - η)) = (ν : ℝ) ^ 2 - 2 + 2 * η by
      field_simp; ring]; linarith
  exact (mul_le_mul_of_nonneg_left (setIntegral_covKernel_pow_le
    (((measurableSet_fourierCube ν).prod (measurableSet_fourierCube ν)).diff
      (measurableSet_coarsePairRegion ν M η))
    Set.sdiff_subset hB0 fun _ ↦ norm_covKernel_le_of_not_mem_coarsePairRegion hν hM hη)
    (by positivity)).trans_eq (by rw [inv_mul_cancel_left₀ (by positivity), mul_pow, ← pow_mul])

/-- Even integer `k_a(x) = nearestEvenPiMultiple (ν * y_a(x))` approximating `(ν / π) y_a(x)`. -/
noncomputable def scaledEvenTuple (ν : ℕ) (x : Fin ν → ℝ) (a : Fin ν) : ℤ :=
  nearestEvenPiMultiple ((ν : ℝ) * partDiffCoord ν x a)
/-- Unfolding lemma for `scaledEvenTuple`. -/
lemma scaledEvenTuple_def (ν : ℕ) (x : Fin ν → ℝ) (a : Fin ν) :
    scaledEvenTuple ν x a = nearestEvenPiMultiple ((ν : ℝ) * partDiffCoord ν x a) := rfl
/-- Every coordinate of `scaledEvenTuple ν x` is an even integer. -/
theorem even_scaledEvenTuple (ν : ℕ) (x : Fin ν → ℝ) (a : Fin ν) :
    Even (scaledEvenTuple ν x a) := even_nearestEvenPiMultiple _
/-- On `fourierCube ν` (`1 ≤ ν`), every entry satisfies `|scaledEvenTuple ν x a| ≤ 2 ν^2`. -/
theorem abs_scaledEvenTuple_le {ν : ℕ} (hν : 1 ≤ ν) {x : Fin ν → ℝ}
    (hx : x ∈ fourierCube ν) (a : Fin ν) : |scaledEvenTuple ν x a| ≤ 2 * (ν : ℤ) ^ 2 := by
  have hy := abs_partDiffCoord_le_of_mem_fourierCube hν hx a
  have hmul : |(ν : ℝ) * partDiffCoord ν x a| ≤ (2 * (ν : ℝ) ^ 2 - 2) * Real.pi := by
    rw [abs_mul, abs_of_pos (Nat.cast_pos.mpr hν)]
    nlinarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg ν), Real.pi_pos,
      Nat.one_le_cast (α := ℝ) |>.mpr hν]
  obtain ⟨_, _⟩ := abs_le.mp hmul; have h2pi : 0 < 2 * Real.pi := by positivity
  have hlo : -((ν : ℤ) ^ 2) ≤ ⌊((ν : ℝ) * partDiffCoord ν x a + Real.pi) / (2 * Real.pi)⌋ :=
    Int.le_floor.mpr <| (le_div_iff₀ h2pi).mpr <| by push_cast; linarith [Real.pi_pos]
  have hhi : ⌊((ν : ℝ) * partDiffCoord ν x a + Real.pi) / (2 * Real.pi)⌋ < (ν : ℤ) ^ 2 + 1 :=
    Int.floor_lt.mpr <| (div_lt_iff₀ h2pi).mpr <| by push_cast; linarith [Real.pi_pos]
  rw [scaledEvenTuple_def, nearestEvenPiMultiple_def]; exact abs_le.mpr ⟨by omega, by omega⟩

/-- Rescaled local coordinate `ξ_a(x) = M (y_a(x) - (π / ν) k_a(x))` for the second moment. -/
noncomputable def secondMomentScaledCoord (ν M : ℕ) (x : Fin ν → ℝ) (a : Fin ν) : ℝ :=
  (M : ℝ) * (partDiffCoord ν x a - (Real.pi / (ν : ℝ)) * (scaledEvenTuple ν x a : ℝ))
/-- Unfolding lemma for `secondMomentScaledCoord`. -/
lemma secondMomentScaledCoord_def (ν M : ℕ) (x : Fin ν → ℝ) (a : Fin ν) :
    secondMomentScaledCoord ν M x a =
      (M : ℝ) * (partDiffCoord ν x a - (Real.pi / (ν : ℝ)) * (scaledEvenTuple ν x a : ℝ)) := rfl
private lemma measurable_secondMomentScaledCoord (ν M : ℕ) (a : Fin ν) :
    Measurable (fun x : Fin ν → ℝ ↦ secondMomentScaledCoord ν M x a) :=
  measurable_const.mul <| (continuous_partDiffCoord ν a).measurable.sub <|
    measurable_const.mul ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
      (measurable_nearestEvenPiMultiple.comp
        (measurable_const.mul (continuous_partDiffCoord ν a).measurable)))
private lemma nu_mul_coarseBound_lt {ν M : ℕ} (hν : 1 ≤ ν) {η : ℝ} (hη : 0 < η)
    (hM : 6 * (ν : ℝ) / η < (M : ℝ)) :
    (ν : ℝ) * (3 * Real.pi / ((M : ℝ) * η)) < Real.pi / 2 := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hMη : 6 * (ν : ℝ) < (M : ℝ) * η := (div_lt_iff₀ hη).mp hM
  rw [show (ν : ℝ) * (3 * Real.pi / ((M : ℝ) * η)) =
    (3 * (ν : ℝ) * Real.pi) / ((M : ℝ) * η) by ring, div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]
private lemma abs_nu_mul_partDiffCoord_sub_sum_lt {ν M : ℕ} (hν : 1 ≤ ν) {η : ℝ} (hη : 0 < η)
    (hM : 6 * (ν : ℝ) / η < (M : ℝ)) {p : (Fin ν → ℝ) × (Fin ν → ℝ)}
    (hp : p ∈ coarsePairRegion ν M η) (a : Fin ν) :
    |(ν : ℝ) * partDiffCoord ν p.1 a - ((∑ b,
      nearestEvenPiMultiple (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) : ℤ) : ℝ) * Real.pi| <
        Real.pi / 2 := by
  rw [show (ν : ℝ) * partDiffCoord ν p.1 a - ((∑ b,
      nearestEvenPiMultiple (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) : ℤ) : ℝ) * Real.pi =
      ∑ b, reducedCoord (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) by
    simp only [reducedCoord_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_partDiffCoord, Int.cast_sum, Finset.sum_mul]; ring]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt <|
    (Finset.sum_le_sum (g := fun _ ↦ 3 * Real.pi / ((M : ℝ) * η)) fun b _ ↦ hp.2 a b).trans_lt
      (by simpa [Finset.sum_const, nsmul_eq_mul] using nu_mul_coarseBound_lt hν hη hM)

/-- Summing the cross nearest even multiples over `b` recovers `scaledEvenTuple ν p.1 a`. -/
theorem sum_nearestEvenPiMultiple_right_eq_scaledEvenTuple
    {ν M : ℕ} (hν : 3 ≤ ν) {η : ℝ} (hη : 0 < η) (hM : 6 * (ν : ℝ) / η < (M : ℝ))
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ coarsePairRegion ν M η) (a : Fin ν) :
    ∑ b : Fin ν, nearestEvenPiMultiple (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) =
      scaledEvenTuple ν p.1 a :=
  eq_nearestEvenPiMultiple_of_abs_lt_pi
    (even_iff_two_dvd.mpr (Finset.dvd_sum fun _ _ ↦
      even_iff_two_dvd.mp (even_nearestEvenPiMultiple _)))
    ((abs_nu_mul_partDiffCoord_sub_sum_lt (by omega) hη hM hp a).trans (by linarith [Real.pi_pos]))

/-- Minus the sum of cross nearest even multiples over `a` recovers `scaledEvenTuple ν p.2 b`. -/
theorem neg_sum_nearestEvenPiMultiple_left_eq_scaledEvenTuple
    {ν M : ℕ} (hν : 3 ≤ ν) {η : ℝ} (hη : 0 < η) (hM : 6 * (ν : ℝ) / η < (M : ℝ))
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ coarsePairRegion ν M η) (b : Fin ν) :
    -∑ a : Fin ν, nearestEvenPiMultiple (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) =
      scaledEvenTuple ν p.2 b := by
  change _ = scaledEvenTuple ν p.swap.1 b
  rw [← sum_nearestEvenPiMultiple_right_eq_scaledEvenTuple hν hη hM (coarsePairRegion_swap hp) b,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ eq_nearestEvenPiMultiple_of_abs_lt_pi
    (even_nearestEvenPiMultiple _).neg ?_
  have hlt : 3 * Real.pi / ((M : ℝ) * η) < Real.pi := by
    have h1 := nu_mul_coarseBound_lt (by omega : 1 ≤ ν) hη hM
    have h2 : (1 : ℝ) ≤ ν := Nat.one_le_cast.mpr (by omega)
    nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) Real.pi_pos.le)
      (mul_pos (lt_trans (by positivity) hM) hη).le, Real.pi_pos]
  simpa only [Prod.swap, reducedCoord_def, Int.cast_neg, show partDiffCoord ν p.2 b -
      partDiffCoord ν p.1 a -
        -(nearestEvenPiMultiple (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) : ℝ) * Real.pi =
      -(partDiffCoord ν p.1 a - partDiffCoord ν p.2 b -
        (nearestEvenPiMultiple (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) : ℝ) * Real.pi) by
      ring, abs_neg] using (hp.2 a b).trans_lt hlt

/-- Cross difference `scaledEvenTuple ν p.1 a - scaledEvenTuple ν p.2 b` equals `ν` times the cross
nearest even integer on `coarsePairRegion ν M η`. -/
theorem scaledEvenTuple_sub_eq_mul_nearestEvenPiMultiple
    {ν M : ℕ} (hν : 3 ≤ ν) {η : ℝ} (hη : 0 < η) (hM : 6 * (ν : ℝ) / η < (M : ℝ))
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ coarsePairRegion ν M η) (a b : Fin ν) :
    scaledEvenTuple ν p.1 a - scaledEvenTuple ν p.2 b =
      (ν : ℤ) * nearestEvenPiMultiple (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) := by
  have ha := abs_nu_mul_partDiffCoord_sub_sum_lt (by omega) hη hM hp a
  rw [sum_nearestEvenPiMultiple_right_eq_scaledEvenTuple hν hη hM hp a] at ha
  have hb := abs_nu_mul_partDiffCoord_sub_sum_lt (by omega) hη hM (coarsePairRegion_swap hp) b
  rw [sum_nearestEvenPiMultiple_right_eq_scaledEvenTuple
    hν hη hM (coarsePairRegion_swap hp) b] at hb; dsimp only [Prod.swap] at hb
  set kab := nearestEvenPiMultiple (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b)
  set m : ℤ := scaledEvenTuple ν p.1 a - scaledEvenTuple ν p.2 b - (ν : ℤ) * kab
  set r₁ := (ν : ℝ) * partDiffCoord ν p.1 a - (scaledEvenTuple ν p.1 a : ℝ) * Real.pi
  set r₂ := (ν : ℝ) * partDiffCoord ν p.2 b - (scaledEvenTuple ν p.2 b : ℝ) * Real.pi
  set r₃ := (ν : ℝ) * reducedCoord (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b)
  have h3 : |r₃| < Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg ν)]
    exact (mul_le_mul_of_nonneg_left (hp.2 a b) (Nat.cast_nonneg ν)).trans_lt
      (nu_mul_coarseBound_lt (by omega) hη hM)
  have hid : |(m : ℝ)| * Real.pi = |-r₁ + r₂ + r₃| := by
    rw [← abs_of_pos Real.pi_pos, ← abs_mul]; congr 1
    simp only [m, kab, r₁, r₂, r₃, reducedCoord_def]; push_cast; ring
  have habs_lt2 : |m| < 2 := by
    exact_mod_cast (mul_lt_mul_iff_left₀ Real.pi_pos).mp (by
      linarith [hid, abs_add_le (-r₁ + r₂) r₃, abs_add_le (-r₁) r₂, abs_neg r₁, Real.pi_pos] :
        |(m : ℝ)| * Real.pi < 2 * Real.pi)
  obtain ⟨q, hq⟩ : Even m := ((even_scaledEvenTuple ν p.1 a).sub (even_scaledEvenTuple ν p.2 b)).sub
    ((even_nearestEvenPiMultiple _).mul_left (ν : ℤ))
  have : m = 0 := by cases abs_cases m <;> omega
  omega

/-- On `coarsePairRegion`, `2 * ν` divides `scaledEvenTuple ν p.1 a - scaledEvenTuple ν p.2 b`. -/
theorem two_mul_dvd_scaledEvenTuple_sub
    {ν M : ℕ} (hν : 3 ≤ ν) {η : ℝ} (hη : 0 < η) (hM : 6 * (ν : ℝ) / η < (M : ℝ))
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ coarsePairRegion ν M η) (a b : Fin ν) :
    (2 * (ν : ℤ)) ∣ (scaledEvenTuple ν p.1 a - scaledEvenTuple ν p.2 b) := by
  rw [scaledEvenTuple_sub_eq_mul_nearestEvenPiMultiple hν hη hM hp a b]
  obtain ⟨r, hr⟩ := even_nearestEvenPiMultiple (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b)
  exact ⟨r, by rw [hr]; ring⟩

/-- On `coarsePairRegion ν M η`, `scaledEvenTuple ν p.1` sums to zero. -/
theorem sum_scaledEvenTuple_fst_eq_zero
    {ν M : ℕ} (hν : 3 ≤ ν) {η : ℝ} (hη : 0 < η) (hM : 6 * (ν : ℝ) / η < (M : ℝ))
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ coarsePairRegion ν M η) :
    ∑ a : Fin ν, scaledEvenTuple ν p.1 a = 0 := by
  set S : ℤ := ∑ a, ∑ b, nearestEvenPiMultiple (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b)
  have hS1 : ∑ a, scaledEvenTuple ν p.1 a = S := Finset.sum_congr rfl fun a _ ↦
    (sum_nearestEvenPiMultiple_right_eq_scaledEvenTuple hν hη hM hp a).symm
  have hS2 : ∑ b, scaledEvenTuple ν p.2 b = -S := by
    rw [show -S = ∑ b, -∑ a,
      nearestEvenPiMultiple (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) by
        simp only [S, Finset.sum_neg_distrib]; rw [Finset.sum_comm]]
    exact Finset.sum_congr rfl fun b _ ↦
      (neg_sum_nearestEvenPiMultiple_left_eq_scaledEvenTuple hν hη hM hp b).symm
  have hdouble : ∑ a, ∑ b, (scaledEvenTuple ν p.1 a - scaledEvenTuple ν p.2 b) = (ν : ℤ) * S := by
    simp_rw [scaledEvenTuple_sub_eq_mul_nearestEvenPiMultiple hν hη hM hp, ← Finset.mul_sum]; rfl
  have hexpand : ∑ a, ∑ b,
      (scaledEvenTuple ν p.1 a - scaledEvenTuple ν p.2 b) = 2 * (ν : ℤ) * S := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hS1, hS2]; ring
  rw [hS1, (mul_eq_zero.mp (by linarith : (ν : ℤ) * S = 0)).resolve_left
    (Int.natCast_ne_zero.mpr (by omega))]

/-- On `coarsePairRegion ν M η`, `scaledEvenTuple ν p.2` sums to zero. -/
theorem sum_scaledEvenTuple_snd_eq_zero
    {ν M : ℕ} (hν : 3 ≤ ν) {η : ℝ} (hη : 0 < η) (hM : 6 * (ν : ℝ) / η < (M : ℝ))
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ coarsePairRegion ν M η) :
    ∑ b : Fin ν, scaledEvenTuple ν p.2 b = 0 :=
  sum_scaledEvenTuple_fst_eq_zero (p := p.swap) hν hη hM (coarsePairRegion_swap hp)
/-- On `coarsePairRegion ν M η`, `secondMomentScaledCoord ν M p.1` sums to zero. -/
theorem sum_secondMomentScaledCoord_fst_eq_zero
    {ν M : ℕ} (hν : 3 ≤ ν) {η : ℝ} (hη : 0 < η) (hM : 6 * (ν : ℝ) / η < (M : ℝ))
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ coarsePairRegion ν M η) :
    ∑ a : Fin ν, secondMomentScaledCoord ν M p.1 a = 0 := by
  simp [secondMomentScaledCoord_def, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_partDiffCoord,
    ← Int.cast_sum, sum_scaledEvenTuple_fst_eq_zero hν hη hM hp]
/-- On `coarsePairRegion ν M η`, `secondMomentScaledCoord ν M p.2` sums to zero. -/
theorem sum_secondMomentScaledCoord_snd_eq_zero
    {ν M : ℕ} (hν : 3 ≤ ν) {η : ℝ} (hη : 0 < η) (hM : 6 * (ν : ℝ) / η < (M : ℝ))
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ coarsePairRegion ν M η) :
    ∑ b : Fin ν, secondMomentScaledCoord ν M p.2 b = 0 :=
  sum_secondMomentScaledCoord_fst_eq_zero (p := p.swap) hν hη hM (coarsePairRegion_swap hp)

/-- On `coarsePairRegion ν M η`, `ξ_a(p.1) - ξ_b(p.2) = M * reducedCoord (y_a(p.1) - y_b(p.2))`. -/
theorem secondMomentScaledCoord_sub_eq_mul_reducedCoord
    {ν M : ℕ} (hν : 3 ≤ ν) {η : ℝ} (hη : 0 < η) (hM : 6 * (ν : ℝ) / η < (M : ℝ))
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ coarsePairRegion ν M η) (a b : Fin ν) :
    secondMomentScaledCoord ν M p.1 a - secondMomentScaledCoord ν M p.2 b =
      (M : ℝ) * reducedCoord (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) := by
  have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub := congrArg (Int.cast : ℤ → ℝ)
    (scaledEvenTuple_sub_eq_mul_nearestEvenPiMultiple hν hη hM hp a b)
  push_cast at hsub; simp only [secondMomentScaledCoord_def, reducedCoord_def]
  rw [show (scaledEvenTuple ν p.1 a : ℝ) = (scaledEvenTuple ν p.2 b : ℝ) +
    (ν : ℝ) * (nearestEvenPiMultiple (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) : ℝ) by
      linarith]; field_simp; ring

/-- On `coarsePairRegion`, every cross difference satisfies `|ξ_a(p.1) - ξ_b(p.2)| ≤ 3π / η`. -/
theorem abs_secondMomentScaledCoord_sub_le
    {ν M : ℕ} (hν : 3 ≤ ν) {η : ℝ} (hη : 0 < η) (hM : 6 * (ν : ℝ) / η < (M : ℝ))
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ coarsePairRegion ν M η) (a b : Fin ν) :
    |secondMomentScaledCoord ν M p.1 a - secondMomentScaledCoord ν M p.2 b| ≤ 3 * Real.pi / η := by
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  rw [secondMomentScaledCoord_sub_eq_mul_reducedCoord hν hη hM hp a b, abs_mul, abs_of_pos hM0]
  exact (mul_le_mul_of_nonneg_left (hp.2 a b) hM0.le).trans_eq (by field_simp)

/-- On `coarsePairRegion`, `uniformIccCharFun M` at `y_a - y_b` equals `(ξ_a - ξ_b) / M` value. -/
theorem uniformIccCharFun_partDiffCoord_sub_eq_secondMomentScaledCoord
    {ν M : ℕ} (hν : 3 ≤ ν) {η : ℝ} (hη : 0 < η) (hM : 6 * (ν : ℝ) / η < (M : ℝ))
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ coarsePairRegion ν M η) (a b : Fin ν) :
    uniformIccCharFun M (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) =
      uniformIccCharFun M
        ((secondMomentScaledCoord ν M p.1 a - secondMomentScaledCoord ν M p.2 b) / (M : ℝ)) := by
  rw [secondMomentScaledCoord_sub_eq_mul_reducedCoord hν hη hM hp a b,
    mul_div_cancel_left₀ _ (lt_trans (by positivity) hM).ne', uniformIccCharFun_reducedCoord]

/-- Explicit Gaussian decay constant `charFunDecayConst (2π / η) / 2` on `coarsePairRegion`. -/
noncomputable def secondMomentDecayConst (η : ℝ) : ℝ := charFunDecayConst (2 * Real.pi / η) / 2
/-- Unfolding lemma for `secondMomentDecayConst`. -/
lemma secondMomentDecayConst_def (η : ℝ) :
    secondMomentDecayConst η = charFunDecayConst (2 * Real.pi / η) / 2 := rfl
/-- `secondMomentDecayConst η` is strictly positive whenever `0 < η`. -/
theorem secondMomentDecayConst_pos {η : ℝ} (hη : 0 < η) : 0 < secondMomentDecayConst η :=
  half_pos (charFunDecayConst_pos (by positivity))

private lemma doubleSum_sub_sq_of_sum_eq_zero {ν : ℕ} {ξ ζ : Fin ν → ℝ}
    (hξ : ∑ a, ξ a = 0) (hζ : ∑ b, ζ b = 0) :
    ∑ a, ∑ b, (ξ a - ζ b) ^ 2 = (ν : ℝ) * ((∑ a, (ξ a) ^ 2) + ∑ b, (ζ b) ^ 2) := by
  simp_rw [show ∀ a b : Fin ν, (ξ a - ζ b) ^ 2 = (ξ a) ^ 2 - 2 * (ξ a * ζ b) + (ζ b) ^ 2
    from fun _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hξ, hζ]
  ring

/-- Gaussian decay bound on `coarsePairRegion ν M η` (`3 ≤ ν`, `0 < η`) for large `M`. -/
theorem norm_covKernel_le_exp_of_mem_coarsePairRegion
    {ν M : ℕ} (hν : 3 ≤ ν) {η : ℝ} (hη : 0 < η)
    (hM_cut : max 11 (⌈4 * (2 * Real.pi / η)⌉₊ + 1) ≤ M) (hM_tup : 6 * (ν : ℝ) / η < (M : ℝ))
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ coarsePairRegion ν M η) :
    ‖∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
      ∂uniformIccMeasure M‖ ≤ (ν : ℝ) ^ 2 * Real.exp (-(secondMomentDecayConst η / (ν : ℝ)) *
        ((∑ a, (secondMomentScaledCoord ν M p.1 a) ^ 2) +
          ∑ b, (secondMomentScaledCoord ν M p.2 b) ^ 2)) := by
  set b_cut : ℝ := 2 * Real.pi / η; have hb : 0 < b_cut := by positivity
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM_tup
  have hbM : b_cut ≤ (M : ℝ) := by
    have : (⌈4 * b_cut⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (le_max_right _ _).trans hM_cut
    linarith [Nat.le_ceil (4 * b_cut)]
  have h2b : 2 * b_cut = 4 * (Real.pi / η) := by simp only [b_cut]; ring
  have h3b : 3 * Real.pi / η = 3 * (Real.pi / η) := by ring
  have hcut : 3 * Real.pi / η ≤ charFunCutoff b_cut M :=
    (by linarith [div_pos Real.pi_pos hη] : 3 * Real.pi / η ≤ 2 * b_cut).trans
      (two_mul_le_charFunCutoff hb hbM)
  let ξ₁ := secondMomentScaledCoord ν M p.1; let ξ₂ := secondMomentScaledCoord ν M p.2
  have hterm : ∀ a b, ‖uniformIccCharFun M (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b)‖ ≤
      1 - secondMomentDecayConst η * (ξ₁ a - ξ₂ b) ^ 2 := fun a b ↦ by
    set d := ξ₁ a - ξ₂ b
    rw [uniformIccCharFun_partDiffCoord_sub_eq_secondMomentScaledCoord hν hη hM_tup hp a b]
    have hd_le : |d / (M : ℝ)| ≤ charFunCutoff b_cut M / (M : ℝ) := by
      rw [abs_div, abs_of_pos hM0]
      exact div_le_div_of_nonneg_right
        ((abs_secondMomentScaledCoord_sub_le hν hη hM_tup hp a b).trans hcut) hM0.le
    have hsq := norm_uniformIccCharFun_sq_le_of_ge hb hM_cut hd_le
    rw [mul_div_cancel₀ _ hM0.ne'] at hsq
    have hnn : 0 ≤ 1 - charFunDecayConst b_cut * d ^ 2 := (sq_nonneg _).trans hsq
    have hrhs_nn : 0 ≤ 1 - secondMomentDecayConst η * d ^ 2 := by
      rw [secondMomentDecayConst_def]
      linarith [mul_nonneg (charFunDecayConst_pos hb).le (sq_nonneg d)]
    have hsq2 : ‖uniformIccCharFun M (d / (M : ℝ))‖ ^ 2 ≤
        (1 - secondMomentDecayConst η * d ^ 2) ^ 2 := by
      rw [secondMomentDecayConst_def]; refine hsq.trans ?_
      change 1 - charFunDecayConst b_cut * d ^ 2 ≤ (1 - charFunDecayConst b_cut / 2 * d ^ 2) ^ 2
      nlinarith [sq_nonneg (charFunDecayConst b_cut * d ^ 2)]
    nlinarith [norm_nonneg (uniformIccCharFun M (d / (M : ℝ)))]
  refine (norm_covKernel_le_doubleSum ν M p.1 p.2).trans ?_; rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b).trans ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [doubleSum_sub_sq_of_sum_eq_zero (sum_secondMomentScaledCoord_fst_eq_zero hν hη hM_tup hp)
    (sum_secondMomentScaledCoord_snd_eq_zero hν hη hM_tup hp)]
  set S := (∑ a, (ξ₁ a) ^ 2) + ∑ b, (ξ₂ b) ^ 2
  have : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (ν : ℝ) * (ν : ℝ) - secondMomentDecayConst η * ((ν : ℝ) * S) =
    (ν : ℝ) ^ 2 * (1 - (secondMomentDecayConst η / (ν : ℝ)) * S) by field_simp]
  exact mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp (-(secondMomentDecayConst η / (ν : ℝ)) * S)]) (sq_nonneg _)

/-- Finite box of all even zero-sum integer tuples `k : Fin ν → ℤ` in `[-2ν^2, 2ν^2]^ν`. -/
noncomputable def evenZeroSumBox2 (ν : ℕ) : Finset (Fin ν → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin ν ↦ Finset.Icc (-2 * (ν : ℤ) ^ 2) (2 * (ν : ℤ) ^ 2)).filter
    fun k ↦ (∀ a, Even (k a)) ∧ ∑ a, k a = 0
/-- Unfolding lemma for `evenZeroSumBox2`. -/
lemma evenZeroSumBox2_def (ν : ℕ) : evenZeroSumBox2 ν = by
    classical
    exact (Fintype.piFinset fun _ : Fin ν ↦ Finset.Icc (-2 * (ν : ℤ) ^ 2) (2 * (ν : ℤ) ^ 2)).filter
      fun k ↦ (∀ a, Even (k a)) ∧ ∑ a, k a = 0 := rfl
/-- Membership characterization for `evenZeroSumBox2`. -/
@[simp, grind =]
theorem mem_evenZeroSumBox2_iff {ν : ℕ} {k : Fin ν → ℤ} :
    k ∈ evenZeroSumBox2 ν ↔ (∀ a, |k a| ≤ 2 * (ν : ℤ) ^ 2) ∧ (∀ a, Even (k a)) ∧ ∑ a, k a = 0 := by
  classical
  rw [evenZeroSumBox2_def, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, abs_le, neg_mul]

/-- Central union of thin cylinder products carrying the dominant second-moment contribution. -/
noncomputable def secondMomentCentralSet (ν n M : ℕ) : Set ((Fin ν → ℝ) × (Fin ν → ℝ)) :=
  ⋃ k ∈ evenZeroSumBox2 ν,
    ⋃ κ ∈ (evenZeroSumBox2 ν).filter (fun κ ↦ ∀ a b : Fin ν, (2 * (ν : ℤ)) ∣ (k a - κ b)),
      {x ∈ fourierCube ν | ∑ a, (partDiffCoord ν x a - (Real.pi / (ν : ℝ)) * (k a : ℝ)) ^ 2 ≤
        (Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ))) ^ 2} ×ˢ
      {x' ∈ fourierCube ν | ∑ b, (partDiffCoord ν x' b - (Real.pi / (ν : ℝ)) * (κ b : ℝ)) ^ 2 ≤
        (Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ))) ^ 2}
/-- Unfolding lemma for `secondMomentCentralSet`. -/
lemma secondMomentCentralSet_def (ν n M : ℕ) : secondMomentCentralSet ν n M =
    ⋃ k ∈ evenZeroSumBox2 ν,
      ⋃ κ ∈ (evenZeroSumBox2 ν).filter (fun κ ↦ ∀ a b : Fin ν, (2 * (ν : ℤ)) ∣ (k a - κ b)),
        {x ∈ fourierCube ν | ∑ a, (partDiffCoord ν x a - (Real.pi / (ν : ℝ)) * (k a : ℝ)) ^ 2 ≤
          (Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ))) ^ 2} ×ˢ
        {x' ∈ fourierCube ν | ∑ b, (partDiffCoord ν x' b - (Real.pi / (ν : ℝ)) * (κ b : ℝ)) ^ 2 ≤
          (Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ))) ^ 2} := rfl
/-- `secondMomentCentralSet ν n M` lies inside `fourierCube ν ×ˢ fourierCube ν`. -/
theorem secondMomentCentralSet_subset (ν n M : ℕ) :
    secondMomentCentralSet ν n M ⊆ fourierCube ν ×ˢ fourierCube ν :=
  Set.iUnion₂_subset fun _ _ ↦ Set.iUnion₂_subset fun _ _ ↦
    Set.prod_mono (fun _ hx ↦ hx.1) (fun _ hx' ↦ hx'.1)
/-- `secondMomentCentralSet ν n M` is Borel measurable. -/
theorem measurableSet_secondMomentCentralSet (ν n M : ℕ) :
    MeasurableSet (secondMomentCentralSet ν n M) := by
  have hcyl : ∀ k : Fin ν → ℤ, MeasurableSet {x ∈ fourierCube ν |
      ∑ a, (partDiffCoord ν x a - (Real.pi / (ν : ℝ)) * (k a : ℝ)) ^ 2 ≤
        (Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ))) ^ 2} := fun _ ↦
    (measurableSet_fourierCube ν).inter <| (isClosed_le
      (continuous_finsetSum _ fun a _ ↦ ((continuous_partDiffCoord ν a).sub continuous_const).pow 2)
      continuous_const).measurableSet
  exact (evenZeroSumBox2 ν).measurableSet_biUnion fun k _ ↦
    ((evenZeroSumBox2 ν).filter _).measurableSet_biUnion fun κ _ ↦ (hcyl k).prod (hcyl κ)

/-- Outside `secondMomentCentralSet ν n M` inside `coarsePairRegion ν M η`, at least one squared
rescaled norm exceeds `(log n)^2 / n`. -/
theorem lt_max_sum_sq_secondMomentScaledCoord_of_not_mem_secondMomentCentralSet
    {ν n M : ℕ} (hν : 3 ≤ ν) (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) (hM : 6 * (ν : ℝ) / η < (M : ℝ))
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ coarsePairRegion ν M η)
    (hp_not : p ∉ secondMomentCentralSet ν n M) :
    (Real.log (n : ℝ)) ^ 2 / (n : ℝ) <
      max (∑ a, (secondMomentScaledCoord ν M p.1 a) ^ 2)
        (∑ b, (secondMomentScaledCoord ν M p.2 b) ^ 2) := by
  by_contra hle; push Not at hle; obtain ⟨hle1, hle2⟩ := max_le_iff.mp hle
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk1 : scaledEvenTuple ν p.1 ∈ evenZeroSumBox2 ν :=
    mem_evenZeroSumBox2_iff.mpr ⟨abs_scaledEvenTuple_le (by omega) hp.1.1,
      even_scaledEvenTuple ν p.1, sum_scaledEvenTuple_fst_eq_zero hν hη hM hp⟩
  have hk2 : scaledEvenTuple ν p.2 ∈ (evenZeroSumBox2 ν).filter
      (fun κ ↦ ∀ a b, (2 * (ν : ℤ)) ∣ (scaledEvenTuple ν p.1 a - κ b)) :=
    Finset.mem_filter.mpr ⟨mem_evenZeroSumBox2_iff.mpr ⟨abs_scaledEvenTuple_le (by omega) hp.1.2,
      even_scaledEvenTuple ν p.2, sum_scaledEvenTuple_snd_eq_zero hν hη hM hp⟩,
      two_mul_dvd_scaledEvenTuple_sub hν hη hM hp⟩
  have hrad : ∀ x, ∑ a, (secondMomentScaledCoord ν M x a) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) →
      ∑ a, (partDiffCoord ν x a - (Real.pi / (ν : ℝ)) * (scaledEvenTuple ν x a : ℝ)) ^ 2 ≤
        (Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ))) ^ 2 := fun x hx ↦ by
    have hsum : ∑ a, (partDiffCoord ν x a - (Real.pi / (ν : ℝ)) * (scaledEvenTuple ν x a : ℝ)) ^ 2 =
        (∑ a, (secondMomentScaledCoord ν M x a) ^ 2) / (M : ℝ) ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [secondMomentScaledCoord_def, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hM0.ne')]
    rw [hsum, div_pow, mul_pow, Real.sq_sqrt hn0.le, ← div_div]
    exact (div_le_div_of_nonneg_right hx (sq_nonneg _)).trans_eq (by ring)
  exact hp_not <| secondMomentCentralSet_def ν n M ▸
    Set.mem_biUnion hk1 (Set.mem_biUnion hk2 ⟨⟨hp.1.1, hrad p.1 hle1⟩, ⟨hp.1.2, hrad p.2 hle2⟩⟩)

private noncomputable def secondMomentShear (ν M : ℕ) (μ : Fin ν) :
    (Fin ν → ℝ) →ₗ[ℝ] (Fin ν → ℝ) :=
  Matrix.toLin' (Matrix.diagonal (fun i ↦ if i = μ then 1 else (M : ℝ) * (ν : ℝ)) -
    Matrix.vecMulVec (fun i ↦ if i = μ then 0 else (M : ℝ)) (fun _ ↦ 1))
private lemma secondMomentShear_apply (ν M : ℕ) (μ : Fin ν) (x : Fin ν → ℝ) (i : Fin ν) :
    secondMomentShear ν M μ x i = if i = μ then x μ else (M : ℝ) * partDiffCoord ν x i := by
  change (Matrix.diagonal (fun j ↦ if j = μ then 1 else (M : ℝ) * (ν : ℝ)) -
    Matrix.vecMulVec (fun j ↦ if j = μ then 0 else (M : ℝ)) (fun _ ↦ 1)).mulVec x i = _
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, mul_one, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs with hi
  · subst hi; simp
  · rw [partDiffCoord_def, ← Finset.mul_sum]; ring
private lemma det_secondMomentShear {ν M : ℕ} (hν : 2 ≤ ν) (μ : Fin ν) :
    LinearMap.det (secondMomentShear ν M μ) = (M : ℝ) ^ (ν - 1) * (ν : ℝ) ^ (ν - 2) := by
  rw [secondMomentShear, LinearMap.det_toLin', Matrix.det_diagonal_sub_vecMulVec]
  have hpr : ∀ s : Finset (Fin ν), μ ∈ s →
      (∏ j ∈ s, if j = μ then (1 : ℝ) else (M : ℝ) * (ν : ℝ)) =
        ((M : ℝ) * (ν : ℝ)) ^ (s.card - 1) := fun s hμ ↦ by
    rw [← Finset.mul_prod_erase s _ hμ]; simp only [↓reduceIte, one_mul]
    rw [Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1, Finset.prod_const,
      Finset.card_erase_of_mem hμ]
  rw [hpr Finset.univ (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
  simp only [↓reduceIte, zero_mul, zero_add]
  have hterm : ∀ i ∈ Finset.univ.erase μ, (if i = μ then (0 : ℝ) else (M : ℝ)) * 1 *
      (∏ j ∈ Finset.univ.erase i, if j = μ then (1 : ℝ) else (M : ℝ) * (ν : ℝ)) =
        (M : ℝ) * ((M : ℝ) * (ν : ℝ)) ^ (ν - 2) := fun i hi ↦ by
    have hi_ne := (Finset.mem_erase.mp hi).1
    rw [ite_eq_right hi_ne, mul_one, hpr _ (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ μ⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      show ν - 1 - 1 = ν - 2 by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show ν - 1 = (ν - 2) + 1 by omega, pow_succ,
    Nat.cast_add, Nat.cast_sub hν]; push_cast; ring

private lemma integrableOn_exp_sum_sq_secondMomentScaledCoord (ν M : ℕ) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x ↦ Real.exp (-α * ∑ a, (secondMomentScaledCoord ν M x a) ^ 2))
      (fourierCube ν) volume := by
  have hfin : volume (fourierCube ν) < ⊤ := by rw [volume_fourierCube]; exact ENNReal.ofReal_lt_top
  refine Measure.integrableOn_of_bounded (M := 1) hfin.ne
    (Real.continuous_exp.measurable.comp <| measurable_const.mul <| Finset.measurable_sum _
      fun a _ ↦ (measurable_secondMomentScaledCoord ν M a).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma setIntegral_exp_sum_sq_secondMomentScaledCoord_le
    {ν M : ℕ} (hν : 2 ≤ ν) (hM : 1 ≤ M) {α : ℝ} (hα : 0 < α) :
    ∫ x in fourierCube ν, Real.exp (-α * ∑ a, (secondMomentScaledCoord ν M x a) ^ 2) ≤
      (((4 * ν ^ 2 + 1 : ℕ) ^ ν : ℝ) * (Real.exp (Real.pi ^ 2) * Real.sqrt Real.pi) /
        ((M : ℝ) ^ (ν - 1) * (ν : ℝ) ^ (ν - 2))) * (Real.sqrt (Real.pi / α)) ^ (ν - 1) := by
  classical
  let B : Finset (Fin ν → ℤ) := Fintype.piFinset fun _ ↦
    Finset.Icc (-2 * (ν : ℤ) ^ 2) (2 * (ν : ℤ) ^ 2)
  have hB_card : (B.card : ℝ) = ((4 * ν ^ 2 + 1 : ℕ) ^ ν : ℝ) := by
    exact_mod_cast (by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc, show 2 * (ν : ℤ) ^ 2 + 1 - -2 * (ν : ℤ) ^ 2 = ((4 * ν ^ 2 + 1 : ℕ) : ℤ) by
          push_cast; ring, Int.toNat_natCast] : B.card = (4 * ν ^ 2 + 1) ^ ν)
  let ξ : (Fin ν → ℤ) → (Fin ν → ℝ) → Fin ν → ℝ := fun k x a ↦
    (M : ℝ) * (partDiffCoord ν x a - (Real.pi / (ν : ℝ)) * (k a : ℝ))
  let F : (Fin ν → ℤ) → (Fin ν → ℝ) → ℝ := fun k x ↦ Real.exp (-α * ∑ a, (ξ k x a) ^ 2)
  have hint_F : ∀ k, IntegrableOn (F k) (fourierCube ν) volume := fun _ ↦
    integrableOn_fourierCube_of_continuous <| Real.continuous_exp.comp <| continuous_const.mul <|
      continuous_finsetSum _ fun a _ ↦
        (continuous_const.mul ((continuous_partDiffCoord ν a).sub continuous_const)).pow 2
  have hsum_le : ∫ x in fourierCube ν,
      Real.exp (-α * ∑ a, (secondMomentScaledCoord ν M x a) ^ 2) ≤
        ∑ k ∈ B, ∫ x in fourierCube ν, F k x := by
    rw [← integral_finsetSum B fun k _ ↦ hint_F k]
    refine setIntegral_mono_on (integrableOn_exp_sum_sq_secondMomentScaledCoord ν M hα)
      (integrable_finsetSum B fun k _ ↦ hint_F k) (measurableSet_fourierCube ν) fun x hx ↦ ?_
    have hk_mem : scaledEvenTuple ν x ∈ B := Fintype.mem_piFinset.mpr fun a ↦ by
      obtain ⟨hlo, hhi⟩ := abs_le.mp (abs_scaledEvenTuple_le (by omega) hx a)
      exact Finset.mem_Icc.mpr ⟨by linarith, hhi⟩
    simpa only [F, ξ, secondMomentScaledCoord_def] using
      Finset.single_le_sum (f := fun k ↦ F k x) (fun _ _ ↦ (Real.exp_pos _).le) hk_mem
  let μ₀ : Fin ν := ⟨0, by omega⟩; let L := secondMomentShear ν M μ₀
  have hd_pos : 0 < LinearMap.det L := by
    rw [det_secondMomentShear hν μ₀]
    have := Nat.cast_pos (α := ℝ).mpr hM; have : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
    positivity
  have hmap_L : Measure.map L volume = ENNReal.ofReal ((LinearMap.det L)⁻¹) • volume := by
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hd_pos.ne', abs_of_pos (inv_pos.mpr hd_pos)]
  let β : Fin ν → ℝ := fun a ↦ if a = μ₀ then 1 else α
  have hβ : ∀ a, 0 < β a := fun a ↦ by dsimp only [β]; split_ifs <;> positivity
  have hsingle : ∀ k ∈ B, ∫ x in fourierCube ν, F k x ≤
      ((Real.exp (Real.pi ^ 2) * Real.sqrt Real.pi) /
        ((M : ℝ) ^ (ν - 1) * (ν : ℝ) ^ (ν - 2))) * (Real.sqrt (Real.pi / α)) ^ (ν - 1) :=
    fun k _ ↦ by
      let c : Fin ν → ℝ := fun a ↦
        if a = μ₀ then 0 else (M : ℝ) * ((Real.pi / (ν : ℝ)) * (k a : ℝ))
      let g : (Fin ν → ℝ) → ℝ := fun z ↦ ∏ a, Real.exp (-β a * (z a - c a) ^ 2)
      have hg_map : Integrable g (Measure.map L volume) := hmap_L ▸ (Integrable.fintype_prod
        fun a ↦ (integrable_exp_neg_mul_sq (hβ a)).comp_sub_right (c a)).smul_measure
        ENNReal.ofReal_ne_top
      have hgL_int : Integrable (g ∘ L) volume := (integrable_map_measure
        hg_map.aestronglyMeasurable L.continuous_of_finiteDimensional.aemeasurable).mp hg_map
      have hFk_le : ∀ x ∈ fourierCube ν, F k x ≤ Real.exp (Real.pi ^ 2) * g (L x) := fun x hx ↦ by
        dsimp only [F, g]; rw [← Real.exp_sum, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ₀), mul_add,
          ← Finset.add_sum_erase Finset.univ (fun a ↦ -β a * (L x a - c a) ^ 2)
            (Finset.mem_univ μ₀)]
        obtain ⟨hx1, hx2⟩ := mem_fourierCube_iff.mp hx μ₀
        have hx_sq : (x μ₀) ^ 2 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_pos]
        have h0 : -β μ₀ * (L x μ₀ - c μ₀) ^ 2 = -(x μ₀) ^ 2 := by
          simp [β, c, L, secondMomentShear_apply]
        have her : ∑ a ∈ Finset.univ.erase μ₀, -β a * (L x a - c a) ^ 2 =
            -α * ∑ a ∈ Finset.univ.erase μ₀, (ξ k x a) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
          simp only [β, c, ξ, ite_eq_right (Finset.mem_erase.mp ha).1, L, secondMomentShear_apply]
          ring
        rw [h0, her]; linarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
          (sq_nonneg (ξ k x μ₀))]
      have hstep1 : ∫ x in fourierCube ν, F k x ≤ Real.exp (Real.pi ^ 2) * ∫ x, g (L x) :=
        ((setIntegral_mono_on (hint_F k) (hgL_int.const_mul _).integrableOn
          (measurableSet_fourierCube ν) hFk_le).trans
          (setIntegral_le_integral (hgL_int.const_mul _) (Eventually.of_forall fun _ ↦
            mul_nonneg (Real.exp_pos _).le
              (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)))).trans_eq
          (integral_const_mul _ _)
      have hstep2 : ∫ x, g (L x) = (LinearMap.det L)⁻¹ * ∫ z, g z := by
        have hm := (integral_map L.continuous_of_finiteDimensional.aemeasurable
          hg_map.aestronglyMeasurable).symm
        rwa [hmap_L, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hd_pos.le),
          smul_eq_mul] at hm
      have hstep3 : ∫ z, g z = Real.sqrt Real.pi * (Real.sqrt (Real.pi / α)) ^ (ν - 1) := by
        change ∫ z : Fin ν → ℝ, ∏ a, Real.exp (-β a * (z a - c a) ^ 2) = _
        rw [integral_fintype_prod_volume_eq_prod (f := fun a u ↦ Real.exp (-β a * (u - c a) ^ 2))]
        simp_rw [show ∀ a, ∫ u : ℝ, Real.exp (-β a * (u - c a) ^ 2) =
          Real.sqrt (Real.pi / β a) from fun a ↦ by
            rw [integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-β a * u ^ 2)) (c a)]
            exact integral_gaussian (β a)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ₀)]
        simp only [β, ↓reduceIte, div_one]
        rw [Finset.prod_congr (g := fun _ ↦ Real.sqrt (Real.pi / α)) rfl
            fun a ha ↦ by simp only [ite_eq_right (Finset.mem_erase.mp ha).1],
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ μ₀), Finset.card_univ,
          Fintype.card_fin]
      exact hstep1.trans_eq (by rw [hstep2, hstep3, det_secondMomentShear hν μ₀]; ring)
  exact hsum_le.trans ((Finset.sum_le_sum hsingle).trans_eq <| by
    rw [Finset.sum_const, nsmul_eq_mul, hB_card]; ring)

/-- Non-asymptotic Gaussian tail bound on `coarsePairRegion \ secondMomentCentralSet`. -/
theorem exists_setIntegral_coarsePairRegion_sdiff_secondMomentCentralSet_le
    {ν : ℕ} (hν : 3 ≤ ν) {η : ℝ} (hη : 0 < η) :
    ∃ (M₀ : ℕ) (C : ℝ), 1 ≤ M₀ ∧ 0 < C ∧ ∀ M ≥ M₀, ∀ n ≥ 1,
      ∫ p in coarsePairRegion ν M η \ secondMomentCentralSet ν n M,
        ‖∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
          ∂uniformIccMeasure M‖ ^ n ≤
        C * (((ν : ℝ) ^ (2 * n) / (M : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ (ν - 1)) *
          Real.exp (-secondMomentDecayConst η * (Real.log (n : ℝ)) ^ 2 / (2 * (ν : ℝ))) := by
  let M₀ : ℕ := max (max 11 (⌈4 * (2 * Real.pi / η)⌉₊ + 1)) (⌊6 * (ν : ℝ) / η⌋₊ + 1)
  have hM₀1 : 1 ≤ M₀ := le_trans (by decide : 1 ≤ 11) ((le_max_left _ _).trans (le_max_left _ _))
  set lam := secondMomentDecayConst η; have hlam_pos : 0 < lam := secondMomentDecayConst_pos hη
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  let K : ℝ := (((4 * ν ^ 2 + 1 : ℕ) ^ ν : ℝ) * (Real.exp (Real.pi ^ 2) * Real.sqrt Real.pi) /
    (ν : ℝ) ^ (ν - 2)) ^ 2 * (2 * Real.pi * (ν : ℝ) / lam) ^ (ν - 1)
  refine ⟨M₀, K, hM₀1, by positivity, fun M hM n hn ↦ ?_⟩
  have hM_cut : max 11 (⌈4 * (2 * Real.pi / η)⌉₊ + 1) ≤ M := (le_max_left _ _).trans hM
  have hM_tup : 6 * (ν : ℝ) / η < (M : ℝ) :=
    (by simpa using Nat.lt_floor_add_one (6 * (ν : ℝ) / η) :
      6 * (ν : ℝ) / η < (⌊6 * (ν : ℝ) / η⌋₊ + 1 : ℝ)).trans_le
      (by exact_mod_cast (le_max_right _ _).trans hM)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set α : ℝ := lam * (n : ℝ) / (2 * (ν : ℝ)); have hα_pos : 0 < α := by positivity
  set T := coarsePairRegion ν M η \ secondMomentCentralSet ν n M
  have hT_sub : T ⊆ fourierCube ν ×ˢ fourierCube ν :=
    Set.sdiff_subset.trans (coarsePairRegion_subset ν M η)
  let h1d : (Fin ν → ℝ) → ℝ := fun x ↦
    Real.exp (-α * ∑ a, (secondMomentScaledCoord ν M x a) ^ 2)
  have hh1d_int := integrableOn_exp_sum_sq_secondMomentScaledCoord ν M hα_pos
  let g_prod : (Fin ν → ℝ) × (Fin ν → ℝ) → ℝ := fun p ↦ h1d p.1 * h1d p.2
  have hg_prod_int : IntegrableOn g_prod (fourierCube ν ×ˢ fourierCube ν) volume := by
    change Integrable g_prod ((volume.prod volume).restrict (fourierCube ν ×ˢ fourierCube ν))
    rw [← Measure.prod_restrict]; exact hh1d_int.mul_prod hh1d_int
  set pref : ℝ := (ν : ℝ) ^ (2 * n) * Real.exp (-lam * (Real.log (n : ℝ)) ^ 2 / (2 * (ν : ℝ)))
  have hpt : ∀ p ∈ T, ‖∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
      ∂uniformIccMeasure M‖ ^ n ≤ pref * g_prod p := fun p hp ↦ by
    refine ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_covKernel_le_exp_of_mem_coarsePairRegion hν hη hM_cut hM_tup hp.1) n).trans_eq
      (by rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul])).trans ?_
    set S₁ := ∑ a, (secondMomentScaledCoord ν M p.1 a) ^ 2
    set S₂ := ∑ b, (secondMomentScaledCoord ν M p.2 b) ^ 2
    have hmax := lt_max_sum_sq_secondMomentScaledCoord_of_not_mem_secondMomentCentralSet
      hν hn hη hM_tup hp.1 hp.2
    have hS_ge : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ S₁ + S₂ := by
      have : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rcases max_choice S₁ S₂ with hm | hm <;> linarith
    have hexp_tail : Real.exp (-α * (S₁ + S₂)) ≤
        Real.exp (-lam * (Real.log (n : ℝ)) ^ 2 / (2 * (ν : ℝ))) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonpos_left hS_ge (neg_nonpos.mpr hα_pos.le)).trans_eq
        (by simp only [α]; field_simp))
    rw [show Real.exp ((n : ℝ) * (-(lam / (ν : ℝ)) * (S₁ + S₂))) =
        Real.exp (-α * (S₁ + S₂)) * g_prod p by
          simp only [g_prod, h1d, ← Real.exp_add, α]; congr 1; field_simp; ring,
      show (ν : ℝ) ^ (2 * n) * (Real.exp (-α * (S₁ + S₂)) * g_prod p) =
        ((ν : ℝ) ^ (2 * n) * Real.exp (-α * (S₁ + S₂))) * g_prod p by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_tail (by positivity))
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hm1 := setIntegral_mono_on ((integrableOn_covKernel_pow ν n M).mono_set hT_sub)
    ((hg_prod_int.mono_set hT_sub).const_mul pref)
    ((measurableSet_coarsePairRegion ν M η).diff (measurableSet_secondMomentCentralSet ν n M)) hpt
  rw [integral_const_mul] at hm1
  have hint1 := hm1.trans <| mul_le_mul_of_nonneg_left (setIntegral_mono_set hg_prod_int
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (Eventually.of_forall hT_sub)) (by positivity)
  have hprod_eq : ∫ p in fourierCube ν ×ˢ fourierCube ν, g_prod p =
      (∫ x in fourierCube ν, h1d x) ^ 2 := by rw [sq, ← MeasureTheory.setIntegral_prod_mul]; rfl
  have hsq_bound := pow_le_pow_left₀
    (setIntegral_nonneg (measurableSet_fourierCube ν) fun _ _ ↦ (Real.exp_pos _).le)
    (setIntegral_exp_sum_sq_secondMomentScaledCoord_le (by omega) (le_trans hM₀1 hM) hα_pos) 2
  refine hint1.trans
    ((mul_le_mul_of_nonneg_left (hprod_eq ▸ hsq_bound) (by positivity)).trans_eq ?_)
  have hsqrt_sq : ((Real.sqrt (Real.pi / α)) ^ (ν - 1)) ^ 2 =
      (2 * Real.pi * (ν : ℝ) / lam) ^ (ν - 1) / (n : ℝ) ^ (ν - 1) := by
    rw [← pow_mul, mul_comm (ν - 1) 2, pow_mul, Real.sq_sqrt (by positivity),
      show Real.pi / α = (2 * Real.pi * (ν : ℝ) / lam) / (n : ℝ) by simp only [α]; field_simp,
      div_pow]
  have hM_sq : ((M : ℝ) ^ (ν - 1)) ^ 2 = (M : ℝ) ^ (2 * (ν - 1)) := by rw [← pow_mul, mul_comm]
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM_tup
  simp only [K, pref, mul_pow, div_pow, hsqrt_sq, hM_sq]; field_simp

private lemma tendsto_setIntegral_sdiff_secondMomentCentralSet_div_of_eventually_lt
    {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {κ' : ℝ}
    (hκ' : secondMomentThreshold ν < κ')
    (hev : ∀ᶠ n : ℕ in atTop, κ' < (n : ℝ) / Real.log (M n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (∫ p in (fourierCube ν ×ˢ fourierCube ν) \ secondMomentCentralSet ν n (M n),
        ‖∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
          ∂uniformIccMeasure (M n)‖ ^ n) /
        (((ν : ℝ) ^ (2 * n) / (M n : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1)))
      atTop (𝓝 0) := by
  have hν3 : (3 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by linarith
  have hlog_pos := log_inv_one_sub_two_inv_sq_pos hν
  have hκ'_pos : 0 < κ' := lt_trans
    (by rw [secondMomentThreshold_def]; exact div_pos (by linarith) hlog_pos) hκ'
  let q₀ : ℝ := 1 - 2 * ((ν : ℝ) ^ 2)⁻¹
  have hq₀_pos : 0 < q₀ := by
    dsimp only [q₀]
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 9) (by nlinarith : (9 : ℝ) ≤ ν ^ 2)]
  have hdiv_lt : 2 * ((ν : ℝ) - 1) / κ' < Real.log (q₀⁻¹) := by
    rw [div_lt_iff₀ hκ'_pos]
    linarith [(div_lt_iff₀ hlog_pos).mp (by simpa only [secondMomentThreshold_def, q₀] using hκ')]
  have hq₀_lt_exp : q₀ < Real.exp (-(2 * ((ν : ℝ) - 1) / κ')) := by
    have h := Real.exp_lt_exp.mpr (neg_lt_neg hdiv_lt)
    rwa [Real.log_inv, neg_neg, Real.exp_log hq₀_pos] at h
  let q : ℝ := (q₀ + Real.exp (-(2 * ((ν : ℝ) - 1) / κ'))) / 2
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  let η : ℝ := 1 - (1 - q) * (ν : ℝ) ^ 2 / 2
  have hη0 : 0 < η := by
    have h1q : 1 - q < 2 * ((ν : ℝ) ^ 2)⁻¹ := by dsimp only [q₀, q] at *; linarith
    have hmul := mul_lt_mul_of_pos_right h1q (by positivity : (0 : ℝ) < (ν : ℝ) ^ 2 / 2)
    have h2 : 2 * ((ν : ℝ) ^ 2)⁻¹ * ((ν : ℝ) ^ 2 / 2) = 1 := by field_simp
    dsimp only [η]; linarith
  have hq_eq : 1 - 2 * ((ν : ℝ) ^ 2)⁻¹ * (1 - η) = q := by dsimp only [η]; field_simp; ring
  set δ : ℝ := -Real.log q - 2 * ((ν : ℝ) - 1) / κ'
  have hlog_q : Real.log q < -(2 * ((ν : ℝ) - 1) / κ') := by
    simpa using Real.log_lt_log hq_pos
      (by dsimp only [q]; linarith : q < Real.exp (-(2 * ((ν : ℝ) - 1) / κ')))
  have hδ_pos : 0 < δ := by linarith
  obtain ⟨M₀, C_tail, _, _, htail_bound⟩ :=
    exists_setIntegral_coarsePairRegion_sdiff_secondMomentCentralSet_le hν hη0
  let u₁ : ℕ → ℝ := fun n ↦ ((2 * Real.pi) ^ (2 * ν) / δ ^ (ν - 1)) *
    ((δ * (n : ℝ)) ^ (ν - 1) * Real.exp (-(δ * (n : ℝ))))
  let u₂ : ℕ → ℝ := fun n ↦
    C_tail * Real.exp (-((secondMomentDecayConst η / (2 * (ν : ℝ))) * (Real.log (n : ℝ)) ^ 2))
  have hu₁_lim : Tendsto u₁ atTop (𝓝 0) := by
    simpa only [u₁, Function.comp_def, mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (ν - 1)).comp
        (Tendsto.const_mul_atTop hδ_pos tendsto_natCast_atTop_atTop)).const_mul
        ((2 * Real.pi) ^ (2 * ν) / δ ^ (ν - 1))
  have hu₂_lim : Tendsto u₂ atTop (𝓝 0) := by
    simpa only [u₂, Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop
        (div_pos (secondMomentDecayConst_pos hη0) (by positivity))
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))).const_mul C_tail
  refine squeeze_zero' ?_ ?_ (by simpa using hu₁_lim.add hu₂_lim)
  · filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1] with n hn1 hMn1
    have hmeas := ((measurableSet_fourierCube ν).prod (measurableSet_fourierCube ν)).diff
      (measurableSet_secondMomentCentralSet ν n (M n))
    have := Nat.cast_pos (α := ℝ).mpr hn1; have := Nat.cast_pos (α := ℝ).mpr hMn1
    exact div_nonneg (setIntegral_nonneg hmeas fun _ _ ↦ pow_nonneg (norm_nonneg _) n)
      (by positivity)
  · filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop (max 2 M₀), hev]
      with n hn1 hMn hκn
    have hMn_gt1 : (1 : ℝ) < (M n : ℝ) := by
      linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr ((le_max_left _ _).trans hMn)]
    have hMn_pos : (0 : ℝ) < (M n : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hrpow_eq : (n : ℝ) ^ ((ν : ℝ) - 1) = (n : ℝ) ^ (ν - 1) := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ ν), Real.rpow_natCast]
    set scale : ℝ := ((ν : ℝ) ^ (2 * n) / (M n : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1)
    have hscale_pos : 0 < scale := by positivity
    let f_cov : (Fin ν → ℝ) × (Fin ν → ℝ) → ℝ := fun p ↦
      ‖∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
        ∂uniformIccMeasure (M n)‖ ^ n
    have hf_int := integrableOn_covKernel_pow ν n (M n)
    set A₁ := (fourierCube ν ×ˢ fourierCube ν) \ coarsePairRegion ν (M n) η
    set A₂ := coarsePairRegion ν (M n) η \ secondMomentCentralSet ν n (M n)
    have hsub_u : A₁ ∪ A₂ ⊆ fourierCube ν ×ˢ fourierCube ν :=
      Set.union_subset Set.sdiff_subset (Set.sdiff_subset.trans (coarsePairRegion_subset _ _ _))
    have hsplit : ∫ p in (fourierCube ν ×ˢ fourierCube ν) \ secondMomentCentralSet ν n (M n),
        f_cov p ≤ (∫ p in A₁, f_cov p) + ∫ p in A₂, f_cov p :=
      (setIntegral_mono_set (hf_int.mono_set hsub_u)
        (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) n)
        (Eventually.of_forall fun p hp ↦ by
          by_cases hp_c : p ∈ coarsePairRegion ν (M n) η
          exacts [Or.inr ⟨hp_c, hp.2⟩, Or.inl ⟨hp.1, hp_c⟩])).trans_eq
        (setIntegral_union (Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦ hp₁.2 hp₂.1)
          ((measurableSet_coarsePairRegion ν (M n) η).diff
            (measurableSet_secondMomentCentralSet ν n (M n)))
          (hf_int.mono_set Set.sdiff_subset)
          (hf_int.mono_set (Set.sdiff_subset.trans (coarsePairRegion_subset _ _ _))))
    have hI₁ : (∫ p in A₁, f_cov p) / scale ≤ u₁ n := by
      have hraw := setIntegral_not_mem_coarsePairRegion_le (n := n) (by omega : 2 ≤ ν)
        (le_trans (by decide : 1 ≤ 2) ((le_max_left _ _).trans hMn)) hη0
      rw [hq_eq] at hraw
      have hA₁_le : ∫ p in A₁, f_cov p ≤ (2 * Real.pi) ^ (2 * ν) * ((ν : ℝ) ^ (2 * n) * q ^ n) := by
        have hm := mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ (2 * Real.pi) ^ (2 * ν))
        rwa [mul_inv_cancel_left₀ (by positivity)] at hm
      have hdiv_eq : ((2 * Real.pi) ^ (2 * ν) * ((ν : ℝ) ^ (2 * n) * q ^ n)) / scale =
          (2 * Real.pi) ^ (2 * ν) *
            ((n : ℝ) ^ (ν - 1) * (q ^ n * (M n : ℝ) ^ (2 * (ν - 1)))) := by
        simp only [scale, hrpow_eq]; field_simp
      have hlogM : Real.log (M n : ℝ) < (n : ℝ) / κ' := by
        rw [lt_div_iff₀ hκ'_pos]; linarith [(lt_div_iff₀ (Real.log_pos hMn_gt1)).mp hκn]
      have hqM : q ^ n * (M n : ℝ) ^ (2 * (ν - 1)) ≤ Real.exp (-(δ * (n : ℝ))) := by
        rw [show q ^ n = Real.exp ((n : ℝ) * Real.log q) by
            rw [← Real.exp_log hq_pos, ← Real.exp_nat_mul, Real.log_exp],
          show (M n : ℝ) ^ (2 * (ν - 1)) =
              Real.exp ((2 * ((ν : ℝ) - 1)) * Real.log (M n : ℝ)) by
            rw [← Real.exp_log hMn_pos, ← Real.exp_nat_mul, Real.log_exp, Nat.cast_mul,
              Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ ν), Nat.cast_one],
          ← Real.exp_add, Real.exp_le_exp]
        have hmul := mul_le_mul_of_nonneg_left hlogM.le (by linarith : 0 ≤ 2 * ((ν : ℝ) - 1))
        simp only [δ]; linarith [show 2 * ((ν : ℝ) - 1) * ((n : ℝ) / κ') =
          (2 * ((ν : ℝ) - 1) / κ') * (n : ℝ) by ring]
      refine ((div_le_div_of_nonneg_right hA₁_le hscale_pos.le).trans_eq hdiv_eq).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqM (by positivity))
        (by positivity)).trans_eq ?_
      simp only [u₁, mul_pow]; field_simp
    have hI₂ : (∫ p in A₂, f_cov p) / scale ≤ u₂ n :=
      (div_le_div_of_nonneg_right
        (htail_bound (M n) ((le_max_right _ _).trans hMn) n hn1) hscale_pos.le).trans_eq
        (by simp only [scale, u₂, hrpow_eq]; field_simp)
    exact ((div_le_div_of_nonneg_right hsplit hscale_pos.le).trans_eq (add_div _ _ _)).trans
      (add_le_add hI₁ hI₂)

/-- Finite-limit peripheral-and-tail asymptotic bound above `secondMomentThreshold ν`. -/
theorem tendsto_setIntegral_sdiff_secondMomentCentralSet_div_of_lt
    {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {κ : ℝ}
    (hκ : secondMomentThreshold ν < κ)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦
      (∫ p in (fourierCube ν ×ˢ fourierCube ν) \ secondMomentCentralSet ν n (M n),
        ‖∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
          ∂uniformIccMeasure (M n)‖ ^ n) /
        (((ν : ℝ) ^ (2 * n) / (M n : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1)))
      atTop (𝓝 0) :=
  tendsto_setIntegral_sdiff_secondMomentCentralSet_div_of_eventually_lt hν hM
    (κ' := (secondMomentThreshold ν + κ) / 2) (by linarith)
    (hlim.eventually (eventually_gt_nhds (by linarith)))

/-- Infinite-limit peripheral-and-tail asymptotic bound when `n / log (M n) → ∞`. -/
theorem tendsto_setIntegral_sdiff_secondMomentCentralSet_div_of_atTop
    {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (∫ p in (fourierCube ν ×ˢ fourierCube ν) \ secondMomentCentralSet ν n (M n),
        ‖∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
          ∂uniformIccMeasure (M n)‖ ^ n) /
        (((ν : ℝ) ^ (2 * n) / (M n : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1)))
      atTop (𝓝 0) :=
  tendsto_setIntegral_sdiff_secondMomentCentralSet_div_of_eventually_lt hν hM
    (κ' := secondMomentThreshold ν + 1) (by linarith)
    (hlim.eventually_gt_atTop (secondMomentThreshold ν + 1))

/-- Combined supercritical peripheral-and-tail asymptotic bound above `secondMomentThreshold ν`. -/
theorem tendsto_setIntegral_sdiff_secondMomentCentralSet_div
    {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (∫ p in (fourierCube ν ×ˢ fourierCube ν) \ secondMomentCentralSet ν n (M n),
        ‖∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
          ∂uniformIccMeasure (M n)‖ ^ n) /
        (((ν : ℝ) ^ (2 * n) / (M n : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1)))
      atTop (𝓝 0) := by
  rcases hreg with ⟨κ, hκ, hlim⟩ | hlim
  · exact tendsto_setIntegral_sdiff_secondMomentCentralSet_div_of_lt hν hM hκ hlim
  · exact tendsto_setIntegral_sdiff_secondMomentCentralSet_div_of_atTop hν hM hlim

/-- Concrete peripheral witness at `ν = 3, M = 12, η = 1 / 2`: `p = (![π / 2, 0, 0], 0)` lies in
`(fourierCube 3 ×ˢ fourierCube 3) \ coarsePairRegion 3 12 (1 / 2)` and satisfies `‖𝔼[...]‖ ≤ 8`. -/
theorem not_mem_coarsePairRegion_witness :
    let p : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![Real.pi / 2, 0, 0], 0)
    p ∈ (fourierCube 3 ×ˢ fourierCube 3) \ coarsePairRegion 3 12 (1 / 2) ∧
      ‖∫ t, perfectCharKernel 3 p.1 t * starRingEnd ℂ (perfectCharKernel 3 p.2 t)
        ∂uniformIccMeasure 12‖ ≤ 8 := by
  intro p
  have hx : p.1 ∈ fourierCube 3 := mem_fourierCube_iff.mpr fun a ↦ by
    fin_cases a <;> constructor <;> simp [p] <;> linarith [Real.pi_pos]
  have hp_mem : p ∈ (fourierCube 3 ×ˢ fourierCube 3) \ coarsePairRegion 3 12 (1 / 2) := by
    refine ⟨⟨hx, zero_mem_fourierCube 3⟩, fun hc ↦ ?_⟩
    have h00 := hc.2 0 0
    rw [show partDiffCoord 3 p.1 0 - partDiffCoord 3 p.2 0 = Real.pi by
        simp [p, partDiffCoord_def, Fin.sum_univ_three]; ring,
      show reducedCoord Real.pi = -Real.pi by
        rw [reducedCoord_def, nearestEvenPiMultiple_def, ← two_mul, div_self (by positivity),
          Int.floor_one]; push_cast; ring,
      abs_neg, abs_of_pos Real.pi_pos] at h00
    linarith [Real.pi_pos]
  exact ⟨hp_mem, (norm_covKernel_le_of_not_mem_coarsePairRegion (by decide : 2 ≤ 3)
    (by decide : 1 ≤ 12) (by norm_num : (0 : ℝ) < 1 / 2) hp_mem).trans (by norm_num)⟩

/-- Concrete nonzero central-cylinder witness at `ν = 3, M = 100, n = 16, η = 1 / 2` along
`k = ![4, -2, -2]`. -/
theorem mem_coarsePairRegion_and_secondMomentCentralSet_witness :
    let x : Fin 3 → ℝ :=
      ![(4 : ℝ) * Real.pi / 9, -(2 : ℝ) * Real.pi / 9, -(2 : ℝ) * Real.pi / 9]
    (x, x) ∈ coarsePairRegion 3 100 (1 / 2) ∧
      (x, x) ∈ secondMomentCentralSet 3 16 100 ∧ scaledEvenTuple 3 x = ![4, -2, -2] := by
  intro x; let k : Fin 3 → ℤ := ![4, -2, -2]
  have hx_cube : x ∈ fourierCube 3 := mem_fourierCube_iff.mpr fun a ↦ by
    fin_cases a <;> constructor <;> simp [x] <;> linarith [Real.pi_pos]
  have hy : ∀ a : Fin 3, partDiffCoord 3 x a = (Real.pi / 3) * (k a : ℝ) := fun a ↦ by
    fin_cases a <;> simp [x, k, partDiffCoord_def, Fin.sum_univ_three] <;> ring
  have hcoarse : (x, x) ∈ coarsePairRegion 3 100 (1 / 2) := by
    refine ⟨⟨hx_cube, hx_cube⟩, fun a b ↦ ?_⟩
    have hev : Even ((k a - k b) / 3) := by fin_cases a <;> fin_cases b <;> decide
    have hdiv : (k a : ℝ) - (k b : ℝ) = 3 * (((k a - k b) / 3 : ℤ) : ℝ) := by
      fin_cases a <;> fin_cases b <;> norm_num [k]
    rw [hy a, hy b, show (Real.pi / 3) * (k a : ℝ) - (Real.pi / 3) * (k b : ℝ) =
      (((k a - k b) / 3 : ℤ) : ℝ) * Real.pi by rw [← mul_sub, hdiv]; ring,
      reducedCoord_eq_sub_of_abs_lt_pi hev (by simp [Real.pi_pos]), sub_self, abs_zero]
    positivity
  have htuple : scaledEvenTuple 3 x = k := by
    ext a; rw [scaledEvenTuple_def, hy a, show ((3 : ℕ) : ℝ) * ((Real.pi / 3) * (k a : ℝ)) =
      (k a : ℝ) * Real.pi by push_cast; ring]
    exact (eq_nearestEvenPiMultiple_of_abs_lt_pi (by fin_cases a <;> decide)
      (by simp [Real.pi_pos])).symm
  have hcent : (x, x) ∈ secondMomentCentralSet 3 16 100 := by
    by_contra hnot
    have hlt := lt_max_sum_sq_secondMomentScaledCoord_of_not_mem_secondMomentCentralSet
      (by decide : 3 ≤ 3) (by decide : 1 ≤ 16) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : 6 * ((3 : ℕ) : ℝ) / (1 / 2) < ((100 : ℕ) : ℝ)) hcoarse hnot
    have h0 : ∀ a : Fin 3, secondMomentScaledCoord 3 100 x a = 0 := fun a ↦ by
      rw [secondMomentScaledCoord_def, hy a, htuple]; push_cast; ring
    simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, max_self] at hlt
    linarith [div_nonneg (sq_nonneg (Real.log (16 : ℝ))) (by norm_num : (0 : ℝ) ≤ 16)]
  exact ⟨hcoarse, hcent, htuple⟩

/-- Concrete supercritical sequence witness at `ν = 3` for `M = expScaleSeq (1 / 20)`. -/
theorem secondMomentPeripheral_supercritical_witness_three :
    Tendsto (fun n : ℕ ↦
      (∫ p in (fourierCube 3 ×ˢ fourierCube 3) \
          secondMomentCentralSet 3 n (expScaleSeq (1 / 20) n),
        ‖∫ t, perfectCharKernel 3 p.1 t * starRingEnd ℂ (perfectCharKernel 3 p.2 t)
          ∂uniformIccMeasure (expScaleSeq (1 / 20) n)‖ ^ n) /
        (((3 : ℝ) ^ (2 * n) / (expScaleSeq (1 / 20) n : ℝ) ^ (2 * (3 - 1))) /
          (n : ℝ) ^ ((3 : ℝ) - 1)))
      atTop (𝓝 0) := by
  have hα : (0 : ℝ) < 1 / 20 := by norm_num
  have hle18 := secondMomentThreshold_le_sub_one_mul_sq (by decide : 3 ≤ 3)
  push_cast at hle18
  exact tendsto_setIntegral_sdiff_secondMomentCentralSet_div_of_lt (by decide : 3 ≤ 3)
    (tendsto_expScaleSeq_atTop hα) (κ := 20) (by linarith)
    (by simpa using tendsto_div_log_expScaleSeq hα)

/-- Genuine-carrier witness at `ν = 3`, `M = expScaleSeq (1 / 20)` showing that `lim (n / log M) =
20` satisfies `secondMomentThreshold 3 < 20` yet violates the intermediate single-pair condition
`\eqref{prov}` (`20 < 4 / log((1 - 1 / 9)⁻¹)`) and makes `(1 - ε)^n * M(n)^4 → ∞` for every
`ε < 1 / 9`. -/
theorem not_singlePair_prov_witness_three :
    let M : ℕ → ℕ := expScaleSeq (1 / 20)
    secondMomentThreshold 3 < 20 ∧
      Tendsto M atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 20) ∧
      20 < 2 * ((3 : ℝ) - 1) / Real.log ((1 - ((3 : ℝ) ^ 2)⁻¹)⁻¹) ∧
      ∀ ε : ℝ, ε < 1 / 9 →
        Tendsto (fun n : ℕ ↦ (1 - ε) ^ n * (M n : ℝ) ^ 4) atTop atTop := by
  intro M
  have hα : (0 : ℝ) < 1 / 20 := by norm_num
  have hle18 := secondMomentThreshold_le_sub_one_mul_sq (by decide : 3 ≤ 3)
  push_cast at hle18
  have hlog98 : Real.log ((1 - ((3 : ℝ) ^ 2)⁻¹)⁻¹) < 1 / 5 := by
    have h98 : (1 - ((3 : ℝ) ^ 2)⁻¹)⁻¹ = 9 / 8 := by norm_num
    rw [h98]
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8) (by norm_num)
    linarith
  have hlog98_pos : 0 < Real.log ((1 - ((3 : ℝ) ^ 2)⁻¹)⁻¹) :=
    Real.log_pos (by norm_num)
  refine ⟨by linarith, tendsto_expScaleSeq_atTop hα,
    by simpa [M] using tendsto_div_log_expScaleSeq hα, ?_, fun ε hε ↦ ?_⟩
  · rw [lt_div_iff₀ hlog98_pos]; linarith
  · have hbase : 1 < (8 : ℝ) / 9 * Real.exp (1 / 5) := by
      have hexp := Real.add_one_lt_exp (by norm_num : (1 / 5 : ℝ) ≠ 0)
      linarith
    have hpow_top : Tendsto (fun n : ℕ ↦ ((8 : ℝ) / 9 * Real.exp (1 / 5)) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hbase
    refine tendsto_atTop_mono (fun n ↦ ?_) hpow_top
    have hM_ge : Real.exp ((1 / 20 : ℝ) * (n : ℝ)) ≤ (M n : ℝ) := by
      rw [show M n = expScaleSeq (1 / 20) n from rfl, expScaleSeq_def]
      exact (Nat.lt_floor_add_one (Real.exp ((1 / 20 : ℝ) * (n : ℝ)))).le.trans_eq
        (by push_cast; rfl)
    have hM4 : Real.exp ((1 / 5 : ℝ) * (n : ℝ)) ≤ (M n : ℝ) ^ 4 := by
      calc
        Real.exp ((1 / 5 : ℝ) * (n : ℝ))
            = (Real.exp ((1 / 20 : ℝ) * (n : ℝ))) ^ 4 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (M n : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hM_ge 4
    calc
      ((8 : ℝ) / 9 * Real.exp (1 / 5)) ^ n
          = ((8 : ℝ) / 9) ^ n * Real.exp ((1 / 5 : ℝ) * (n : ℝ)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ (1 - ε) ^ n * (M n : ℝ) ^ 4 :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) n) hM4
          (Real.exp_pos _).le (pow_nonneg (by linarith) n)

end Papers.arxiv_2210_00656
