module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Classical gases with singular densities", arXiv:2212.11902 (v3),
   https://arxiv.org/abs/2212.11902. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11902.DiscreteRadonCone
public import Papers.arxiv_2212_11902.FinitePlato

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Singular Velocity Measures on `ℝ^d_0`

This module constructs the punctured Lebesgue measure `puncturedVolume` and singular velocity
Radon measures `singularVelocityMeasure d α β` (`λ_{α, β}(dv) = |v|^{-α} e^{-|v|^β} dv`) on
`PuncturedEuclidean d`, establishing non-atomicity, infinite total mass for `α ≥ d, β > 0`,
finiteness of positive moments `∫ |v|^n λ_{α, β}(dv) < ∞` for `α < d + 1, β > 0`, and
exponential moment integrability `exp(c |v|) - 1 ∈ L^1(λ_{α, β})` for `α < d + 1, β > 1`, proved
under standard Lean axioms.

## Main declarations

- `puncturedVolume`, `puncturedVolume_apply`, `map_val_puncturedVolume`,
  `singularVelocityDensity`, `singularVelocityMeasure`, `singularMaxwellianMeasure`,
  `singularVelocityMeasure_univ_eq_top`, `integrable_norm_pow_singularVelocityMeasure`,
  `integrable_norm_singularVelocityMeasure`,
  `integrable_exp_mul_norm_sub_one_singularVelocityMeasure`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v3`, Section 2.3, lines 338–357).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_11902

/-! ### Lebesgue measure on `ℝ^d_0` and singular velocity measures `λ_{α, β}` -/

section SingularVelocityMeasure

/-- Lebesgue measure on `ℝ^d_0`, induced via `Measure.comap` along `PuncturedEuclidean.val`. -/
def puncturedVolume (d : ℕ) : Measure (PuncturedEuclidean d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).comap PuncturedEuclidean.val

/-- Defining equation for `puncturedVolume`. -/
theorem puncturedVolume_def (d : ℕ) : puncturedVolume d =
    (volume : Measure (EuclideanSpace ℝ (Fin d))).comap PuncturedEuclidean.val := (rfl)

/-- Explicit formula for `puncturedVolume d` on measurable subsets of `ℝ^d_0`. -/
theorem puncturedVolume_apply {d : ℕ} {s : Set (PuncturedEuclidean d)} (hs : MeasurableSet s) :
    puncturedVolume d s = volume (PuncturedEuclidean.val '' s) :=
  Measure.comap_apply PuncturedEuclidean.val PuncturedEuclidean.measurableEmbedding_val.injective
    PuncturedEuclidean.measurableEmbedding_val.measurableSet_image' volume hs

/-- `puncturedVolume d` is locally finite on `PuncturedEuclidean d`. -/
instance instIsLocallyFiniteMeasurePuncturedVolume (d : ℕ) :
    IsLocallyFiniteMeasure (puncturedVolume d) where
  finiteAtNhds v := ⟨Metric.closedBall v 1, Metric.closedBall_mem_nhds v zero_lt_one, by
    rw [puncturedVolume_apply measurableSet_closedBall]
    exact ((isCompact_closedBall v 1).image PuncturedEuclidean.continuous_val).measure_lt_top⟩

/-- `puncturedVolume d` is atomless (`NullSingletonClass`) for every `d : ℕ`. -/
instance instNullSingletonClassPuncturedVolume (d : ℕ) :
    NullSingletonClass (puncturedVolume d) where
  measure_singleton v := by
    have hd : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; exact v.ne_zero (Subsingleton.elim v.val 0)
    have : NeZero d := ⟨hd.ne'⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨v.val, 0, v.ne_zero⟩
    rw [puncturedVolume_apply (measurableSet_singleton v), image_singleton]
    exact measure_singleton v.val

/-- Pushing `puncturedVolume d` (`[NeZero d]`) forward along `val` recovers `volume` on `ℝ^d`. -/
theorem map_val_puncturedVolume (d : ℕ) [NeZero d] :
    (puncturedVolume d).map PuncturedEuclidean.val = volume := by
  ext s hs
  have hrange : range (PuncturedEuclidean.val (d := d)) = {(0 : EuclideanSpace ℝ (Fin d))}ᶜ := by
    ext x; simp only [mem_range, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.ne_zero, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [Measure.map_apply PuncturedEuclidean.measurable_val hs,
    puncturedVolume_apply (PuncturedEuclidean.measurable_val hs),
    image_preimage_eq_inter_range, hrange, ← Set.sdiff_eq]
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0,
    fun h ↦ by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, NeZero.pos d⟩) h⟩
  exact measure_sdiff_null (measure_singleton 0)

/-- Variant of `map_val_puncturedVolume` taking `(hd : 0 < d)`. -/
theorem map_val_puncturedVolume_of_pos {d : ℕ} (hd : 0 < d) :
    (puncturedVolume d).map PuncturedEuclidean.val = volume := by
  have : NeZero d := ⟨hd.ne'⟩; exact map_val_puncturedVolume d

private lemma lintegral_puncturedVolume_val {d : ℕ} (hd : 0 < d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ v : PuncturedEuclidean d, g v.val ∂puncturedVolume d = ∫⁻ x, g x ∂volume := by
  rw [← lintegral_map hg PuncturedEuclidean.measurable_val, map_val_puncturedVolume_of_pos hd]

/-- Singular velocity density `|v|^{-α} exp(-|v|^β)` on `ℝ^d_0`. -/
def singularVelocityDensity (d : ℕ) (α β : ℝ) (v : PuncturedEuclidean d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖v.val‖ ^ (-α) * Real.exp (-(‖v.val‖ ^ β)))

/-- Defining equation for `singularVelocityDensity`. -/
theorem singularVelocityDensity_def (d : ℕ) (α β : ℝ) : singularVelocityDensity d α β =
    fun v ↦ ENNReal.ofReal (‖v.val‖ ^ (-α) * Real.exp (-(‖v.val‖ ^ β))) := (rfl)

/-- Pointwise evaluation of `singularVelocityDensity`. -/
@[simp, grind =] theorem singularVelocityDensity_apply (d : ℕ) (α β : ℝ)
    (v : PuncturedEuclidean d) : singularVelocityDensity d α β v =
    ENNReal.ofReal (‖v.val‖ ^ (-α) * Real.exp (-(‖v.val‖ ^ β))) := (rfl)

private lemma continuous_singularVelocityReal (d : ℕ) (α β : ℝ) :
    Continuous fun v : PuncturedEuclidean d ↦ ‖v.val‖ ^ (-α) * Real.exp (-(‖v.val‖ ^ β)) := by
  have hnorm : Continuous fun v : PuncturedEuclidean d ↦ ‖v.val‖ :=
    continuous_norm.comp PuncturedEuclidean.continuous_val
  exact (hnorm.rpow_const fun v ↦ Or.inl v.norm_ne_zero).mul
    (Real.continuous_exp.comp ((hnorm.rpow_const fun v ↦ Or.inl v.norm_ne_zero).neg))

/-- Measurability of `singularVelocityDensity`. -/
@[fun_prop] theorem measurable_singularVelocityDensity (d : ℕ) (α β : ℝ) :
    Measurable (singularVelocityDensity d α β) :=
  ENNReal.measurable_ofReal.comp (continuous_singularVelocityReal d α β).measurable

/-- The singular velocity Radon measure `λ_{α, β}(dv) = |v|^{-α} exp(-|v|^β) dv` on `ℝ^d_0`. -/
def singularVelocityMeasure (d : ℕ) (α β : ℝ) : Measure (PuncturedEuclidean d) :=
  (puncturedVolume d).withDensity (singularVelocityDensity d α β)

/-- Defining equation for `singularVelocityMeasure`. -/
theorem singularVelocityMeasure_def (d : ℕ) (α β : ℝ) : singularVelocityMeasure d α β =
    (puncturedVolume d).withDensity (singularVelocityDensity d α β) := (rfl)

/-- The singular Maxwellian velocity measure `λ(dv) = |v|^{-d} exp(-|v|^2) dv` on `ℝ^d_0`. -/
def singularMaxwellianMeasure (d : ℕ) : Measure (PuncturedEuclidean d) :=
  singularVelocityMeasure d d 2

/-- Defining equation for `singularMaxwellianMeasure`. -/
theorem singularMaxwellianMeasure_def (d : ℕ) :
    singularMaxwellianMeasure d = singularVelocityMeasure d d 2 := (rfl)

/-- `singularVelocityMeasure d α β` is a Radon (locally finite) measure on `ℝ^d_0`. -/
instance instIsLocallyFiniteMeasureSingularVelocityMeasure (d : ℕ) (α β : ℝ) :
    IsLocallyFiniteMeasure (singularVelocityMeasure d α β) where
  finiteAtNhds v := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall v 1).exists_bound_of_continuousOn
      (continuous_singularVelocityReal d α β).continuousOn
    refine ⟨Metric.closedBall v 1, Metric.closedBall_mem_nhds v zero_lt_one, ?_⟩
    rw [singularVelocityMeasure_def, withDensity_apply _ measurableSet_closedBall]
    refine (setLIntegral_mono' measurableSet_closedBall fun u hu ↦ ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC u hu))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall v 1).measure_lt_top

/-- `singularVelocityMeasure d α β` is non-atomic (`NullSingletonClass`). -/
instance instNullSingletonClassSingularVelocityMeasure (d : ℕ) (α β : ℝ) :
    NullSingletonClass (singularVelocityMeasure d α β) where
  measure_singleton v := withDensity_absolutelyContinuous (puncturedVolume d)
    (singularVelocityDensity d α β) (measure_singleton v)

private def dyadicShell (d k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | ((2 : ℝ)⁻¹) ^ (k + 1) < ‖x‖ ∧ ‖x‖ ≤ ((2 : ℝ)⁻¹) ^ k}

private lemma measurableSet_dyadicShell (d k : ℕ) : MeasurableSet (dyadicShell d k) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

private lemma pairwise_disjoint_dyadicShell (d : ℕ) : Pairwise (Disjoint on dyadicShell d) := by
  intro j k hjk; rw [Function.onFun, disjoint_left]; intro x hxj hxk
  wlog hlt : j < k generalizing j k
  · exact this hjk.symm hxk hxj (Nat.lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)
  have hpow : ((2 : ℝ)⁻¹) ^ k ≤ ((2 : ℝ)⁻¹) ^ (j + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
  linarith [hxj.1, hxk.2, hpow]

private lemma volume_dyadicShell_ge {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ENNReal.ofReal ((2 : ℝ)⁻¹ * (((2 : ℝ) ^ d)⁻¹) ^ k) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ volume (dyadicShell d k) := by
  let r : ℕ → ℝ := fun m ↦ ((2 : ℝ)⁻¹) ^ m
  have hr_pos : ∀ m, 0 < r m := fun _ ↦ by positivity
  have heq : dyadicShell d k = Metric.closedBall 0 (r k) \ Metric.closedBall 0 (r (k + 1)) := by
    ext x; simp [dyadicShell, r, Metric.mem_closedBall, dist_zero_right, and_comm, not_le]
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r (k + 1)) ⊆
      Metric.closedBall 0 (r k) := Metric.closedBall_subset_closedBall
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k))
  rw [heq, measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet
      (isCompact_closedBall 0 _).measure_lt_top.ne,
    Measure.addHaar_closedBall' volume (0 : EuclideanSpace ℝ (Fin d)) (hr_pos k).le,
    Measure.addHaar_closedBall' volume (0 : EuclideanSpace ℝ (Fin d)) (hr_pos (k + 1)).le,
    finrank_euclideanSpace_fin,
    ← ENNReal.sub_mul (fun _ _ ↦ (isCompact_closedBall 0 1).measure_lt_top.ne)]
  gcongr; rw [← ENNReal.ofReal_sub _ (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (r k) ^ d = (((2 : ℝ) ^ d)⁻¹) ^ k := by simp only [r, inv_pow]; rw [pow_right_comm]
  have h2 : (r (k + 1)) ^ d = ((2 : ℝ)⁻¹) ^ d * (((2 : ℝ) ^ d)⁻¹) ^ k := by
    simp only [r, pow_succ', mul_pow, h1]
  have hd1 : ((2 : ℝ)⁻¹) ^ d ≤ (2 : ℝ)⁻¹ := by
    simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hd
  have hpos : (0 : ℝ) ≤ (((2 : ℝ) ^ d)⁻¹) ^ k := by positivity
  rw [h1, h2]; nlinarith

/-- For `α ≥ d` and `β > 0`, `singularVelocityMeasure d α β univ = ⊤`. -/
theorem singularVelocityMeasure_univ_eq_top {d : ℕ} (hd : 0 < d) {α β : ℝ}
    (hα : (d : ℝ) ≤ α) (hβ : 0 < β) : singularVelocityMeasure d α β univ = ⊤ := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (‖x‖ ^ (-α) * Real.exp (-(‖x‖ ^ β)))
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp
    ((continuous_norm.measurable.pow_const (-α)).mul
      (Real.continuous_exp.measurable.comp (continuous_norm.measurable.pow_const β).neg))
  rw [singularVelocityMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    show ∫⁻ v, singularVelocityDensity d α β v ∂puncturedVolume d = ∫⁻ x, g x ∂volume from
      lintegral_puncturedVolume_val hd hg_meas]
  let V₁ := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ)⁻¹ * Real.exp (-1)) * V₁
  have hc_ne : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
  have hshell : ∀ k : ℕ, c ≤ ∫⁻ x in dyadicShell d k, g x ∂volume := fun k ↦ by
    have hlow : ∀ x ∈ dyadicShell d k,
        ENNReal.ofReal (((2 : ℝ) ^ d) ^ k * Real.exp (-1)) ≤ g x := fun x ⟨hx1, hx2⟩ ↦ by
      have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx1.le
      have hxle1 : ‖x‖ ≤ 1 := hx2.trans (pow_le_one₀ (by positivity) (by norm_num))
      have hexp : Real.exp (-1) ≤ Real.exp (-(‖x‖ ^ β)) :=
        Real.exp_le_exp.mpr (neg_le_neg (by simpa using Real.rpow_le_rpow hxpos.le hxle1 hβ.le))
      have h1 : ‖x‖ ^ α ≤ (((2 : ℝ)⁻¹) ^ k) ^ α :=
        Real.rpow_le_rpow hxpos.le hx2 (le_trans (Nat.cast_nonneg d) hα)
      have h2 : (((2 : ℝ)⁻¹) ^ k) ^ α ≤ (((2 : ℝ) ^ d) ^ k)⁻¹ :=
        (Real.rpow_le_rpow_of_exponent_ge (by positivity)
          (pow_le_one₀ (by positivity) (by norm_num)) hα).trans_eq
          (by rw [Real.rpow_natCast, inv_pow, pow_right_comm, inv_pow])
      have hrpow : (((2 : ℝ) ^ d) : ℝ) ^ k ≤ ‖x‖ ^ (-α) := by
        rw [Real.rpow_neg hxpos.le]
        simpa only [inv_inv] using
          (inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos hxpos α)).mpr (h1.trans h2)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul hrpow hexp (by positivity) (by positivity))
    have halg : (2 : ℝ)⁻¹ * Real.exp (-1) =
        (((2 : ℝ) ^ d) ^ k * Real.exp (-1)) * ((2 : ℝ)⁻¹ * (((2 : ℝ) ^ d)⁻¹) ^ k) := by
      have h1 : (((2 : ℝ) ^ d) : ℝ) ^ k * (((2 : ℝ) ^ d)⁻¹) ^ k = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
      calc (2 : ℝ)⁻¹ * Real.exp (-1)
          = ((((2 : ℝ) ^ d) ^ k * (((2 : ℝ) ^ d)⁻¹) ^ k) * (2 : ℝ)⁻¹) * Real.exp (-1) := by
            rw [h1, one_mul]
        _ = (((2 : ℝ) ^ d) ^ k * Real.exp (-1)) * ((2 : ℝ)⁻¹ * (((2 : ℝ) ^ d)⁻¹) ^ k) := by ring
    calc c = ENNReal.ofReal (((2 : ℝ) ^ d) ^ k * Real.exp (-1)) *
            (ENNReal.ofReal ((2 : ℝ)⁻¹ * (((2 : ℝ) ^ d)⁻¹) ^ k) * V₁) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← halg]
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ d) ^ k * Real.exp (-1)) * volume (dyadicShell d k) := by
          gcongr; exact volume_dyadicShell_ge hd k
      _ ≤ ∫⁻ x in dyadicShell d k, g x ∂volume := (setLIntegral_const _ _).symm.trans_le
          (setLIntegral_mono' (measurableSet_dyadicShell d k) hlow)
  have hle : (∑' _ : ℕ, c) ≤ ∫⁻ x, g x ∂volume := (tsum_le_tsum hshell).trans
    ((lintegral_iUnion (measurableSet_dyadicShell d) (pairwise_disjoint_dyadicShell d) g).symm ▸
      setLIntegral_le_lintegral _ _)
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hc_ne] at hle; exact top_unique hle

private def unitOuterShell (d k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | (k + 1 : ℝ) < ‖x‖ ∧ ‖x‖ ≤ (k + 2 : ℝ)}

private lemma subset_iUnion_dyadicShell (d : ℕ) :
    {x : EuclideanSpace ℝ (Fin d) | 0 < ‖x‖ ∧ ‖x‖ ≤ 1} ⊆ ⋃ k : ℕ, dyadicShell d k := by
  intro x ⟨hxpos, hx1⟩
  have hex : ∃ k : ℕ, ((2 : ℝ)⁻¹) ^ (k + 1) < ‖x‖ :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hxpos)).exists
  classical refine mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | m
  · simpa using hx1
  · have hlt : m < Nat.find hex := hk ▸ Nat.lt_succ_self m
    exact not_lt.mp (Nat.find_min hex hlt)

private lemma subset_iUnion_unitOuterShell (d : ℕ) :
    {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖} ⊆ ⋃ k : ℕ, unitOuterShell d k := by
  intro x hx1
  have hex : ∃ k : ℕ, ‖x‖ ≤ (k + 2 : ℝ) :=
    let ⟨k, hk⟩ := exists_nat_ge ‖x‖; ⟨k, hk.trans (by linarith)⟩
  classical refine mem_iUnion.mpr ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases hk : Nat.find hex with _ | m
  · simpa using hx1
  · have hlt : m < Nat.find hex := hk ▸ Nat.lt_succ_self m
    have hmin := not_le.mp (Nat.find_min hex hlt); push_cast at hmin ⊢; linarith

/-- For `α < d + 1` and `β > 0`, every positive integer moment `∫_{ℝ^d_0} |v|^n λ_{α, β}(dv)`
(`n ≥ 1`) is finite. -/
theorem integrable_norm_pow_singularVelocityMeasure {d : ℕ} (hd : 0 < d) {α β : ℝ}
    (hα : α < d + 1) (hβ : 0 < β) (n : ℕ) (hn : 1 ≤ n) :
    Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖ ^ n) (singularVelocityMeasure d α β) := by
  have hcont : Continuous fun v : PuncturedEuclidean d ↦ ‖v.val‖ ^ n :=
    (continuous_norm.comp PuncturedEuclidean.continuous_val).pow n
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, singularVelocityMeasure_def,
    lintegral_withDensity_eq_lintegral_mul (puncturedVolume d)
      (measurable_singularVelocityDensity d α β) hcont.measurable.eNorm]
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (‖x‖ ^ n * (‖x‖ ^ (-α) * Real.exp (-(‖x‖ ^ β))))
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp
    ((continuous_norm.measurable.pow_const n).mul ((continuous_norm.measurable.pow_const (-α)).mul
      (Real.continuous_exp.measurable.comp (continuous_norm.measurable.pow_const β).neg)))
  have hconv : ∫⁻ a : PuncturedEuclidean d,
      (singularVelocityDensity d α β * fun x : PuncturedEuclidean d ↦ ‖‖x.val‖ ^ n‖ₑ) a
      ∂puncturedVolume d = ∫⁻ x, g x ∂volume := by
    rw [← lintegral_puncturedVolume_val hd hg_meas]; refine lintegral_congr fun v ↦ ?_
    change singularVelocityDensity d α β v * ‖‖v.val‖ ^ n‖ₑ = g v.val
    rw [singularVelocityDensity_apply, Real.eNorm_of_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
  rw [hconv]
  let V₁ := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁_lt : V₁ < ⊤ := (isCompact_closedBall 0 1).measure_lt_top
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hcov : (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {(0 : EuclideanSpace ℝ (Fin d))} ∪ {x | 0 < ‖x‖ ∧ ‖x‖ ≤ 1} ∪ {x | 1 < ‖x‖} := fun x _ ↦ by
    by_cases hx0 : x = 0
    · exact Or.inl (Or.inl hx0)
    · exact (le_or_gt ‖x‖ 1).imp (fun hx1 ↦ Or.inr ⟨norm_pos_iff.mpr hx0, hx1⟩) id
  have : NeZero d := ⟨hd.ne'⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0,
    fun h ↦ by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h⟩
  have h0 : ∫⁻ x in {(0 : EuclideanSpace ℝ (Fin d))}, g x ∂volume = 0 := by
    simp [measure_singleton]
  have hinner : ∫⁻ x in {x | 0 < ‖x‖ ∧ ‖x‖ ≤ 1}, g x ∂volume < ⊤ := by
    let γ : ℝ := (n : ℝ) - α
    let C₀ : ℝ := max 1 (((2 : ℝ)⁻¹) ^ γ)
    have hC₀_pos : 0 < C₀ := lt_max_of_lt_left zero_lt_one
    have hγd_pos : 0 < γ + d := by have := Nat.one_le_cast (α := ℝ).mpr hn; linarith
    have hq_lt : ((2 : ℝ)⁻¹) ^ (γ + d) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt (by positivity : (0 : ℝ) < 2⁻¹) (by norm_num)
        hγd_pos
    have hshell : ∀ k : ℕ, ∫⁻ x in dyadicShell d k, g x ∂volume ≤
        (ENNReal.ofReal C₀ * V₁) * (ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (γ + d))) ^ k := fun k ↦ by
      have hbd : ∀ x ∈ dyadicShell d k,
          g x ≤ ENNReal.ofReal (C₀ * (((2 : ℝ)⁻¹) ^ γ) ^ k) := fun x ⟨hx1, hx2⟩ ↦ by
        have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx1.le
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : Real.exp (-(‖x‖ ^ β)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have hcomb : ‖x‖ ^ n * ‖x‖ ^ (-α) = ‖x‖ ^ γ := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hxpos, ← sub_eq_add_neg]
        have hrpow : ‖x‖ ^ γ ≤ C₀ * (((2 : ℝ)⁻¹) ^ γ) ^ k := by
          rcases le_or_gt 0 γ with hγ0 | hγ0
          · calc ‖x‖ ^ γ ≤ (((2 : ℝ)⁻¹) ^ k) ^ γ := Real.rpow_le_rpow hxpos.le hx2 hγ0
              _ = 1 * (((2 : ℝ)⁻¹) ^ γ) ^ k := by
                rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                  mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
              _ ≤ C₀ * (((2 : ℝ)⁻¹) ^ γ) ^ k := by gcongr; exact le_max_left _ _
          · calc ‖x‖ ^ γ ≤ (((2 : ℝ)⁻¹) ^ (k + 1)) ^ γ :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hx1.le hγ0.le
              _ = ((2 : ℝ)⁻¹) ^ γ * (((2 : ℝ)⁻¹) ^ γ) ^ k := by
                rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) (k + 1), ← Real.rpow_mul (by positivity),
                  mul_comm _ γ, Real.rpow_mul (by positivity), Real.rpow_natCast, pow_succ']
              _ ≤ C₀ * (((2 : ℝ)⁻¹) ^ γ) ^ k := by gcongr; exact le_max_right _ _
        calc ‖x‖ ^ n * (‖x‖ ^ (-α) * Real.exp (-(‖x‖ ^ β)))
            ≤ ‖x‖ ^ n * (‖x‖ ^ (-α) * 1) := by gcongr
          _ = ‖x‖ ^ γ := by rw [mul_one, hcomb]
          _ ≤ C₀ * (((2 : ℝ)⁻¹) ^ γ) ^ k := hrpow
      have hsub : dyadicShell d k ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((2 : ℝ)⁻¹) ^ k) :=
        fun x ⟨_, hx2⟩ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx2
      have hvol : volume (dyadicShell d k) ≤ ENNReal.ofReal ((((2 : ℝ)⁻¹) ^ d) ^ k) * V₁ := by
        refine (measure_mono hsub).trans_eq ?_
        rw [Measure.addHaar_closedBall' volume (0 : EuclideanSpace ℝ (Fin d)) (by positivity),
          hrank, pow_right_comm]
      calc ∫⁻ x in dyadicShell d k, g x ∂volume
          ≤ ENNReal.ofReal (C₀ * (((2 : ℝ)⁻¹) ^ γ) ^ k) * volume (dyadicShell d k) :=
            (setLIntegral_mono' (measurableSet_dyadicShell d k) hbd).trans_eq
              (setLIntegral_const _ _)
        _ ≤ ENNReal.ofReal (C₀ * (((2 : ℝ)⁻¹) ^ γ) ^ k) *
              (ENNReal.ofReal ((((2 : ℝ)⁻¹) ^ d) ^ k) * V₁) := by gcongr
        _ = (ENNReal.ofReal C₀ * V₁) * (ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (γ + d))) ^ k := by
            have hbase : (((2 : ℝ)⁻¹) ^ γ) ^ k * (((2 : ℝ)⁻¹) ^ d) ^ k =
                (((2 : ℝ)⁻¹) ^ (γ + d)) ^ k := by
              rw [← mul_pow, ← Real.rpow_natCast ((2 : ℝ)⁻¹) d, ← Real.rpow_add (by positivity)]
            rw [ENNReal.ofReal_mul hC₀_pos.le,
              ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (γ + d)) k, ← hbase,
              ENNReal.ofReal_mul (by positivity)]
            ring
    refine ((lintegral_mono_set (subset_iUnion_dyadicShell d)).trans
      ((lintegral_iUnion_le _ _).trans ((tsum_le_tsum hshell).trans_eq
        ENNReal.tsum_mul_left))).trans_lt ?_
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁_lt) ?_
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hq_lt))
  have houter : ∫⁻ x in {x | 1 < ‖x‖}, g x ∂volume < ⊤ := by
    obtain ⟨M, hM⟩ := exists_nat_ge ((n : ℝ) - α)
    obtain ⟨N, hN⟩ := exists_nat_gt (((M + d + 2 : ℕ) : ℝ) / β)
    have hNβ : ((M + d + 2 : ℕ) : ℝ) ≤ (N : ℝ) * β := by
      have := (div_lt_iff₀ hβ).mp hN; linarith
    let C₁ : ℝ := (2 : ℝ) ^ (M + d) * (N.factorial : ℝ)
    have hshell : ∀ k : ℕ, ∫⁻ x in unitOuterShell d k, g x ∂volume ≤
        (ENNReal.ofReal C₁ * V₁) * ENNReal.ofReal (((k + 1 : ℝ) ^ 2)⁻¹) := fun k ↦ by
      have hk1 : (1 : ℝ) ≤ k + 1 := by linarith
      have hk2_le : (k + 2 : ℝ) ≤ 2 * (k + 1 : ℝ) := by linarith
      have hbd : ∀ x ∈ unitOuterShell d k,
          g x ≤ ENNReal.ofReal ((2 : ℝ) ^ M * (N.factorial : ℝ) *
            (k + 1 : ℝ) ^ M / (k + 1 : ℝ) ^ (M + d + 2)) := fun x ⟨hx1, hx2⟩ ↦ by
        have hx_gt1 : 1 < ‖x‖ := lt_of_le_of_lt hk1 hx1
        have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx_gt1
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow : ‖x‖ ^ n * ‖x‖ ^ (-α) ≤ (2 * (k + 1 : ℝ)) ^ M := by
          calc ‖x‖ ^ n * ‖x‖ ^ (-α) = ‖x‖ ^ ((n : ℝ) - α) := by
                rw [← Real.rpow_natCast, ← Real.rpow_add hx_pos, ← sub_eq_add_neg]
            _ ≤ ‖x‖ ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_gt1.le hM
            _ = ‖x‖ ^ M := Real.rpow_natCast _ _
            _ ≤ (2 * (k + 1 : ℝ)) ^ M := pow_le_pow_left₀ hx_pos.le (hx2.trans hk2_le) M
        have hexp : Real.exp (-(‖x‖ ^ β)) ≤ (N.factorial : ℝ) / (k + 1 : ℝ) ^ (M + d + 2) := by
          have h1 : (k + 1 : ℝ) ^ β ≤ ‖x‖ ^ β := Real.rpow_le_rpow (by positivity) hx1.le hβ.le
          have h2 : (k + 1 : ℝ) ^ (M + d + 2) ≤ ((k + 1 : ℝ) ^ β) ^ N := by
            rw [← Real.rpow_natCast _ N, ← Real.rpow_mul (by positivity), mul_comm β,
              ← Real.rpow_natCast _ (M + d + 2)]
            exact Real.rpow_le_rpow_of_exponent_le hk1 hNβ
          have h3 : (k + 1 : ℝ) ^ (M + d + 2) / (N.factorial : ℝ) ≤ Real.exp (‖x‖ ^ β) :=
            ((div_le_div_of_nonneg_right h2 (by positivity)).trans
              (Real.pow_div_factorial_le_exp ((k + 1 : ℝ) ^ β) (by positivity) N)).trans
              (Real.exp_le_exp.mpr h1)
          rw [Real.exp_neg]
          simpa [one_div, inv_div] using (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h3
        calc ‖x‖ ^ n * (‖x‖ ^ (-α) * Real.exp (-(‖x‖ ^ β)))
            = (‖x‖ ^ n * ‖x‖ ^ (-α)) * Real.exp (-(‖x‖ ^ β)) := by ring
          _ ≤ (2 * (k + 1 : ℝ)) ^ M * ((N.factorial : ℝ) / (k + 1 : ℝ) ^ (M + d + 2)) :=
              mul_le_mul hpow hexp (by positivity) (by positivity)
          _ = (2 : ℝ) ^ M * (N.factorial : ℝ) * (k + 1 : ℝ) ^ M /
                (k + 1 : ℝ) ^ (M + d + 2) := by rw [mul_pow]; ring
      have hsub : unitOuterShell d k ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (k + 2 : ℝ) :=
        fun x ⟨_, hx2⟩ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx2
      have hvol : volume (unitOuterShell d k) ≤
          ENNReal.ofReal ((2 : ℝ) ^ d * (k + 1 : ℝ) ^ d) * V₁ := by
        refine (measure_mono hsub).trans ?_
        rw [Measure.addHaar_closedBall' volume (0 : EuclideanSpace ℝ (Fin d)) (by positivity),
          hrank]
        gcongr; exact (pow_le_pow_left₀ (by positivity) hk2_le d).trans_eq (mul_pow _ _ _)
      have hm_meas : MeasurableSet (unitOuterShell d k) :=
        (isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet
      calc ∫⁻ x in unitOuterShell d k, g x ∂volume
          ≤ ENNReal.ofReal ((2 : ℝ) ^ M * (N.factorial : ℝ) *
              (k + 1 : ℝ) ^ M / (k + 1 : ℝ) ^ (M + d + 2)) * volume (unitOuterShell d k) :=
            (setLIntegral_mono' hm_meas hbd).trans_eq (setLIntegral_const _ _)
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ M * (N.factorial : ℝ) *
              (k + 1 : ℝ) ^ M / (k + 1 : ℝ) ^ (M + d + 2)) *
              (ENNReal.ofReal ((2 : ℝ) ^ d * (k + 1 : ℝ) ^ d) * V₁) := by gcongr
        _ = (ENNReal.ofReal C₁ * V₁) * ENNReal.ofReal (((k + 1 : ℝ) ^ 2)⁻¹) := by
            have hkne : (k + 1 : ℝ) ≠ 0 := by positivity
            have halg : ((2 : ℝ) ^ M * (N.factorial : ℝ) * (k + 1 : ℝ) ^ M /
                (k + 1 : ℝ) ^ (M + d + 2)) * ((2 : ℝ) ^ d * (k + 1 : ℝ) ^ d) =
                C₁ * ((k + 1 : ℝ) ^ 2)⁻¹ := by
              dsimp only [C₁]
              rw [pow_add (2 : ℝ) M d, pow_add (k + 1 : ℝ) (M + d) 2, pow_add (k + 1 : ℝ) M d]
              field_simp
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), halg,
              ENNReal.ofReal_mul (by positivity)]
            ring
    have hsum_real : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹ := by
      refine summable_of_sum_range_le (c := 2) (fun _ ↦ by positivity) fun m ↦ ?_
      have htel : ∑ k ∈ Finset.range m, ((k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹) = 1 - (m + 1 : ℝ)⁻¹ := by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      have hnn : (0 : ℝ) ≤ (m + 1 : ℝ)⁻¹ := by positivity
      calc ∑ k ∈ Finset.range m, ((k + 1 : ℝ) ^ 2)⁻¹
          ≤ ∑ k ∈ Finset.range m, 2 * ((k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk1 : (0 : ℝ) < k + 1 := by positivity
            have hk2 : (0 : ℝ) < k + 2 := by positivity
            rw [← sub_nonneg, show 2 * ((k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹) - ((k + 1 : ℝ) ^ 2)⁻¹ =
              (k : ℝ) / ((k + 1 : ℝ) ^ 2 * (k + 2 : ℝ)) by field_simp; ring]
            positivity
        _ = 2 * (1 - (m + 1 : ℝ)⁻¹) := by rw [← Finset.mul_sum, htel]
        _ ≤ 2 := by linarith
    refine ((lintegral_mono_set (subset_iUnion_unitOuterShell d)).trans
      ((lintegral_iUnion_le _ _).trans ((tsum_le_tsum hshell).trans_eq
        ENNReal.tsum_mul_left))).trans_lt ?_
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁_lt) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_lt_top
  calc ∫⁻ x, g x ∂volume
      ≤ ∫⁻ x in {(0 : EuclideanSpace ℝ (Fin d))} ∪ {x | 0 < ‖x‖ ∧ ‖x‖ ≤ 1} ∪ {x | 1 < ‖x‖},
          g x ∂volume := (setLIntegral_univ g).symm.trans_le (lintegral_mono_set hcov)
    _ ≤ ((∫⁻ x in {(0 : EuclideanSpace ℝ (Fin d))}, g x ∂volume) +
          ∫⁻ x in {x | 0 < ‖x‖ ∧ ‖x‖ ≤ 1}, g x ∂volume) +
          ∫⁻ x in {x | 1 < ‖x‖}, g x ∂volume :=
        (lintegral_union_le _ _ _).trans (by gcongr; exact lintegral_union_le _ _ _)
    _ < ⊤ := by rw [h0, zero_add]; exact ENNReal.add_lt_top.mpr ⟨hinner, houter⟩

/-- First-moment integrability `∫_{ℝ^d_0} |v| λ_{α, β}(dv) < ∞` for `α < d + 1` and `β > 0`. -/
theorem integrable_norm_singularVelocityMeasure {d : ℕ} (hd : 0 < d) {α β : ℝ}
    (hα : α < d + 1) (hβ : 0 < β) :
    Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) (singularVelocityMeasure d α β) := by
  simpa using integrable_norm_pow_singularVelocityMeasure hd hα hβ 1 le_rfl

private lemma abs_exp_sub_one_le_abs_mul_exp (t : ℝ) :
    |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  rcases le_or_gt 0 t with ht | ht
  · have h2 : Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-t)]) (Real.exp_pos t).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht)), abs_of_nonneg ht]; linarith
  · have h1 : 0 ≤ 1 - Real.exp t := sub_nonneg.mpr (Real.exp_le_one_iff.mpr ht.le)
    rw [show Real.exp t - 1 = -(1 - Real.exp t) by ring, abs_neg, abs_of_nonneg h1, abs_of_neg ht]
    calc 1 - Real.exp t ≤ (-t) * 1 := by linarith [Real.add_one_le_exp t]
      _ ≤ (-t) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) (by linarith)

/-- For `α < d + 1` and `β > 1`, `exp(c ‖v‖) - 1` is `λ_{α, β}`-integrable for every `c ∈ ℝ`. -/
theorem integrable_exp_mul_norm_sub_one_singularVelocityMeasure {d : ℕ} (hd : 0 < d) {α β : ℝ}
    (hα : α < d + 1) (hβ : 1 < β) (c : ℝ) :
    Integrable (fun v : PuncturedEuclidean d ↦ Real.exp (c * ‖v.val‖) - 1)
      (singularVelocityMeasure d α β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hcont : Continuous fun v : PuncturedEuclidean d ↦ Real.exp (c * ‖v.val‖) - 1 :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_norm.comp PuncturedEuclidean.continuous_val))).sub continuous_const
  let R : ℝ := max 1 ((|c| + 1) ^ ((β - 1)⁻¹))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpow : |c| + 1 ≤ R ^ (β - 1) := by
    have hpos : 0 < |c| + 1 := by positivity
    have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
    calc |c| + 1 = ((|c| + 1) ^ ((β - 1)⁻¹)) ^ (β - 1) := by
          rw [← Real.rpow_mul hpos.le, inv_mul_cancel₀ hβ1.ne', Real.rpow_one]
      _ ≤ R ^ (β - 1) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hβ1.le
  have hSR_meas : MeasurableSet {v : PuncturedEuclidean d | ‖v.val‖ ≤ R} :=
    (isClosed_le (continuous_norm.comp PuncturedEuclidean.continuous_val)
      continuous_const).measurableSet
  have hS3_meas : MeasurableSet {v : PuncturedEuclidean d | R < ‖v.val‖} :=
    (isOpen_lt continuous_const
      (continuous_norm.comp PuncturedEuclidean.continuous_val)).measurableSet
  have h1 : IntegrableOn (fun v : PuncturedEuclidean d ↦ Real.exp (c * ‖v.val‖) - 1)
      {v | ‖v.val‖ ≤ R} (singularVelocityMeasure d α β) := by
    refine ((integrable_norm_singularVelocityMeasure hd hα hβ0).const_mul
      (|c| * Real.exp (|c| * R))).integrableOn.mono' hcont.aestronglyMeasurable
      ((ae_restrict_mem hSR_meas).mono fun v hv ↦ ?_)
    rw [Real.norm_eq_abs]
    have hcv : |c| * ‖v.val‖ ≤ |c| * R := mul_le_mul_of_nonneg_left hv (abs_nonneg c)
    have habs : |c * ‖v.val‖| = |c| * ‖v.val‖ := by rw [abs_mul, abs_of_pos v.norm_pos]
    calc |Real.exp (c * ‖v.val‖) - 1|
        ≤ |c * ‖v.val‖| * Real.exp |c * ‖v.val‖| := abs_exp_sub_one_le_abs_mul_exp _
      _ ≤ (|c| * ‖v.val‖) * Real.exp (|c| * R) := by
          rw [habs]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcv) (by positivity)
      _ = (|c| * Real.exp (|c| * R)) * ‖v.val‖ := by ring
  have h3 : IntegrableOn (fun v : PuncturedEuclidean d ↦ Real.exp (c * ‖v.val‖) - 1)
      {v | R < ‖v.val‖} (singularVelocityMeasure d α β) := by
    have hdom1 : IntegrableOn (fun _ : PuncturedEuclidean d ↦ (1 : ℝ))
        {v | R < ‖v.val‖} (singularVelocityMeasure d α β) :=
      (integrable_norm_singularVelocityMeasure hd hα hβ0).integrableOn.mono'
        aestronglyMeasurable_const ((ae_restrict_mem hS3_meas).mono fun v hv ↦ by
          simp only [norm_one]; exact hR1.trans hv.le)
    have hdom2 : IntegrableOn (fun v : PuncturedEuclidean d ↦ Real.exp (|c| * ‖v.val‖))
        {v | R < ‖v.val‖} (singularVelocityMeasure d α β) := by
      have hcont2 : Continuous fun v : PuncturedEuclidean d ↦ Real.exp (|c| * ‖v.val‖) :=
        Real.continuous_exp.comp (continuous_const.mul
          (continuous_norm.comp PuncturedEuclidean.continuous_val))
      refine ⟨hcont2.aestronglyMeasurable, ?_⟩
      have hfin := (integrable_norm_singularVelocityMeasure hd hα zero_lt_one).hasFiniteIntegral
      have hm1 : Measurable fun a : PuncturedEuclidean d ↦ ‖‖a.val‖‖ₑ :=
        (continuous_norm.comp PuncturedEuclidean.continuous_val).measurable.eNorm
      rw [hasFiniteIntegral_iff_eNorm, singularVelocityMeasure_def,
        lintegral_withDensity_eq_lintegral_mul (puncturedVolume d)
          (measurable_singularVelocityDensity d α 1) hm1] at hfin
      rw [hasFiniteIntegral_iff_eNorm, singularVelocityMeasure_def,
        setLIntegral_withDensity_eq_setLIntegral_mul (puncturedVolume d)
          (measurable_singularVelocityDensity d α β) hcont2.measurable.eNorm hS3_meas]
      refine (setLIntegral_mono' hS3_meas fun v hv ↦ ?_).trans_lt
        ((setLIntegral_le_lintegral _ _).trans_lt hfin)
      have hv1 : 1 ≤ ‖v.val‖ := hR1.trans hv.le
      have hpow_ge : |c| * ‖v.val‖ + ‖v.val‖ ≤ ‖v.val‖ ^ β := by
        calc |c| * ‖v.val‖ + ‖v.val‖ = ‖v.val‖ * (|c| + 1) := by ring
          _ ≤ ‖v.val‖ * R ^ (β - 1) := mul_le_mul_of_nonneg_left hRpow v.norm_pos.le
          _ ≤ ‖v.val‖ * ‖v.val‖ ^ (β - 1) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hv.le (sub_pos.mpr hβ).le) v.norm_pos.le
          _ = ‖v.val‖ ^ β := by
              conv_lhs => arg 1; rw [← Real.rpow_one ‖v.val‖]
              rw [← Real.rpow_add v.norm_pos]; ring_nf
      change singularVelocityDensity d α β v * ‖Real.exp (|c| * ‖v.val‖)‖ₑ ≤
        singularVelocityDensity d α 1 v * ‖‖v.val‖‖ₑ
      rw [singularVelocityDensity_apply, singularVelocityDensity_apply,
        Real.eNorm_of_nonneg (Real.exp_pos _).le, Real.eNorm_of_nonneg v.norm_pos.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_le : Real.exp (-(‖v.val‖ ^ β)) * Real.exp (|c| * ‖v.val‖) ≤
          Real.exp (-(‖v.val‖ ^ (1 : ℝ))) * ‖v.val‖ := by
        rw [← Real.exp_add, Real.rpow_one]
        have he1 : Real.exp (-(‖v.val‖ ^ β) + |c| * ‖v.val‖) ≤ Real.exp (-‖v.val‖) :=
          Real.exp_le_exp.mpr (by linarith)
        exact he1.trans
          (by simpa using mul_le_mul_of_nonneg_left hv1 (Real.exp_pos (-‖v.val‖)).le)
      calc ‖v.val‖ ^ (-α) * Real.exp (-(‖v.val‖ ^ β)) * Real.exp (|c| * ‖v.val‖)
          = ‖v.val‖ ^ (-α) * (Real.exp (-(‖v.val‖ ^ β)) * Real.exp (|c| * ‖v.val‖)) := by ring
        _ ≤ ‖v.val‖ ^ (-α) * (Real.exp (-(‖v.val‖ ^ (1 : ℝ))) * ‖v.val‖) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = ‖v.val‖ ^ (-α) * Real.exp (-(‖v.val‖ ^ (1 : ℝ))) * ‖v.val‖ := by ring
    refine (hdom2.add hdom1).mono' hcont.aestronglyMeasurable
      ((ae_restrict_mem hS3_meas).mono fun v _ ↦ ?_)
    rw [Real.norm_eq_abs]
    have hc_le : Real.exp (c * ‖v.val‖) ≤ Real.exp (|c| * ‖v.val‖) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (by rw [abs_mul, abs_of_pos v.norm_pos]))
    calc |Real.exp (c * ‖v.val‖) - 1| ≤ |Real.exp (c * ‖v.val‖)| + |1| := abs_sub _ _
      _ = Real.exp (c * ‖v.val‖) + 1 := by simp [abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (|c| * ‖v.val‖) + 1 := by linarith
  have huniv : {v : PuncturedEuclidean d | ‖v.val‖ ≤ R} ∪ {v | R < ‖v.val‖} = univ := by
    ext v; simp [le_or_gt]
  exact integrableOn_univ.mp (huniv ▸ h1.union h3)

end SingularVelocityMeasure

end Papers.arxiv_2212_11902
