module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Dolbeault, David Krieg, Mario
   Ullrich, "A sharp upper bound for sampling numbers in $L_{2}$", arXiv:2204.12621,
   https://arxiv.org/abs/2204.12621, DOI: https://doi.org/10.1016/j.acha.2022.12.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SamplingNumber
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Comap

/-!
# Dyadic Partition, Haar Indicators, and Dyadic Series Helpers

Formalization of the unit half-open interval `[0, 1)`, Lebesgue probability measure
`unitHalfOpenVolume`, dyadic subintervals $I_{\ell, k}$, indicator functions $\chi_{\ell, k}$,
subspaces $V_L$, uniform dyadic series convergence, rational-coefficient approximation, and
node-canceling coefficient helpers supporting Section 7 Examples 1 and 2 of Dolbeault, Krieg, and
Ullrich (`arXiv:2204.12621v2`).
-/

@[expose] public section

namespace Papers.arxiv_2204_12621
open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Unit Half-Open Interval, Dyadic Partition, and Haar Indicators -/
section DyadicIntervals
/-- The half-open unit interval $[0, 1) \subset \mathbb{R}$. -/
def unitHalfOpen : Set ℝ := Set.Ico (0 : ℝ) 1
@[simp, grind =] theorem mem_unitHalfOpen {x : ℝ} : x ∈ unitHalfOpen ↔ 0 ≤ x ∧ x < 1 := Iff.rfl
/-- Canonical Lebesgue probability measure on the subtype `unitHalfOpen`. -/
noncomputable def unitHalfOpenVolume : Measure unitHalfOpen :=
  Measure.comap Subtype.val (volume.restrict unitHalfOpen)
theorem unitHalfOpenVolume_apply (s : Set unitHalfOpen) :
    unitHalfOpenVolume s = volume (Subtype.val '' s) := by
  have hmeas : MeasurableSet unitHalfOpen := measurableSet_Ico
  rw [unitHalfOpenVolume, (MeasurableEmbedding.subtype_coe hmeas).comap_apply,
    Measure.restrict_apply' hmeas, inter_eq_self_of_subset_left (Subtype.coe_image_subset _ s)]
theorem isProbabilityMeasure_unitHalfOpenVolume : IsProbabilityMeasure unitHalfOpenVolume :=
  ⟨by rw [unitHalfOpenVolume_apply, Subtype.coe_image_univ, unitHalfOpen, Real.volume_Ico]; simp⟩
instance instIsProbabilityMeasureUnitHalfOpenVolume : IsProbabilityMeasure unitHalfOpenVolume :=
  isProbabilityMeasure_unitHalfOpenVolume
/-- Nonemptiness of `unitHalfOpen`. -/
theorem nonempty_unitHalfOpen : Nonempty unitHalfOpen := ⟨⟨0, left_mem_Ico.mpr zero_lt_one⟩⟩
/-- The `k`-th dyadic subinterval `[k * 2^{-ℓ}, (k + 1) * 2^{-ℓ})` of `[0, 1)` at level `ℓ`. -/
def dyadicInterval (ℓ : ℕ) (k : Fin (2 ^ ℓ)) : Set unitHalfOpen :=
  {x : unitHalfOpen | (k : ℝ) * (2⁻¹ : ℝ) ^ ℓ ≤ (x : ℝ) ∧ (x : ℝ) < ((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ ℓ}
@[simp, grind =]
theorem mem_dyadicInterval {ℓ : ℕ} {k : Fin (2 ^ ℓ)} {x : unitHalfOpen} :
    x ∈ dyadicInterval ℓ k ↔
      (k : ℝ) * (2⁻¹ : ℝ) ^ ℓ ≤ (x : ℝ) ∧ (x : ℝ) < ((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ ℓ := Iff.rfl
theorem measurableSet_dyadicInterval (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    MeasurableSet (dyadicInterval ℓ k) :=
  (measurableSet_Ico : MeasurableSet (Set.Ico _ _)).preimage measurable_subtype_coe
/-- Distinct dyadic intervals at the same level `ℓ` are disjoint. -/
theorem dyadicInterval_disjoint {ℓ : ℕ} {k₁ k₂ : Fin (2 ^ ℓ)} (hne : k₁ ≠ k₂) :
    Disjoint (dyadicInterval ℓ k₁) (dyadicInterval ℓ k₂) := by
  wlog hlt : k₁ < k₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hstep := mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ ℓ)
  linarith [hx₁.2, hx₂.1]
/-- The unique level-`ℓ` dyadic index `k : Fin (2 ^ ℓ)` such that `x ∈ dyadicInterval ℓ k`. -/
noncomputable def dyadicIndex (ℓ : ℕ) (x : unitHalfOpen) : Fin (2 ^ ℓ) :=
  ⟨⌊(x : ℝ) * (2 : ℝ) ^ ℓ⌋₊, by
    have hx := mem_unitHalfOpen.mp x.2; have h2 : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    rw [Nat.floor_lt (mul_nonneg hx.1 h2.le)]
    simpa [Nat.cast_pow] using mul_lt_mul_of_pos_right hx.2 h2⟩
theorem mem_dyadicInterval_dyadicIndex (ℓ : ℕ) (x : unitHalfOpen) :
    x ∈ dyadicInterval ℓ (dyadicIndex ℓ x) := by
  have hx := mem_unitHalfOpen.mp x.2; have h2 : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  rw [mem_dyadicInterval]; change (⌊(x : ℝ) * (2 : ℝ) ^ ℓ⌋₊ : ℝ) * (2⁻¹ : ℝ) ^ ℓ ≤ (x : ℝ) ∧
    (x : ℝ) < ((⌊(x : ℝ) * (2 : ℝ) ^ ℓ⌋₊ : ℝ) + 1) * (2⁻¹ : ℝ) ^ ℓ
  rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ h2, lt_div_iff₀ h2]
  exact ⟨Nat.floor_le (mul_nonneg hx.1 h2.le), Nat.lt_floor_add_one _⟩
theorem mem_dyadicInterval_iff_eq_dyadicIndex {ℓ : ℕ} {k : Fin (2 ^ ℓ)} {x : unitHalfOpen} :
    x ∈ dyadicInterval ℓ k ↔ k = dyadicIndex ℓ x :=
  ⟨fun hx ↦ by_contra fun hne ↦ Set.disjoint_left.mp (dyadicInterval_disjoint hne)
    hx (mem_dyadicInterval_dyadicIndex ℓ x), fun h ↦ h ▸ mem_dyadicInterval_dyadicIndex ℓ x⟩
private lemma dyadicInterval_image_coe (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    Subtype.val '' dyadicInterval ℓ k =
      Set.Ico ((k : ℝ) * (2⁻¹ : ℝ) ^ ℓ) (((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ ℓ) := by
  ext y
  simp only [Set.mem_image, mem_dyadicInterval, Set.mem_Ico, Subtype.exists, mem_unitHalfOpen]
  refine ⟨fun ⟨_, _, hxy, rfl⟩ ↦ hxy, fun hy ↦ ?_⟩
  have hpow : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ ℓ := by positivity
  have hk_le : (k : ℝ) + 1 ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast Nat.succ_le_of_lt k.2
  have hk1 : ((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ ℓ ≤ 1 := (mul_le_mul_of_nonneg_right hk_le hpow).trans_eq
      (by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow])
  exact ⟨y, ⟨(mul_nonneg (Nat.cast_nonneg _) hpow).trans hy.1, hy.2.trans_le hk1⟩, hy, rfl⟩
/-- The measure of `dyadicInterval ℓ k` under `unitHalfOpenVolume` is `2^{-ℓ}`. -/
theorem unitHalfOpenVolume_dyadicInterval (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    unitHalfOpenVolume (dyadicInterval ℓ k) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ ℓ) := by
  rw [unitHalfOpenVolume_apply, dyadicInterval_image_coe, Real.volume_Ico]; congr 1; ring
theorem unitHalfOpenVolume_real_dyadicInterval (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    unitHalfOpenVolume.real (dyadicInterval ℓ k) = (2⁻¹ : ℝ) ^ ℓ := by
  rw [measureReal_def, unitHalfOpenVolume_dyadicInterval,
    ENNReal.toReal_ofReal (pow_nonneg (by norm_num) _)]
private def leftChildIdx {ℓ : ℕ} (k : Fin (2 ^ ℓ)) : Fin (2 ^ (ℓ + 1)) :=
  ⟨2 * k.1, by rw [pow_succ']; omega⟩
private def rightChildIdx {ℓ : ℕ} (k : Fin (2 ^ ℓ)) : Fin (2 ^ (ℓ + 1)) :=
  ⟨2 * k.1 + 1, by rw [pow_succ']; omega⟩
private lemma dyadicInterval_eq_union_children (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    dyadicInterval ℓ k =
      dyadicInterval (ℓ + 1) (leftChildIdx k) ∪ dyadicInterval (ℓ + 1) (rightChildIdx k) := by
  ext x; simp only [mem_dyadicInterval, Set.mem_union]
  change (k : ℝ) * (2⁻¹ : ℝ) ^ ℓ ≤ (x : ℝ) ∧ (x : ℝ) < ((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ ℓ ↔
    ((2 * k.1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (ℓ + 1) ≤ (x : ℝ) ∧
        (x : ℝ) < (((2 * k.1 : ℕ) : ℝ) + 1) * (2⁻¹ : ℝ) ^ (ℓ + 1) ∨
      ((2 * k.1 + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (ℓ + 1) ≤ (x : ℝ) ∧
        (x : ℝ) < (((2 * k.1 + 1 : ℕ) : ℝ) + 1) * (2⁻¹ : ℝ) ^ (ℓ + 1)
  push_cast; rw [show (2⁻¹ : ℝ) ^ ℓ = 2 * (2⁻¹ : ℝ) ^ (ℓ + 1) by rw [pow_succ']; ring]
  have h0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (ℓ + 1) := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hmid : (x : ℝ) < (2 * (k : ℝ) + 1) * (2⁻¹ : ℝ) ^ (ℓ + 1)
    · exact Or.inl ⟨by linarith, hmid⟩
    · exact Or.inr ⟨not_lt.mp hmid, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by linarith, lt_of_lt_of_le h2 (by nlinarith)⟩
    · exact ⟨by nlinarith, by linarith⟩
/-- The complex-valued indicator function $\chi_{\ell, k}$ of `dyadicInterval ℓ k` on `[0, 1)`. -/
noncomputable def dyadicChi (ℓ : ℕ) (k : Fin (2 ^ ℓ)) : unitHalfOpen → ℂ :=
  (dyadicInterval ℓ k).indicator fun _ ↦ (1 : ℂ)
theorem dyadicChi_def (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    dyadicChi ℓ k = (dyadicInterval ℓ k).indicator fun _ ↦ (1 : ℂ) := rfl
@[simp]
theorem dyadicChi_of_mem {ℓ : ℕ} {k : Fin (2 ^ ℓ)} {x : unitHalfOpen}
    (hx : x ∈ dyadicInterval ℓ k) : dyadicChi ℓ k x = 1 := Set.indicator_of_mem hx _
@[simp]
theorem dyadicChi_of_notMem {ℓ : ℕ} {k : Fin (2 ^ ℓ)} {x : unitHalfOpen}
    (hx : x ∉ dyadicInterval ℓ k) : dyadicChi ℓ k x = 0 := Set.indicator_of_notMem hx _
theorem dyadicChi_eq_ite_dyadicIndex (ℓ : ℕ) (k : Fin (2 ^ ℓ)) (x : unitHalfOpen) :
    dyadicChi ℓ k x = if k = dyadicIndex ℓ x then 1 else 0 := by
  split_ifs with h
  · subst h; exact dyadicChi_of_mem (mem_dyadicInterval_dyadicIndex ℓ x)
  · exact dyadicChi_of_notMem (mt mem_dyadicInterval_iff_eq_dyadicIndex.mp h)
@[simp]
theorem sum_dyadicChi (ℓ : ℕ) (x : unitHalfOpen) :
    ∑ k : Fin (2 ^ ℓ), dyadicChi ℓ k x = 1 := by simp [dyadicChi_eq_ite_dyadicIndex]
private lemma dyadicChi_eq_left_add_right (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    dyadicChi ℓ k = dyadicChi (ℓ + 1) (leftChildIdx k) + dyadicChi (ℓ + 1) (rightChildIdx k) := by
  have hdisj := dyadicInterval_disjoint (by simp [Fin.ext_iff, leftChildIdx, rightChildIdx] :
    leftChildIdx k ≠ rightChildIdx k)
  rw [dyadicChi_def, dyadicChi_def, dyadicChi_def, dyadicInterval_eq_union_children,
    Set.indicator_union_of_disjoint hdisj]; rfl
@[fun_prop]
theorem measurable_dyadicChi (ℓ : ℕ) (k : Fin (2 ^ ℓ)) : Measurable (dyadicChi ℓ k) :=
  measurable_const.indicator (measurableSet_dyadicInterval ℓ k)
theorem memLp_dyadicChi (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    MemLp (dyadicChi ℓ k) 2 unitHalfOpenVolume := by
  refine MemLp.of_bound (measurable_dyadicChi ℓ k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [dyadicChi_eq_ite_dyadicIndex]; split_ifs <;> simp
/-- The `Lp ℂ 2 unitHalfOpenVolume` equivalence class of `dyadicChi ℓ k`. -/
noncomputable def dyadicChiL2 (ℓ : ℕ) (k : Fin (2 ^ ℓ)) : Lp ℂ 2 unitHalfOpenVolume :=
  (memLp_dyadicChi ℓ k).toLp (dyadicChi ℓ k)
theorem dyadicChiL2_coeFn_ae (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    (dyadicChiL2 ℓ k : unitHalfOpen → ℂ) =ᵐ[unitHalfOpenVolume] dyadicChi ℓ k :=
  (memLp_dyadicChi ℓ k).coeFn_toLp
/-- Exact squared $L^2$ integral $\int_{[0, 1)} |\chi_{\ell, k}|^2 \, dx = 2^{-\ell}$. -/
theorem integral_norm_dyadicChi_sq (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    ∫ x, ‖dyadicChi ℓ k x‖ ^ 2 ∂unitHalfOpenVolume = (2⁻¹ : ℝ) ^ ℓ := by
  have hfun : (fun x : unitHalfOpen ↦ ‖dyadicChi ℓ k x‖ ^ 2) =
      (dyadicInterval ℓ k).indicator fun _ ↦ (1 : ℝ) := by
    classical ext x; by_cases hx : x ∈ dyadicInterval ℓ k <;> simp [hx]
  rw [hfun, integral_indicator (measurableSet_dyadicInterval ℓ k), setIntegral_const,
    smul_eq_mul, mul_one, unitHalfOpenVolume_real_dyadicInterval]
theorem inner_dyadicChiL2 (ℓ : ℕ) (k₁ k₂ : Fin (2 ^ ℓ)) :
    ⟪dyadicChiL2 ℓ k₁, dyadicChiL2 ℓ k₂⟫_ℂ =
      if k₁ = k₂ then (((2⁻¹ : ℝ) ^ ℓ : ℝ) : ℂ) else 0 := by
  rw [L2.inner_def]; have hcongr : (fun x ↦ ⟪(dyadicChiL2 ℓ k₁ : unitHalfOpen → ℂ) x,
        (dyadicChiL2 ℓ k₂ : unitHalfOpen → ℂ) x⟫_ℂ) =ᵐ[unitHalfOpenVolume]
      fun x ↦ ⟪dyadicChi ℓ k₁ x, dyadicChi ℓ k₂ x⟫_ℂ := by
    filter_upwards [dyadicChiL2_coeFn_ae ℓ k₁, dyadicChiL2_coeFn_ae ℓ k₂] with x h1 h2; rw [h1, h2]
  rw [integral_congr_ae hcongr]; split_ifs with h
  · subst h
    have hfun : (fun x ↦ ⟪dyadicChi ℓ k₁ x, dyadicChi ℓ k₁ x⟫_ℂ) =
        fun x ↦ ((‖dyadicChi ℓ k₁ x‖ ^ 2 : ℝ) : ℂ) := by
      ext x; rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hfun, integral_complex_ofReal, integral_norm_dyadicChi_sq]
  · have hzero : (fun x ↦ ⟪dyadicChi ℓ k₁ x, dyadicChi ℓ k₂ x⟫_ℂ) = fun _ ↦ 0 := funext fun x ↦ by
      rw [dyadicChi_eq_ite_dyadicIndex, dyadicChi_eq_ite_dyadicIndex]; split_ifs with h1 h2
      · exact (h (h1.trans h2.symm)).elim
      · simp
      · simp
      · simp
    rw [hzero, integral_zero]
theorem norm_dyadicChiL2_sq (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    ‖dyadicChiL2 ℓ k‖ ^ 2 = (2⁻¹ : ℝ) ^ ℓ := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (dyadicChiL2 ℓ k); rw [inner_dyadicChiL2] at h
  simp only [↓reduceIte, RCLike.re_to_complex, Complex.ofReal_re] at h; exact h.symm
/-- Normalized dyadic indicators $2^{\ell/2} \chi_{\ell, k}$ form an orthonormal family in
`Lp ℂ 2 unitHalfOpenVolume` at each fixed level `ℓ`. -/
theorem orthonormal_dyadicChiL2 (ℓ : ℕ) :
    Orthonormal ℂ
      (fun k : Fin (2 ^ ℓ) ↦ (Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ) • dyadicChiL2 ℓ k) := by
  rw [orthonormal_iff_ite]; intro k₁ k₂
  rw [inner_smul_left, inner_smul_right, inner_dyadicChiL2, Complex.conj_ofReal]; split_ifs with h
  · rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
      ← Complex.ofReal_mul, inv_pow, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  · simp
private lemma dyadicChiL2_eq_left_add_right (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    dyadicChiL2 ℓ k =
      dyadicChiL2 (ℓ + 1) (leftChildIdx k) + dyadicChiL2 (ℓ + 1) (rightChildIdx k) := by
  refine Lp.ext ?_
  filter_upwards [dyadicChiL2_coeFn_ae ℓ k,
    Lp.coeFn_add (dyadicChiL2 (ℓ + 1) (leftChildIdx k)) (dyadicChiL2 (ℓ + 1) (rightChildIdx k)),
    dyadicChiL2_coeFn_ae (ℓ + 1) (leftChildIdx k),
    dyadicChiL2_coeFn_ae (ℓ + 1) (rightChildIdx k)] with x h0 hadd hl hr
  rw [h0, hadd, Pi.add_apply, hl, hr]; exact congrFun (dyadicChi_eq_left_add_right ℓ k) x
/-- The subspace $V_L = \mathrm{span}\{\chi_{\ell, k} : \ell \le L\}$ in
`Lp ℂ 2 unitHalfOpenVolume`. -/
noncomputable def dyadicSubspace (L : ℕ) : Submodule ℂ (Lp ℂ 2 unitHalfOpenVolume) :=
  Submodule.span ℂ {v | ∃ ℓ ≤ L, ∃ k : Fin (2 ^ ℓ), v = dyadicChiL2 ℓ k}
theorem dyadicSubspace_def (L : ℕ) :
    dyadicSubspace L = Submodule.span ℂ {v | ∃ ℓ ≤ L, ∃ k : Fin (2 ^ ℓ), v = dyadicChiL2 ℓ k} :=
  rfl
private lemma dyadicChiL2_mem_span_add (ℓ d : ℕ) (k : Fin (2 ^ ℓ)) :
    dyadicChiL2 ℓ k ∈ Submodule.span ℂ (Set.range (dyadicChiL2 (ℓ + d))) := by
  induction d generalizing ℓ k with
  | zero => exact Submodule.subset_span ⟨k, rfl⟩
  | succ d ih =>
    rw [dyadicChiL2_eq_left_add_right ℓ k, show ℓ + (d + 1) = (ℓ + 1) + d by omega]
    exact Submodule.add_mem _ (ih (ℓ + 1) (leftChildIdx k)) (ih (ℓ + 1) (rightChildIdx k))
theorem dyadicChiL2_mem_dyadicSubspace {ℓ L : ℕ} (hℓ : ℓ ≤ L) (k : Fin (2 ^ ℓ)) :
    dyadicChiL2 ℓ k ∈ dyadicSubspace L := Submodule.subset_span ⟨ℓ, hℓ, k, rfl⟩
theorem dyadicSubspace_eq_span_level (L : ℕ) :
    dyadicSubspace L = Submodule.span ℂ (Set.range (dyadicChiL2 L)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ dyadicChiL2_mem_dyadicSubspace le_rfl k)
  rintro v ⟨ℓ, hℓ, k, rfl⟩; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  exact dyadicChiL2_mem_span_add ℓ d k
/-- The span $V_L$ of all dyadic indicators up to level `L` has dimension $2^L$. -/
theorem finrank_dyadicSubspace (L : ℕ) : Module.finrank ℂ (dyadicSubspace L) = 2 ^ L := by
  rw [dyadicSubspace_eq_span_level]
  have hne : ∀ k : Fin (2 ^ L), (Real.sqrt ((2 : ℝ) ^ L) : ℂ) ≠ 0 := fun _ ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  let u : Fin (2 ^ L) → ℂˣ := fun k ↦ Units.mk0 _ (hne k)
  have hsmul := (orthonormal_dyadicChiL2 L).linearIndependent.units_smul fun k ↦ (u k)⁻¹
  have hfun : ((fun k ↦ (u k)⁻¹) •
      fun k : Fin (2 ^ L) ↦ (Real.sqrt ((2 : ℝ) ^ L) : ℂ) • dyadicChiL2 L k) =
      dyadicChiL2 L := funext fun k ↦ by
    change (u k)⁻¹ • ((Real.sqrt ((2 : ℝ) ^ L) : ℂ) • dyadicChiL2 L k) = dyadicChiL2 L k
    rw [Units.smul_def, smul_smul, Units.val_inv_eq_inv_val]; dsimp [u]
    rw [inv_mul_cancel₀ (hne k), one_smul]
  exact (finrank_span_eq_card (hfun ▸ hsmul)).trans (by simp)
theorem rank_dyadicSubspace (L : ℕ) :
    Module.rank ℂ (dyadicSubspace L) = ((2 ^ L : ℕ) : Cardinal) := by
  have : Module.Finite ℂ (dyadicSubspace L) :=
    dyadicSubspace_eq_span_level L ▸ Module.Finite.span_of_finite ℂ (Set.finite_range _)
  rw [← Module.finrank_eq_rank, finrank_dyadicSubspace]
end DyadicIntervals

/-! ### 2. Dyadic Series Convergence, Rational Approximation, and $L^2$ Tail Estimates -/
section DyadicSeries
/-- Level-`ℓ` dyadic step function $\sum_k c_{\ell, k} \chi_{\ell, k}$ on `[0, 1)`. -/
noncomputable def dyadicLevelTerm (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (ℓ : ℕ) (x : unitHalfOpen) :
    ℂ :=
  ∑ k : Fin (2 ^ ℓ), c ℓ k * dyadicChi ℓ k x
/-- Level-`ℓ` dyadic step function viewed in `Lp ℂ 2 unitHalfOpenVolume`. -/
noncomputable def dyadicLevelTermL2 (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (ℓ : ℕ) :
    Lp ℂ 2 unitHalfOpenVolume :=
  ∑ k : Fin (2 ^ ℓ), c ℓ k • dyadicChiL2 ℓ k
theorem dyadicLevelTerm_apply (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (ℓ : ℕ) (x : unitHalfOpen) :
    dyadicLevelTerm c ℓ x = c ℓ (dyadicIndex ℓ x) := by
  simp [dyadicLevelTerm, dyadicChi_eq_ite_dyadicIndex]
@[fun_prop]
theorem measurable_dyadicLevelTerm (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (ℓ : ℕ) :
    Measurable (dyadicLevelTerm c ℓ) := by
  change Measurable fun x ↦ ∑ k : Fin (2 ^ ℓ), c ℓ k * dyadicChi ℓ k x
  exact Finset.measurable_fun_sum Finset.univ fun k _ ↦
    measurable_const.mul (measurable_dyadicChi ℓ k)
private lemma memLp_finset_sum_unit {ι : Type*} (s : Finset ι) {f : ι → unitHalfOpen → ℂ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 unitHalfOpenVolume) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 unitHalfOpenVolume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
theorem memLp_dyadicLevelTerm (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (ℓ : ℕ) :
    MemLp (dyadicLevelTerm c ℓ) 2 unitHalfOpenVolume := by
  have hsum : dyadicLevelTerm c ℓ = fun x ↦ ∑ k : Fin (2 ^ ℓ), (c ℓ k • dyadicChi ℓ k) x := by
    ext x; simp [dyadicLevelTerm, smul_eq_mul]
  rw [hsum]
  exact memLp_finset_sum_unit Finset.univ fun k _ ↦ (memLp_dyadicChi ℓ k).const_smul (c ℓ k)
theorem dyadicLevelTermL2_coeFn_ae (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (ℓ : ℕ) :
    (dyadicLevelTermL2 c ℓ : unitHalfOpen → ℂ) =ᵐ[unitHalfOpenVolume] dyadicLevelTerm c ℓ := by
  have hcoord : ∀ k : Fin (2 ^ ℓ), ∀ᵐ x ∂unitHalfOpenVolume,
      ((c ℓ k • dyadicChiL2 ℓ k : Lp ℂ 2 unitHalfOpenVolume) : unitHalfOpen → ℂ) x =
        c ℓ k * dyadicChi ℓ k x := fun k ↦ by
    filter_upwards [Lp.coeFn_smul (c ℓ k) (dyadicChiL2 ℓ k), dyadicChiL2_coeFn_ae ℓ k] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun k ↦ c ℓ k • dyadicChiL2 ℓ k,
    ae_all_iff.mpr hcoord] with x hx hcx
  change (∑ k : Fin (2 ^ ℓ), c ℓ k • dyadicChiL2 ℓ k : Lp ℂ 2 unitHalfOpenVolume) x = _
  rw [hx, dyadicLevelTerm]; exact Finset.sum_congr rfl fun k _ ↦ hcx k
theorem dyadicLevelTermL2_mem_dyadicSubspace (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ)
    {ℓ L : ℕ} (hℓ : ℓ ≤ L) :
    dyadicLevelTermL2 c ℓ ∈ dyadicSubspace L :=
  Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (dyadicChiL2_mem_dyadicSubspace hℓ k)
theorem norm_dyadicLevelTermL2_sq (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (ℓ : ℕ) :
    ‖dyadicLevelTermL2 c ℓ‖ ^ 2 = (2⁻¹ : ℝ) ^ ℓ * ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 := by
  rw [← Complex.ofReal_inj]; have hcast : ((‖dyadicLevelTermL2 c ℓ‖ ^ 2 : ℝ) : ℂ) =
      ⟪dyadicLevelTermL2 c ℓ, dyadicLevelTermL2 c ℓ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [hcast, dyadicLevelTermL2, sum_inner]; have hterm : ∀ k₁ : Fin (2 ^ ℓ),
      ⟪c ℓ k₁ • dyadicChiL2 ℓ k₁, ∑ k₂ : Fin (2 ^ ℓ), c ℓ k₂ • dyadicChiL2 ℓ k₂⟫_ℂ =
        ((‖c ℓ k₁‖ ^ 2 * (2⁻¹ : ℝ) ^ ℓ : ℝ) : ℂ) := fun k₁ ↦ by
    rw [inner_sum, Finset.sum_eq_single k₁]
    · rw [inner_smul_left, inner_smul_right, inner_dyadicChiL2]
      split_ifs with h
      · rw [← mul_assoc, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
      · exact (h rfl).elim
    · intro k₂ _ hk
      rw [inner_smul_left, inner_smul_right, inner_dyadicChiL2]; split_ifs with h
      · exact (hk h.symm).elim
      · simp
    · exact fun hk ↦ (hk (Finset.mem_univ k₁)).elim
  simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.sum_mul, mul_comm _ ((2⁻¹ : ℝ) ^ ℓ)]
theorem norm_dyadicLevelTermL2_le (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) {ℓ : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hsum : ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ r ^ 2) :
    ‖dyadicLevelTermL2 c ℓ‖ ≤ (Real.sqrt 2)⁻¹ ^ ℓ * r := by
  have hsq : ‖dyadicLevelTermL2 c ℓ‖ ^ 2 ≤ ((Real.sqrt 2)⁻¹ ^ ℓ * r) ^ 2 := by
    rw [norm_dyadicLevelTermL2_sq, mul_pow, ← pow_mul, mul_comm ℓ 2, pow_mul]
    simp only [inv_pow, Real.sq_sqrt zero_le_two]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  exact le_of_sq_le_sq hsq (by positivity)
/-- Full dyadic series function $f_{\mathbf c}(x) = \sum_{\ell \in \mathbb{N}}
\sum_{k < 2^\ell} c_{\ell, k} \chi_{\ell, k}(x)$. -/
noncomputable def dyadicSeriesFunc (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (x : unitHalfOpen) : ℂ :=
  ∑' ℓ : ℕ, dyadicLevelTerm c ℓ x
theorem dyadicSeriesFunc_def (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (x : unitHalfOpen) :
    dyadicSeriesFunc c x = ∑' ℓ : ℕ, dyadicLevelTerm c ℓ x := rfl
lemma norm_dyadicLevelTerm_le_of_sum_sq_le {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ} {ℓ : ℕ}
    {r : ℝ} (hr : 0 ≤ r) (hsum : ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ r ^ 2) (x : unitHalfOpen) :
    ‖dyadicLevelTerm c ℓ x‖ ≤ r := by
  rw [dyadicLevelTerm_apply]
  exact le_of_sq_le_sq ((Finset.single_le_sum (f := fun k ↦ ‖c ℓ k‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)).trans hsum) hr
lemma tendstoUniformly_dyadicSeriesFunc_of_bound {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ}
    {a : ℕ → ℝ} (ha_sum : Summable a) (hbound : ∀ ℓ x, ‖dyadicLevelTerm c ℓ x‖ ≤ a ℓ) :
    TendstoUniformly (fun N x ↦ ∑ ℓ ∈ Finset.range N, dyadicLevelTerm c ℓ x)
      (dyadicSeriesFunc c) atTop := tendstoUniformly_tsum_nat ha_sum hbound
private lemma measurable_dyadicSeriesFunc_of_bound {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ}
    {a : ℕ → ℝ} (ha_sum : Summable a) (hbound : ∀ ℓ x, ‖dyadicLevelTerm c ℓ x‖ ≤ a ℓ) :
    Measurable (dyadicSeriesFunc c) :=
  measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_fun_sum (Finset.range N) fun ℓ _ ↦ measurable_dyadicLevelTerm c ℓ)
    (tendsto_pi_nhds.mpr fun x ↦
      (tendstoUniformly_dyadicSeriesFunc_of_bound ha_sum hbound).tendsto_at x)
lemma bddAbove_dyadicSeriesFunc_of_bound {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ}
    {a : ℕ → ℝ} (ha_sum : Summable a) (hbound : ∀ ℓ x, ‖dyadicLevelTerm c ℓ x‖ ≤ a ℓ) :
    BddAbove (Set.range fun x ↦ ‖dyadicSeriesFunc c x‖) := by
  refine ⟨∑' ℓ : ℕ, a ℓ, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only; rw [dyadicSeriesFunc_def]
  have hsumx : Summable fun ℓ ↦ dyadicLevelTerm c ℓ x :=
    Summable.of_norm_bounded ha_sum fun ℓ ↦ hbound ℓ x
  exact (norm_tsum_le_tsum_norm hsumx.norm).trans
    (Summable.tsum_le_tsum (fun ℓ ↦ hbound ℓ x) hsumx.norm ha_sum)
lemma memLp_dyadicSeriesFunc_of_bound {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ}
    {a : ℕ → ℝ} (ha_sum : Summable a) (hbound : ∀ ℓ x, ‖dyadicLevelTerm c ℓ x‖ ≤ a ℓ) :
    MemLp (dyadicSeriesFunc c) 2 unitHalfOpenVolume := by
  obtain ⟨B, hB⟩ := bddAbove_dyadicSeriesFunc_of_bound ha_sum hbound
  exact MemLp.of_bound (measurable_dyadicSeriesFunc_of_bound ha_sum hbound).aestronglyMeasurable
    B (Filter.Eventually.of_forall fun x ↦ hB ⟨x, rfl⟩)
private lemma hasSum_dyadicLevelTermL2_of_bound {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ}
    {a : ℕ → ℝ} (ha_sum : Summable a) (hbound : ∀ ℓ x, ‖dyadicLevelTerm c ℓ x‖ ≤ a ℓ)
    (hf : MemLp (dyadicSeriesFunc c) 2 unitHalfOpenVolume) :
    HasSum (dyadicLevelTermL2 c) (hf.toLp (dyadicSeriesFunc c)) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <| Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_dyadicSeriesFunc_of_bound ha_sum hbound) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsn : MemLp (fun x ↦ ∑ ℓ ∈ Finset.range n, dyadicLevelTerm c ℓ x)
        2 unitHalfOpenVolume :=
      memLp_finset_sum_unit (Finset.range n) fun ℓ _ ↦ memLp_dyadicLevelTerm c ℓ
    have htoLp_eq : ∑ ℓ ∈ Finset.range n, dyadicLevelTermL2 c ℓ =
        hsn.toLp (fun x ↦ ∑ ℓ ∈ Finset.range n, dyadicLevelTerm c ℓ x) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) (fun ℓ ↦ dyadicLevelTermL2 c ℓ),
        ae_all_iff.mpr (dyadicLevelTermL2_coeFn_ae c), hsn.coeFn_toLp] with x hx hxℓ hto
      rw [hx, hto]; exact Finset.sum_congr rfl fun ℓ _ ↦ hxℓ ℓ
    rw [htoLp_eq, dist_comm, Lp.dist_edist, Lp.edist_toLp_toLp]
    have hmeas_d : AEStronglyMeasurable
        (dyadicSeriesFunc c - fun x ↦ ∑ ℓ ∈ Finset.range n, dyadicLevelTerm c ℓ x)
        unitHalfOpenVolume :=
      (measurable_dyadicSeriesFunc_of_bound ha_sum hbound).aestronglyMeasurable.sub
        hsn.aestronglyMeasurable
    have he : eLpNorm
        (dyadicSeriesFunc c - fun x ↦ ∑ ℓ ∈ Finset.range n, dyadicLevelTerm c ℓ x)
        2 unitHalfOpenVolume ≤ ENNReal.ofReal (ε / 2) := by
      simpa [measure_univ] using eLpNorm_le_of_ae_bound (p := 2) hmeas_d
        (Filter.Eventually.of_forall fun x ↦ by simpa [dist_eq_norm] using (hN n hn x).le)
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans
      (by rw [ENNReal.toReal_ofReal (half_pos hε).le])).trans_lt (half_lt_self hε)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ℓ ↦ ?_) ha_sum
    have hmeas_l : AEStronglyMeasurable (dyadicLevelTerm c ℓ) unitHalfOpenVolume :=
      (measurable_dyadicLevelTerm c ℓ).aestronglyMeasurable
    have he : eLpNorm (dyadicLevelTerm c ℓ) 2 unitHalfOpenVolume ≤ ENNReal.ofReal (a ℓ) := by
      simpa [measure_univ] using eLpNorm_le_of_ae_bound (p := 2) hmeas_l
        (Filter.Eventually.of_forall fun x ↦ hbound ℓ x)
    rw [Lp.norm_def, eLpNorm_congr_ae (dyadicLevelTermL2_coeFn_ae c ℓ)]
    have ha0 : 0 ≤ a ℓ := (norm_nonneg _).trans (hbound ℓ ⟨0, left_mem_Ico.mpr zero_lt_one⟩)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans (by rw [ENNReal.toReal_ofReal ha0])
private lemma norm_integral_le_norm_toLp {f : unitHalfOpen → ℂ}
    (hf : MemLp f 2 unitHalfOpenVolume) : ‖∫ x, f x ∂unitHalfOpenVolume‖ ≤ ‖hf.toLp f‖ := by
  let k0 : Fin (2 ^ 0) := ⟨0, by decide⟩
  have h1 : ∀ x : unitHalfOpen, dyadicChi 0 k0 x = 1 := fun x ↦ by
    simpa [Finset.univ_unique, k0] using sum_dyadicChi 0 x
  have hnorm1 : ‖dyadicChiL2 0 k0‖ = 1 := by
    have hsq : ‖dyadicChiL2 0 k0‖ ^ 2 = 1 := by simpa using norm_dyadicChiL2_sq 0 k0
    nlinarith [norm_nonneg (dyadicChiL2 0 k0)]
  have hint : ∫ x, f x ∂unitHalfOpenVolume = ⟪dyadicChiL2 0 k0, hf.toLp f⟫_ℂ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [dyadicChiL2_coeFn_ae 0 k0, hf.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, h1 x]; simp
  rw [hint]; simpa [hnorm1] using norm_inner_le_norm (dyadicChiL2 0 k0) (hf.toLp f)
private lemma ofReal_norm_integral_le_eLpNorm {f : unitHalfOpen → ℂ}
    (hf : MemLp f 2 unitHalfOpenVolume) :
    ENNReal.ofReal ‖∫ x, f x ∂unitHalfOpenVolume‖ ≤ eLpNorm f 2 unitHalfOpenVolume := by
  have hle := ENNReal.ofReal_le_ofReal (norm_integral_le_norm_toLp hf)
  rwa [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp,
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top] at hle
lemma sub_norm_integral_le_norm_integral {h : ℝ} (hh : 0 ≤ h)
    {g : unitHalfOpen → ℂ} (hg : MemLp g 2 unitHalfOpenVolume) :
    h - ‖∫ x, g x ∂unitHalfOpenVolume‖ ≤ ‖∫ x, ((h : ℂ) - g x) ∂unitHalfOpenVolume‖ := by
  have hsub : ∫ x, ((h : ℂ) - g x) ∂unitHalfOpenVolume =
      ∫ _ : unitHalfOpen, (h : ℂ) ∂unitHalfOpenVolume - ∫ x, g x ∂unitHalfOpenVolume :=
    integral_sub (integrable_const _) (hg.integrable one_le_two)
  rw [hsub, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have htri : h ≤ ‖(h : ℂ) - ∫ x, g x ∂unitHalfOpenVolume‖ + ‖∫ x, g x ∂unitHalfOpenVolume‖ :=
    calc h = ‖(h : ℂ)‖ := by simp [Complex.norm_real, abs_of_nonneg hh]
      _ = ‖((h : ℂ) - ∫ x, g x ∂unitHalfOpenVolume) + ∫ x, g x ∂unitHalfOpenVolume‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  linarith
/-- Finite dyadic coefficient tuples with rational real and imaginary parts. -/
abbrev FinRatCoeffs : Type := Σ N : ℕ, (ℓ : Fin N) → Fin (2 ^ ℓ.1) → ℚ × ℚ

/-- Infinite dyadic coefficient array induced by a finite rational coefficient tuple. -/
noncomputable def finRatCoeff (p : FinRatCoeffs) (ℓ : ℕ) (k : Fin (2 ^ ℓ)) : ℂ :=
  if h : ℓ < p.1 then ((p.2 ⟨ℓ, h⟩ k).1 : ℝ) + ((p.2 ⟨ℓ, h⟩ k).2 : ℝ) * Complex.I else 0

@[simp]
theorem finRatCoeff_apply (p : FinRatCoeffs) (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    finRatCoeff p ℓ k =
      if h : ℓ < p.1 then ((p.2 ⟨ℓ, h⟩ k).1 : ℝ) + ((p.2 ⟨ℓ, h⟩ k).2 : ℝ) * Complex.I else 0 :=
  rfl
private lemma exists_rat_complex_dist_lt (z : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ q : ℚ × ℚ, ‖((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I - z‖ < η := by
  obtain ⟨q₁, _, _⟩ := exists_rat_btwn (show z.re - η / 2 < z.re + η / 2 by linarith)
  obtain ⟨q₂, _, _⟩ := exists_rat_btwn (show z.im - η / 2 < z.im + η / 2 by linarith)
  refine ⟨(q₁, q₂), ?_⟩
  have hre : ‖(((q₁ : ℝ) - z.re : ℝ) : ℂ)‖ < η / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_lt_iff]; constructor <;> linarith
  have him : ‖(((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ < η / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_lt_iff]
    constructor <;> linarith
  rw [show (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z) =
    (((q₁ : ℝ) - z.re : ℝ) : ℂ) + (((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I by
    apply Complex.ext <;> simp]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hre him).trans_eq (add_halves η))
private lemma exists_rat_row_of_bound {ℓ : ℕ} (v : Fin (2 ^ ℓ) → ℂ) {r δ η0 : ℝ}
    (hr : 0 ≤ r) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hη0 : 0 < η0)
    (hv : ∑ k : Fin (2 ^ ℓ), ‖v k‖ ^ 2 ≤ r ^ 2) :
    ∃ row : Fin (2 ^ ℓ) → ℚ × ℚ,
      (∑ k : Fin (2 ^ ℓ), ‖((row k).1 : ℝ) + ((row k).2 : ℝ) * Complex.I‖ ^ 2 ≤ r ^ 2) ∧
      ∀ k : Fin (2 ^ ℓ),
        ‖((1 - δ : ℝ) : ℂ) * v k - (((row k).1 : ℝ) + ((row k).2 : ℝ) * Complex.I)‖ < η0 := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · refine ⟨fun _ ↦ (0, 0), by simp, fun k ↦ ?_⟩
    have hk0 : ‖v k‖ ^ 2 ≤ 0 := (Finset.single_le_sum (f := fun j ↦ ‖v j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (by simpa using hv)
    simpa [norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hk0 (sq_nonneg _)))] using hη0
  · let η : ℝ := min η0 (δ * r / (3 * (2 : ℝ) ^ ℓ))
    have hη : 0 < η := lt_min hη0 (by positivity); have hq : ∀ k : Fin (2 ^ ℓ), ∃ q : ℚ × ℚ,
        ‖((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I - ((1 - δ : ℝ) : ℂ) * v k‖ < η :=
      fun k ↦ exists_rat_complex_dist_lt _ hη
    let row : Fin (2 ^ ℓ) → ℚ × ℚ := fun k ↦ Classical.choose (hq k)
    have hrow : ∀ k, ‖((row k).1 : ℝ) + ((row k).2 : ℝ) * Complex.I -
        ((1 - δ : ℝ) : ℂ) * v k‖ < η := fun k ↦ Classical.choose_spec (hq k)
    refine ⟨row, ?_, fun k ↦ (norm_sub_rev _ _).trans_lt ((hrow k).trans_le (min_le_left _ _))⟩
    have hterm : ∀ k : Fin (2 ^ ℓ), ‖((row k).1 : ℝ) + ((row k).2 : ℝ) * Complex.I‖ ^ 2 ≤
          (1 - δ) ^ 2 * ‖v k‖ ^ 2 + δ * r ^ 2 / (2 : ℝ) ^ ℓ := fun k ↦ by
      let z : ℂ := ((1 - δ : ℝ) : ℂ) * v k
      let w : ℂ := ((row k).1 : ℝ) + ((row k).2 : ℝ) * Complex.I
      have hvk_le : ‖v k‖ ≤ r := le_of_sq_le_sq ((Finset.single_le_sum (f := fun j ↦ ‖v j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans hv) hr_pos.le
      have hz_norm : ‖z‖ = (1 - δ) * ‖v k‖ := by
        dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have hz_le : ‖z‖ ≤ r := hz_norm ▸ (mul_le_mul (by linarith) hvk_le
        (norm_nonneg _) zero_le_one).trans_eq (one_mul r)
      have hw_le : ‖w‖ ≤ ‖z‖ + η := (show ‖w‖ = ‖z + (w - z)‖ by ring_nf) ▸
          (norm_add_le _ _).trans (add_le_add le_rfl (hrow k).le)
      have hη1 : η ≤ δ * r / (3 * (2 : ℝ) ^ ℓ) := min_le_right _ _
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
      have hcross : 2 * ‖z‖ * η ≤ 2 / 3 * (δ * r ^ 2 / (2 : ℝ) ^ ℓ) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hz_le zero_le_two) hη1 hη.le
          (by positivity)).trans_eq (by ring)
      have hsq_eta : η ^ 2 ≤ 1 / 9 * (δ * r ^ 2 / (2 : ℝ) ^ ℓ) := by
        have hfrac : δ / (9 * (2 : ℝ) ^ ℓ) ≤ 1 / 9 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        calc η ^ 2 ≤ (δ * r / (3 * (2 : ℝ) ^ ℓ)) ^ 2 := pow_le_pow_left₀ hη.le hη1 2
          _ = (δ / (9 * (2 : ℝ) ^ ℓ)) * (δ * r ^ 2 / (2 : ℝ) ^ ℓ) := by ring
          _ ≤ 1 / 9 * (δ * r ^ 2 / (2 : ℝ) ^ ℓ) := mul_le_mul_of_nonneg_right hfrac (by positivity)
      have hpos : 0 ≤ δ * r ^ 2 / (2 : ℝ) ^ ℓ := by positivity
      calc ‖w‖ ^ 2 ≤ (‖z‖ + η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
        _ = (1 - δ) ^ 2 * ‖v k‖ ^ 2 + 2 * ‖z‖ * η + η ^ 2 := by rw [hz_norm]; ring
        _ ≤ (1 - δ) ^ 2 * ‖v k‖ ^ 2 + δ * r ^ 2 / (2 : ℝ) ^ ℓ := by linarith
    have hcoef : 1 - δ + δ ^ 2 ≤ 1 := by nlinarith
    calc ∑ k : Fin (2 ^ ℓ), ‖((row k).1 : ℝ) + ((row k).2 : ℝ) * Complex.I‖ ^ 2
        ≤ ∑ k : Fin (2 ^ ℓ), ((1 - δ) ^ 2 * ‖v k‖ ^ 2 + δ * r ^ 2 / (2 : ℝ) ^ ℓ) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (1 - δ) ^ 2 * ∑ k : Fin (2 ^ ℓ), ‖v k‖ ^ 2 + δ * r ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_two,
            mul_div_cancel₀ _ (by positivity)]
      _ ≤ (1 - δ + δ ^ 2) * r ^ 2 := by
          have := mul_le_mul_of_nonneg_left hv (sq_nonneg (1 - δ)); linarith
      _ ≤ 1 * r ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg r)
      _ = r ^ 2 := one_mul _
lemma exists_finRatCoeff_dist_lt {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ} {a : ℕ → ℝ}
    (ha_nn : ∀ ℓ, 0 ≤ a ℓ) (ha_sum : Summable a)
    (hc : ∀ ℓ, ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ (a ℓ) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : FinRatCoeffs, (∀ ℓ, ∑ k : Fin (2 ^ ℓ), ‖finRatCoeff p ℓ k‖ ^ 2 ≤ (a ℓ) ^ 2) ∧
      ∀ x : unitHalfOpen,
        dist (dyadicSeriesFunc c x) (dyadicSeriesFunc (finRatCoeff p) x) < ε := by
  classical
  let S : ℝ := ∑' ℓ : ℕ, a ℓ; have hS_nn : 0 ≤ S := tsum_nonneg ha_nn
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_sum.hasSum.tendsto_sum_nat (ε / 3) (by positivity)
  have htail_a : ∑' j : ℕ, a (j + N) < ε / 3 := by
    have hsplit := ha_sum.sum_add_tsum_nat_add N
    have hdist := hN N le_rfl; rw [Real.dist_eq, abs_sub_lt_iff] at hdist; linarith
  let δ : ℝ := min (1 / 2) (ε / (6 * (S + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδS : δ * S < ε / 3 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hS_nn).trans_lt
      (by rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith)
  let η0 : ℝ := ε / (3 * ((N : ℝ) + 1))
  have hrows : ∀ ℓ : Fin N, ∃ row : Fin (2 ^ ℓ.1) → ℚ × ℚ, _ := fun ℓ ↦
    exists_rat_row_of_bound (c ℓ.1) (ha_nn ℓ.1) hδ0 (min_le_left _ _)
      (show 0 < η0 by positivity) (hc ℓ.1)
  let p : FinRatCoeffs := ⟨N, fun ℓ ↦ Classical.choose (hrows ℓ)⟩
  refine ⟨p, fun ℓ ↦ ?_, fun x ↦ ?_⟩
  · by_cases hℓ : ℓ < N
    · simp only [finRatCoeff_apply, p, hℓ, ↓reduceDIte]
      exact (Classical.choose_spec (hrows ⟨ℓ, hℓ⟩)).1
    · simp only [finRatCoeff_apply, p, hℓ, ↓reduceDIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero]; exact sq_nonneg _
  · have hbound_c : ∀ ℓ y, ‖dyadicLevelTerm c ℓ y‖ ≤ a ℓ := fun ℓ y ↦
      norm_dyadicLevelTerm_le_of_sum_sq_le (ha_nn ℓ) (hc ℓ) y
    have hsum_c : Summable fun ℓ ↦ dyadicLevelTerm c ℓ x :=
      Summable.of_norm_bounded ha_sum (fun ℓ ↦ hbound_c ℓ x)
    have hfp : dyadicSeriesFunc (finRatCoeff p) x =
        ∑ ℓ ∈ Finset.range N, dyadicLevelTerm (finRatCoeff p) ℓ x :=
      tsum_eq_sum fun ℓ hℓ ↦ by
        simp only [Finset.mem_range, not_lt] at hℓ
        simp [dyadicLevelTerm_apply, show ¬ ℓ < p.1 by simpa [p] using hℓ]
    let c_shrunk : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ := fun ℓ k ↦ ((1 - δ : ℝ) : ℂ) * c ℓ k
    have hsplit : dyadicSeriesFunc c x - dyadicSeriesFunc (finRatCoeff p) x =
        ∑' j : ℕ, dyadicLevelTerm c (j + N) x +
          (∑ ℓ ∈ Finset.range N, (dyadicLevelTerm c ℓ x - dyadicLevelTerm c_shrunk ℓ x)) +
          (∑ ℓ ∈ Finset.range N,
            (dyadicLevelTerm c_shrunk ℓ x - dyadicLevelTerm (finRatCoeff p) ℓ x)) := by
      rw [dyadicSeriesFunc_def, ← hsum_c.sum_add_tsum_nat_add N, hfp]
      simp only [Finset.sum_sub_distrib]; ring
    have h1 : ‖∑' j : ℕ, dyadicLevelTerm c (j + N) x‖ < ε / 3 := by
      have hsum_a_tail : Summable fun j ↦ a (j + N) := ha_sum.comp_injective (add_left_injective N)
      have hsum_norm : Summable fun j ↦ ‖dyadicLevelTerm c (j + N) x‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hbound_c (j + N) x) hsum_a_tail
      exact ((norm_tsum_le_tsum_norm hsum_norm).trans
        (Summable.tsum_le_tsum (fun j ↦ hbound_c (j + N) x) hsum_norm hsum_a_tail)).trans_lt
        htail_a
    have h2 : ‖∑ ℓ ∈ Finset.range N,
        (dyadicLevelTerm c ℓ x - dyadicLevelTerm c_shrunk ℓ x)‖ < ε / 3 := by
      have hterm2 : ∀ ℓ ∈ Finset.range N,
          ‖dyadicLevelTerm c ℓ x - dyadicLevelTerm c_shrunk ℓ x‖ ≤ δ * a ℓ := fun ℓ _ ↦ by
        rw [dyadicLevelTerm_apply, dyadicLevelTerm_apply, show c ℓ (dyadicIndex ℓ x) -
            c_shrunk ℓ (dyadicIndex ℓ x) = (δ : ℂ) * c ℓ (dyadicIndex ℓ x) by
          dsimp [c_shrunk]; push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hδ0]
        simpa [dyadicLevelTerm_apply] using mul_le_mul_of_nonneg_left (hbound_c ℓ x) hδ0.le
      calc ‖∑ ℓ ∈ Finset.range N, (dyadicLevelTerm c ℓ x - dyadicLevelTerm c_shrunk ℓ x)‖
          ≤ ∑ ℓ ∈ Finset.range N, δ * a ℓ := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm2)
        _ = δ * ∑ ℓ ∈ Finset.range N, a ℓ := (Finset.mul_sum _ _ _).symm
        _ < ε / 3 := (mul_le_mul_of_nonneg_left
            (ha_sum.sum_le_tsum _ (fun _ _ ↦ ha_nn _)) hδ0.le).trans_lt hδS
    have h3 : ‖∑ ℓ ∈ Finset.range N,
        (dyadicLevelTerm c_shrunk ℓ x - dyadicLevelTerm (finRatCoeff p) ℓ x)‖ < ε / 3 := by
      have hterm3 : ∀ ℓ ∈ Finset.range N,
          ‖dyadicLevelTerm c_shrunk ℓ x - dyadicLevelTerm (finRatCoeff p) ℓ x‖ ≤ η0 := fun ℓ hℓ ↦ by
        have hlt : ℓ < N := Finset.mem_range.mp hℓ
        rw [dyadicLevelTerm_apply, dyadicLevelTerm_apply]; dsimp only [c_shrunk]
        simp only [finRatCoeff_apply, p, hlt, ↓reduceDIte]
        exact ((Classical.choose_spec (hrows ⟨ℓ, hlt⟩)).2 (dyadicIndex ℓ x)).le
      calc ‖∑ ℓ ∈ Finset.range N,
              (dyadicLevelTerm c_shrunk ℓ x - dyadicLevelTerm (finRatCoeff p) ℓ x)‖
          ≤ ∑ _ℓ ∈ Finset.range N, η0 := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm3)
        _ = (N : ℝ) * (ε / (3 * ((N : ℝ) + 1))) := by simp [η0]
        _ < ε / 3 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [dist_eq_norm, hsplit]
    exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt
      ((norm_add_le _ _).trans (add_le_add h1.le h2.le)) h3).trans_eq (by ring))
lemma inv_sqrt_two_lt_one : (Real.sqrt 2)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num))
private lemma norm_toLp_sub_dyadicSum_le_of_antitone {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ}
    {w : ℕ → ℝ} (hw_nn : ∀ ℓ, 0 ≤ w ℓ) (hw_anti : Antitone w)
    {a : ℕ → ℝ} (ha_sum : Summable a) (hba : ∀ ℓ x, ‖dyadicLevelTerm c ℓ x‖ ≤ a ℓ)
    (hc : ∀ ℓ, ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ (w ℓ) ^ 2)
    (hf : MemLp (dyadicSeriesFunc c) 2 unitHalfOpenVolume) (L : ℕ) :
    ‖hf.toLp (dyadicSeriesFunc c) - ∑ ℓ ∈ Finset.range (L + 1), dyadicLevelTermL2 c ℓ‖ ≤
      (1 - (Real.sqrt 2)⁻¹)⁻¹ * (Real.sqrt 2)⁻¹ ^ (L + 1) * w (L + 1) := by
  have hhas := hasSum_dyadicLevelTermL2_of_bound ha_sum hba hf
  have htail : hf.toLp (dyadicSeriesFunc c) - ∑ ℓ ∈ Finset.range (L + 1), dyadicLevelTermL2 c ℓ =
      ∑' j : ℕ, dyadicLevelTermL2 c (j + (L + 1)) := by
    have hs := hhas.summable.sum_add_tsum_nat_add (L + 1)
    rw [hhas.tsum_eq] at hs; exact sub_eq_of_eq_add' hs.symm
  rw [htail]; have hgeom : Summable fun j : ℕ ↦
      ((Real.sqrt 2)⁻¹ ^ (L + 1) * w (L + 1)) * (Real.sqrt 2)⁻¹ ^ j :=
    (summable_geometric_of_lt_one (by positivity) inv_sqrt_two_lt_one).mul_left _
  have hle_j : ∀ j : ℕ, ‖dyadicLevelTermL2 c (j + (L + 1))‖ ≤
      ((Real.sqrt 2)⁻¹ ^ (L + 1) * w (L + 1)) * (Real.sqrt 2)⁻¹ ^ j := fun j ↦
    (norm_dyadicLevelTermL2_le c (hw_nn _) (hc _)).trans
      ((mul_le_mul_of_nonneg_left (hw_anti (Nat.le_add_left (L + 1) j))
        (by positivity : 0 ≤ (Real.sqrt 2)⁻¹ ^ (j + (L + 1)))).trans_eq (by rw [pow_add]; ring))
  have hsum_norm : Summable fun j : ℕ ↦ ‖dyadicLevelTermL2 c (j + (L + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_j hgeom
  exact ((norm_tsum_le_tsum_norm hsum_norm).trans
    (Summable.tsum_le_tsum hle_j hsum_norm hgeom)).trans_eq (by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) inv_sqrt_two_lt_one]; ring)
lemma infEDist_toLp_dyadicSubspace_le_of_antitone {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ}
    {w : ℕ → ℝ} (hw_nn : ∀ ℓ, 0 ≤ w ℓ) (hw_anti : Antitone w)
    {a : ℕ → ℝ} (ha_sum : Summable a) (hba : ∀ ℓ x, ‖dyadicLevelTerm c ℓ x‖ ≤ a ℓ)
    (hc : ∀ ℓ, ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ (w ℓ) ^ 2)
    (hf : MemLp (dyadicSeriesFunc c) 2 unitHalfOpenVolume) (L : ℕ) :
    Metric.infEDist (hf.toLp (dyadicSeriesFunc c))
      (dyadicSubspace L : Set (Lp ℂ 2 unitHalfOpenVolume)) ≤
      ENNReal.ofReal ((1 - (Real.sqrt 2)⁻¹)⁻¹ * (Real.sqrt 2)⁻¹ ^ (L + 1) * w (L + 1)) := by
  have hmem : ∑ ℓ ∈ Finset.range (L + 1), dyadicLevelTermL2 c ℓ ∈ dyadicSubspace L :=
    Submodule.sum_mem _ fun ℓ hℓ ↦
      dyadicLevelTermL2_mem_dyadicSubspace c (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
  refine (Metric.infEDist_le_edist_of_mem hmem).trans ?_
  rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal
    (norm_toLp_sub_dyadicSum_le_of_antitone hw_nn hw_anti ha_sum hba hc hf L)
/-- Set of level-`ℓ` dyadic interval indices containing at least one sample node `x i`. -/
noncomputable def dyadicCoveredIndices {n : ℕ} (x : Fin n → unitHalfOpen) (ℓ : ℕ) :
    Finset (Fin (2 ^ ℓ)) := Finset.univ.image (dyadicIndex ℓ ∘ x)
lemma dyadicCoveredIndices_card_le {n : ℕ} (x : Fin n → unitHalfOpen) (ℓ : ℕ) :
    (dyadicCoveredIndices x ℓ).card ≤ n := Finset.card_image_le.trans (by simp)
lemma dyadicCoveredIndices_card_pos {n : ℕ} (hn : 0 < n)
    (x : Fin n → unitHalfOpen) (ℓ : ℕ) : 0 < (dyadicCoveredIndices x ℓ).card :=
  Finset.card_pos.mpr ⟨dyadicIndex ℓ (x ⟨0, hn⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- Dyadic coefficients supported on node-covered indices with level weight `v ℓ`. -/
noncomputable def dyadicCancelCoeff {n : ℕ} (x : Fin n → unitHalfOpen)
    (v : ℕ → ℝ) (ℓ : ℕ) (k : Fin (2 ^ ℓ)) : ℂ :=
  if k ∈ dyadicCoveredIndices x ℓ then
    ((Real.sqrt ((dyadicCoveredIndices x ℓ).card : ℝ))⁻¹ * v ℓ : ℂ)
  else 0

@[simp]
theorem dyadicCancelCoeff_apply {n : ℕ} (x : Fin n → unitHalfOpen)
    (v : ℕ → ℝ) (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    dyadicCancelCoeff x v ℓ k =
      if k ∈ dyadicCoveredIndices x ℓ then
        ((Real.sqrt ((dyadicCoveredIndices x ℓ).card : ℝ))⁻¹ * v ℓ : ℂ)
      else 0 :=
  rfl

lemma sum_norm_dyadicCancelCoeff_sq {n : ℕ} (hn : 0 < n)
    (x : Fin n → unitHalfOpen) (v : ℕ → ℝ) (ℓ : ℕ) :
    ∑ k : Fin (2 ^ ℓ), ‖dyadicCancelCoeff x v ℓ k‖ ^ 2 = (v ℓ) ^ 2 := by
  classical
  have hcard_pos : (0 : ℝ) < (dyadicCoveredIndices x ℓ).card :=
    Nat.cast_pos.mpr (dyadicCoveredIndices_card_pos hn x ℓ)
  have hfun : (fun k : Fin (2 ^ ℓ) ↦ ‖dyadicCancelCoeff x v ℓ k‖ ^ 2) =
      fun k ↦ if k ∈ dyadicCoveredIndices x ℓ then
        ((dyadicCoveredIndices x ℓ).card : ℝ)⁻¹ * (v ℓ) ^ 2 else 0 := by
    funext k; by_cases hk : k ∈ dyadicCoveredIndices x ℓ
    · simp only [dyadicCancelCoeff_apply, hk, ↓reduceIte]
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt hcard_pos.le]
    · simp [hk]
  rw [hfun, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
lemma dyadicLevelTerm_dyadicCancelCoeff_at {n : ℕ} (x : Fin n → unitHalfOpen)
    (v : ℕ → ℝ) (ℓ : ℕ) (i : Fin n) :
    dyadicLevelTerm (dyadicCancelCoeff x v) ℓ (x i) =
      (((Real.sqrt ((dyadicCoveredIndices x ℓ).card : ℝ))⁻¹ * v ℓ : ℝ) : ℂ) := by
  rw [dyadicLevelTerm_apply]; simp [dyadicCoveredIndices]
lemma dyadicSeriesFunc_dyadicCancelCoeff_at_of_summable {n : ℕ}
    (x : Fin n → unitHalfOpen) (v : ℕ → ℝ)
    (hsum : Summable fun ℓ : ℕ ↦
      (Real.sqrt ((dyadicCoveredIndices x ℓ).card : ℝ))⁻¹ * v ℓ) (i : Fin n) :
    dyadicSeriesFunc (dyadicCancelCoeff x v) (x i) =
      ((∑' ℓ : ℕ, (Real.sqrt ((dyadicCoveredIndices x ℓ).card : ℝ))⁻¹ * v ℓ : ℝ) : ℂ) := by
  rw [dyadicSeriesFunc_def]; simp_rw [dyadicLevelTerm_dyadicCancelCoeff_at x v _ i]
  exact (Complex.ofRealCLM.hasSum hsum.hasSum).tsum_eq
lemma norm_integral_dyadicCancelCoeff_le {n : ℕ} (hn : 0 < n)
    (x : Fin n → unitHalfOpen) {v w a : ℕ → ℝ} (hw_nn : ∀ ℓ, 0 ≤ w ℓ) (hw_anti : Antitone w)
    (ha_sum : Summable a) (hv_nn : ∀ ℓ, 0 ≤ v ℓ) (hv_le_w : ∀ ℓ, v ℓ ≤ w ℓ)
    (hv_le_a : ∀ ℓ, v ℓ ≤ a ℓ) {L : ℕ} (hv0 : ∀ ℓ ≤ L, v ℓ = 0)
    (hf : MemLp (dyadicSeriesFunc (dyadicCancelCoeff x v)) 2 unitHalfOpenVolume) :
    ‖∫ t, dyadicSeriesFunc (dyadicCancelCoeff x v) t ∂unitHalfOpenVolume‖ ≤
      (1 - (Real.sqrt 2)⁻¹)⁻¹ * (Real.sqrt 2)⁻¹ ^ (L + 1) * w (L + 1) := by
  have hc0 : ∑ ℓ ∈ Finset.range (L + 1), dyadicLevelTermL2 (dyadicCancelCoeff x v) ℓ = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ ↦ by
      have hvl : v ℓ = 0 := hv0 ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
      simp [dyadicLevelTermL2, hvl]
  have hc_w : ∀ ℓ, ∑ k : Fin (2 ^ ℓ), ‖dyadicCancelCoeff x v ℓ k‖ ^ 2 ≤ (w ℓ) ^ 2 := fun ℓ ↦ by
    rw [sum_norm_dyadicCancelCoeff_sq hn x v ℓ]; exact pow_le_pow_left₀ (hv_nn ℓ) (hv_le_w ℓ) 2
  have hba : ∀ ℓ t, ‖dyadicLevelTerm (dyadicCancelCoeff x v) ℓ t‖ ≤ a ℓ := fun ℓ t ↦
    norm_dyadicLevelTerm_le_of_sum_sq_le (le_trans (hv_nn ℓ) (hv_le_a ℓ))
      (by rw [sum_norm_dyadicCancelCoeff_sq hn x v ℓ]
          exact pow_le_pow_left₀ (hv_nn ℓ) (hv_le_a ℓ) 2) t
  have htail := norm_toLp_sub_dyadicSum_le_of_antitone hw_nn hw_anti ha_sum hba hc_w hf L
  rw [hc0, sub_zero] at htail; exact (norm_integral_le_norm_toLp hf).trans htail

/-- Complemented dyadic coefficients representing `h - f_c` when `c 0 = 0`. -/
noncomputable def dyadicComplementCoeff (h : ℝ)
    (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (ℓ : ℕ) (k : Fin (2 ^ ℓ)) : ℂ :=
  if ℓ = 0 then (h : ℂ) else -c ℓ k

@[simp]
theorem dyadicComplementCoeff_apply (h : ℝ)
    (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    dyadicComplementCoeff h c ℓ k = if ℓ = 0 then (h : ℂ) else -c ℓ k :=
  rfl

lemma dyadicSeriesFunc_dyadicComplementCoeff {h : ℝ}
    {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ} (hc0 : ∀ k : Fin (2 ^ 0), c 0 k = 0)
    {a : ℕ → ℝ} (ha_sum : Summable a) (hba : ∀ ℓ t, ‖dyadicLevelTerm c ℓ t‖ ≤ a ℓ)
    (t : unitHalfOpen) :
    dyadicSeriesFunc (dyadicComplementCoeff h c) t = (h : ℂ) - dyadicSeriesFunc c t := by
  have hsum_c : Summable fun ℓ ↦ dyadicLevelTerm c ℓ t :=
    Summable.of_norm_bounded ha_sum (fun ℓ ↦ hba ℓ t)
  have hterm_succ : ∀ ℓ : ℕ, dyadicLevelTerm (dyadicComplementCoeff h c) (ℓ + 1) t =
        -dyadicLevelTerm c (ℓ + 1) t := fun ℓ ↦ by
    simp [dyadicLevelTerm_apply]
  have hsum_comp : Summable fun ℓ ↦ dyadicLevelTerm (dyadicComplementCoeff h c) ℓ t := by
    rw [← summable_nat_add_iff 1]; simp_rw [hterm_succ]
    exact (hsum_c.comp_injective (add_left_injective 1)).neg
  rw [dyadicSeriesFunc_def, dyadicSeriesFunc_def, hsum_comp.tsum_eq_zero_add,
    hsum_c.tsum_eq_zero_add, show dyadicLevelTerm (dyadicComplementCoeff h c) 0 t = (h : ℂ) by
      simp [dyadicLevelTerm_apply],
    show dyadicLevelTerm c 0 t = 0 by simp [dyadicLevelTerm_apply, hc0], zero_add]
  simp_rw [hterm_succ, tsum_neg]; ring
lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp zero_lt_two).mpr Real.exp_one_gt_two
lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := Real.log_four_eq
  have h1 : (1 : ℝ) < Real.log 4 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.trans (by norm_num))
  linarith
lemma rpow_neg_half_le_inv_sqrt (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt a)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le]
  exact Real.rpow_le_rpow_of_nonpos ha hab (by norm_num)
lemma inv_sqrt_two_pow_le_rpow_neg_half {n L : ℕ} (hn : 0 < n) (hlt : n < 2 ^ (L + 1)) :
    (Real.sqrt 2)⁻¹ ^ (L + 1) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hpow : (Real.sqrt 2)⁻¹ ^ (L + 1) = ((2 : ℝ) ^ (L + 1)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      mul_comm (-(1 / 2 : ℝ))]
  rw [hpow]
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) (by exact_mod_cast hlt.le) (by norm_num)
lemma log_lt_natLog_add_one {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) < (Nat.log 2 n : ℝ) + 1 := by
  have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
  have hlog : Real.log (n : ℝ) < ((Nat.log 2 n : ℝ) + 1) * Real.log 2 :=
    (Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hlt).trans_eq
      (by rw [Real.log_pow]; push_cast; ring)
  exact hlog.trans ((mul_lt_mul_of_pos_left log_two_lt_one (by positivity)).trans_eq (mul_one _))
lemma ofReal_le_samplingNumberE_of_vanishing {F : Set (unitHalfOpen → ℂ)}
    (hmem : ∀ f ∈ F, MemLp f 2 unitHalfOpenVolume) {n : ℕ} {r : ℝ}
    (hex : ∀ x : Fin n → unitHalfOpen,
      ∃ f ∈ F, (∀ i : Fin n, f (x i) = 0) ∧ r ≤ ‖∫ t, f t ∂unitHalfOpenVolume‖) :
    ENNReal.ofReal r ≤ MeasureTheory.samplingNumberE ℂ unitHalfOpenVolume F n := by
  rw [MeasureTheory.samplingNumberE_eq_iInf_memLp]
  refine le_iInf fun x ↦ le_iInf fun ψ ↦ le_iInf fun _ ↦ ?_
  obtain ⟨f, hf_mem, hf_vanish, hf_int⟩ := hex x
  have hle := (ENNReal.ofReal_le_ofReal hf_int).trans
    (ofReal_norm_integral_le_eLpNorm (hmem f hf_mem))
  have hsup := le_iSup
    (fun g : F ↦ eLpNorm (fun t ↦ g.1 t - ∑ i, g.1 (x i) * ψ i t) 2 unitHalfOpenVolume)
    ⟨f, hf_mem⟩
  dsimp only at hsup
  have heq : (fun t ↦ f t - ∑ i, f (x i) * ψ i t) = f := by ext t; simp [hf_vanish]
  rw [heq] at hsup; exact hle.trans hsup
end DyadicSeries

end Papers.arxiv_2204_12621
