module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Pettie, Dingyu Wang, "Simpler and
   Better Cardinality Estimators for HyperLogLog and PCSA", arXiv:2208.10578,
   https://arxiv.org/abs/2208.10578. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2208_10578.Dartboard
public import Papers.arxiv_2208_10578.Integrals
public import Papers.arxiv_2208_10578.PCSAMoments
public import Papers.arxiv_2208_10578.ScaleInvariance

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2208_10578.DeltaMethod

/-!
# Generalized Remaining Area for the PCSA Sketch (`arXiv:2208.10578`, Section 5)

This module formalizes the core results of Section 5 (`main.tex:910-1008`) of Seth Pettie and
Dingyu Wang, *Simpler and Better Cardinality Estimators for HyperLogLog and PCSA*
(`arXiv:2208.10578`):

- Lemma 3 (`pcsa_subsketch_isTauScaleInvariant`, `main.tex:941-944`): a single PCSA subsketch with
  uniform offset `R ~ Unif[0, 1)` is `τ`-scale-invariant.
- Proposition 2 (`prop_pcsa`, `main.tex:965-971`): limiting mean `Γ(τ) / log 2` and limiting
  sum of subsketch variances `(1 - 2^{-2τ}) Γ(2τ) / log 2` under uniform offsetting.
- Theorem 4 (`thm_pcsa_fixed_tGRA`, `main.tex:996-1008`): for deterministic uniform offsets
  `R_i = i / m`, exact discrete scale-invariance at `λ = 2^{k/m}` (`k ∈ ℤ`), asymptotic
  unbiasedness for all `λ > 0`, and asymptotic normalized relative variance `pcsaLimVar τ`.

The companion module `Papers.arxiv_2208_10578.PCSAShifted` establishes the counterexample showing
that deterministic uniform offsets do not satisfy continuous scale-invariance for all `λ > 0`
(`pcsa_fixed_offset_not_scaleInvariant`), and proves the repaired Theorem 4 with a shared random
shift `U ~ Unif[0, 1 / m)` (`thm_pcsa_shifted_tGRA`).

## Main results

- `pcsa_subsketch_isTauScaleInvariant`: Lemma 3 (`main.tex:941-944`).
- `prop_pcsa`: Proposition 2 (`main.tex:965-971`).
- `thm_pcsa_fixed_tGRA`: Theorem 4 under deterministic uniform offsets (`main.tex:996-1008`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2208_10578

/-! ### Measure-transport, fractional-shift, and grid-reindexing helpers -/

/-- Pushing forward a measure along a fixed measurable map `f` is measurable on `Measure α`. -/
private lemma measurable_measure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) :
    Measurable (fun N : Measure α ↦ N.map f) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simpa only [Measure.map_apply hf hs] using Measure.measurable_coe (hf hs)

/-- Fractional translation `r ↦ Int.fract (r - c)` preserves Lebesgue measure on `[0, 1)`. -/
private lemma map_fract_sub_volume_Ico (c : ℝ) :
    (volume.restrict (Ico (0 : ℝ) 1)).map (fun r : ℝ ↦ Int.fract (r - c)) =
      volume.restrict (Ico (0 : ℝ) 1) := by
  let s : ℝ := Int.fract c
  let q : ℤ := ⌊c⌋
  have hs0 : 0 ≤ s := Int.fract_nonneg c
  have hs1 : s < 1 := Int.fract_lt_one c
  have hc_eq : c = (q : ℝ) + s := (Int.floor_add_fract c).symm
  have hdisj : Disjoint (Ico (0 : ℝ) s) (Ico s 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
  have hunion : Ico (0 : ℝ) 1 = Ico (0 : ℝ) s ∪ Ico s 1 := (Ico_union_Ico_eq_Ico hs0 hs1.le).symm
  have hunion2 : Ico (0 : ℝ) 1 = Ico (0 : ℝ) (1 - s) ∪ Ico (1 - s) 1 :=
    (Ico_union_Ico_eq_Ico (by linarith [hs1]) (by linarith [hs0])).symm
  have hdisj2 : Disjoint (Ico (0 : ℝ) (1 - s)) (Ico (1 - s) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
  have hmeas_f : Measurable (fun r : ℝ ↦ Int.fract (r - c)) :=
    (measurable_id.sub measurable_const).fract
  have hpiece1 : (volume.restrict (Ico (0 : ℝ) s)).map (fun r : ℝ ↦ Int.fract (r - c)) =
      volume.restrict (Ico (1 - s) 1) := by
    have hcongr : (volume.restrict (Ico (0 : ℝ) s)).map (fun r : ℝ ↦ Int.fract (r - c)) =
        (volume.restrict (Ico (0 : ℝ) s)).map (fun r : ℝ ↦ r + (1 - s)) := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
      have hfl : ⌊r - c⌋ = -q - 1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hr.1, hr.2, hc_eq]
      rw [Int.fract, hfl]; push_cast; linarith [hc_eq]
    rw [hcongr]
    ext A hA
    rw [Measure.map_apply (measurable_add_const _) hA,
      Measure.restrict_apply ((measurable_add_const _) hA), Measure.restrict_apply hA]
    have hpre : (fun r : ℝ ↦ r + (1 - s)) ⁻¹' A ∩ Ico (0 : ℝ) s =
        (fun r : ℝ ↦ r + (1 - s)) ⁻¹' (A ∩ Ico (1 - s) 1) := by
      ext r; simp only [mem_inter_iff, mem_preimage, mem_Ico]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
    rw [hpre, measure_preimage_add_right]
  have hpiece2 : (volume.restrict (Ico s 1)).map (fun r : ℝ ↦ Int.fract (r - c)) =
      volume.restrict (Ico (0 : ℝ) (1 - s)) := by
    have hcongr : (volume.restrict (Ico s 1)).map (fun r : ℝ ↦ Int.fract (r - c)) =
        (volume.restrict (Ico s 1)).map (fun r : ℝ ↦ r + (-s)) := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
      have hfl : ⌊r - c⌋ = -q := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hr.1, hr.2, hc_eq]
      rw [Int.fract, hfl]; push_cast; linarith [hc_eq]
    rw [hcongr]
    ext A hA
    rw [Measure.map_apply (measurable_add_const _) hA,
      Measure.restrict_apply ((measurable_add_const _) hA), Measure.restrict_apply hA]
    have hpre : (fun r : ℝ ↦ r + (-s)) ⁻¹' A ∩ Ico s 1 =
        (fun r : ℝ ↦ r + (-s)) ⁻¹' (A ∩ Ico (0 : ℝ) (1 - s)) := by
      ext r; simp only [mem_inter_iff, mem_preimage, mem_Ico]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
    rw [hpre, measure_preimage_add_right]
  calc
    (volume.restrict (Ico (0 : ℝ) 1)).map (fun r : ℝ ↦ Int.fract (r - c))
        = (volume.restrict (Ico (0 : ℝ) s ∪ Ico s 1)).map (fun r : ℝ ↦ Int.fract (r - c)) := by
          rw [← hunion]
    _ = (volume.restrict (Ico (0 : ℝ) s) + volume.restrict (Ico s 1)).map
          (fun r : ℝ ↦ Int.fract (r - c)) := by
          rw [Measure.restrict_union hdisj measurableSet_Ico]
    _ = volume.restrict (Ico (1 - s) 1) + volume.restrict (Ico (0 : ℝ) (1 - s)) := by
          rw [Measure.map_add _ _ hmeas_f, hpiece1, hpiece2]
    _ = volume.restrict (Ico (0 : ℝ) (1 - s)) + volume.restrict (Ico (1 - s) 1) := add_comm _ _
    _ = volume.restrict (Ico (0 : ℝ) (1 - s) ∪ Ico (1 - s) 1) :=
          (Measure.restrict_union hdisj2 measurableSet_Ico).symm
    _ = volume.restrict (Ico (0 : ℝ) 1) := by rw [← hunion2]

/-- Fractional translation `u ↦ Int.fract (u * m - c * m) / m` preserves the uniform measure on
`[0, 1 / m)`. -/
theorem map_fract_sub_shifted_measure {m : ℕ} (hm : 0 < m) (c : ℝ) :
    (ENNReal.ofReal (m : ℝ) • volume.restrict (Ico (0 : ℝ) (m : ℝ)⁻¹)).map
        (fun u : ℝ ↦ Int.fract (u * (m : ℝ) - c * (m : ℝ)) / (m : ℝ)) =
      ENNReal.ofReal (m : ℝ) • volume.restrict (Ico (0 : ℝ) (m : ℝ)⁻¹) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let μu : Measure ℝ := ENNReal.ofReal (m : ℝ) • volume.restrict (Ico (0 : ℝ) (m : ℝ)⁻¹)
  have hmul_map : μu.map (fun u : ℝ ↦ u * (m : ℝ)) = volume.restrict (Ico (0 : ℝ) 1) := by
    ext A hA
    rw [Measure.map_apply (measurable_mul_const _) hA]
    simp only [μu, smul_apply, smul_eq_mul, Measure.restrict_apply ((measurable_mul_const _) hA),
      Measure.restrict_apply hA]
    have hpre : (fun u : ℝ ↦ u * (m : ℝ)) ⁻¹' A ∩ Ico (0 : ℝ) (m : ℝ)⁻¹ =
        (fun u : ℝ ↦ (m : ℝ) * u) ⁻¹' (A ∩ Ico (0 : ℝ) 1) := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Ico, mul_comm u (m : ℝ)]
      have hlt_iff : (m : ℝ) * u < 1 ↔ u < (m : ℝ)⁻¹ := by
        rw [← lt_div_iff₀' hmR, one_div]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, mul_nonneg hmR.le h2, hlt_iff.mpr h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, nonneg_of_mul_nonneg_right h2 hmR, hlt_iff.mp h3⟩
    rw [hpre, Real.volume_preimage_mul_left hmR.ne', abs_of_pos (inv_pos.mpr hmR), ← mul_assoc,
      ← ENNReal.ofReal_mul hmR.le, mul_inv_cancel₀ hmR.ne', ENNReal.ofReal_one, one_mul]
  have hdiv_map : (volume.restrict (Ico (0 : ℝ) 1)).map (fun v : ℝ ↦ v / (m : ℝ)) = μu := by
    rw [← hmul_map, Measure.map_map (measurable_div_const _) (measurable_mul_const _)]
    have hid : (fun v : ℝ ↦ v / (m : ℝ)) ∘ (fun u : ℝ ↦ u * (m : ℝ)) = id := by
      ext u; simp [mul_div_cancel_right₀ _ hmR.ne']
    rw [hid, Measure.map_id]
  have hfr : Measurable (fun r : ℝ ↦ Int.fract (r - c * (m : ℝ))) :=
    (measurable_id.sub measurable_const).fract
  have hcomp : (fun u : ℝ ↦ Int.fract (u * (m : ℝ) - c * (m : ℝ)) / (m : ℝ)) =
      (fun v : ℝ ↦ v / (m : ℝ)) ∘ ((fun r : ℝ ↦ Int.fract (r - c * (m : ℝ))) ∘
        (fun u : ℝ ↦ u * (m : ℝ))) := rfl
  rw [hcomp, ← Measure.map_map (measurable_div_const _) (hfr.comp (measurable_mul_const _)),
    ← Measure.map_map hfr (measurable_mul_const _), hmul_map,
    map_fract_sub_volume_Ico (c * (m : ℝ)), hdiv_map]

/-- Bijection `Fin m × ℤ ≃ ℤ` sending `(i, j) ↦ j * m + i` (`main.tex:962, 977`). -/
@[expose] def finProdIntEquiv {m : ℕ} (hm : 0 < m) : Fin m × ℤ ≃ ℤ where
  toFun p := p.2 * (m : ℤ) + (p.1 : ℤ)
  invFun n :=
    (⟨Int.toNat (n % (m : ℤ)), by
      have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr hm
      have hnn := Int.emod_nonneg n hmZ.ne'
      have hlt := Int.emod_lt_of_pos n hmZ
      omega⟩, n / (m : ℤ))
  left_inv := fun ⟨i, j⟩ ↦ by
    have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr hm
    have hi_lt : (i : ℤ) < m := Int.ofNat_lt.mpr i.isLt
    have hmod : (j * (m : ℤ) + (i : ℤ)) % (m : ℤ) = (i : ℤ) := by
      rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg i) hi_lt]
    have hdiv : (j * (m : ℤ) + (i : ℤ)) / (m : ℤ) = j := by
      rw [Int.mul_add_ediv_right _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg i) hi_lt,
        add_zero]
    ext
    · simp [hmod]
    · exact hdiv
  right_inv n := by
    have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr hm
    have hnn := Int.emod_nonneg n hmZ.ne'
    dsimp only
    rw [Int.toNat_of_nonneg hnn, mul_comm]
    exact Int.mul_ediv_add_emod n (m : ℤ)

/-- Evaluation formula for `finProdIntEquiv`: `(i, j) ↦ j * m + i`. -/
theorem finProdIntEquiv_eq {m : ℕ} (hm : 0 < m) (p : Fin m × ℤ) :
    finProdIntEquiv hm p = p.2 * (m : ℤ) + (p.1 : ℤ) :=
  rfl

/-- Grid coordinate identity for `finProdIntEquiv`: `(j * m + i) / m = j + i / m`. -/
theorem finProdIntEquiv_div {m : ℕ} (hm : 0 < m) (p : Fin m × ℤ) :
    ((finProdIntEquiv hm p : ℤ) : ℝ) / (m : ℝ) = (p.2 : ℝ) + (p.1 : ℝ) / (m : ℝ) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simp only [finProdIntEquiv, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp [hmR.ne']

/-! ### Single-subsketch and fixed uniform-offset PCSA definitions (`main.tex:925-1003`) -/

/-- Single-subsketch probability space with uniform offset `R ~ Unif[0, 1)` independent of the
Poisson dartboard `N ~ dartboardLaw λ` (Lemma 3, `main.tex:925-954`). -/
@[expose] noncomputable def pcsaSingleMeasure (lam : ℝ) :
    Measure (ℝ × Measure (ℝ × ℝ)) :=
  (volume.restrict (Ico (0 : ℝ) 1)).prod (dartboardLaw lam)

/-- `pcsaSingleMeasure lam` is a probability measure. -/
instance instIsProbabilityMeasurePcsaSingleMeasure (lam : ℝ) :
    IsProbabilityMeasure (pcsaSingleMeasure lam) := by
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ico]⟩
  unfold pcsaSingleMeasure
  infer_instance

/-- Total PCSA `τ`-GRA under deterministic uniform offsets `R_i = i / m` (`main.tex:958, 999`). -/
@[expose] noncomputable def pcsaFixedTotalGRA (m : ℕ) (τ : ℝ) (N : Measure (ℝ × ℝ)) : ℝ :=
  ∑ i : Fin m, pcsaSubsketchGRA m i ((i : ℝ) / m) τ N

/-- Sum expansion of `pcsaFixedTotalGRA`. -/
theorem pcsaFixedTotalGRA_eq_sum (m : ℕ) (τ : ℝ) (N : Measure (ℝ × ℝ)) :
    pcsaFixedTotalGRA m τ N = ∑ i : Fin m, pcsaSubsketchGRA m i ((i : ℝ) / m) τ N :=
  rfl

/-- PCSA `τ`-GRA estimator under deterministic uniform offsets `R_i = i / m` (`main.tex:1002`). -/
@[expose] noncomputable def pcsaFixedEstimator (m : ℕ) (τ : ℝ) (N : Measure (ℝ × ℝ)) : ℝ :=
  (m : ℝ) * pcsaBiasConst τ * ((m : ℝ)⁻¹ * pcsaFixedTotalGRA m τ N) ^ (-τ⁻¹)

/-- Factored form of `pcsaFixedEstimator` separating the constant prefactor from the total GRA. -/
theorem pcsaFixedEstimator_eq_const_mul {m : ℕ} (hm : 0 < m) (τ : ℝ) (N : Measure (ℝ × ℝ)) :
    pcsaFixedEstimator m τ N =
      ((m : ℝ) * pcsaBiasConst τ * ((m : ℝ)⁻¹) ^ (-τ⁻¹)) *
        (pcsaFixedTotalGRA m τ N) ^ (-τ⁻¹) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnn : 0 ≤ pcsaFixedTotalGRA m τ N :=
    Finset.sum_nonneg fun i _ ↦ pcsaSubsketchGRA_nonneg m i _ τ N
  unfold pcsaFixedEstimator
  rw [Real.mul_rpow (inv_nonneg.mpr hmR.le) hnn]
  ring

/-! ### Lemma 3 (`main.tex:941-944`): Single PCSA subsketch is `τ`-scale-invariant -/

/-- Lemma 3 (`main.tex:941-944`): for any `m`, column `i : Fin m`, and `τ > 0`, the single-subsketch
PCSA `τ`-GRA `A_{λ;τ}` with random offset `R ~ Unif[0, 1)` is `τ`-scale-invariant. -/
theorem pcsa_subsketch_isTauScaleInvariant {m : ℕ} (i : Fin m) {τ : ℝ} (hτ : 0 < τ) :
    IsTauScaleInvariant τ pcsaSingleMeasure (fun _ ω ↦ pcsaSubsketchGRA m i ω.1 τ ω.2) := by
  intro lam hlam
  let c : ℝ := Real.logb 2 lam
  let T : ℝ × Measure (ℝ × ℝ) → ℝ × Measure (ℝ × ℝ) :=
    fun ω ↦ (Int.fract (ω.1 - c), ω.2.map (scaleY lam))
  have hfr : Measurable (fun r : ℝ ↦ Int.fract (r - c)) :=
    (measurable_id.sub measurable_const).fract
  have hT_meas : Measurable T :=
    (hfr.comp measurable_fst).prodMk ((measurable_measure_map (measurable_scaleY lam)).comp
      measurable_snd)
  have hT_map : (pcsaSingleMeasure lam).map T = pcsaSingleMeasure 1 := by
    unfold pcsaSingleMeasure
    have hprod : T = Prod.map (fun r : ℝ ↦ Int.fract (r - c))
        (fun N : Measure (ℝ × ℝ) ↦ N.map (scaleY lam)) := rfl
    rw [hprod, ← Measure.map_prod_map _ _ hfr (measurable_measure_map (measurable_scaleY lam)),
      map_fract_sub_volume_Ico c]
    have hid := (identDistrib_map_scaleY_dartboardLaw hlam).map_eq
    rw [Measure.map_id] at hid
    rw [hid]
  -- Exact pointwise algebraic identity: `A(r, N) = lam ^ (-τ) * A(T(r, N))`
  have halg : ∀ ω : ℝ × Measure (ℝ × ℝ),
      pcsaSubsketchGRA m i ω.1 τ ω.2 =
        lam ^ (-τ) * pcsaSubsketchGRA m i (T ω).1 τ (T ω).2 := by
    intro ⟨r, N⟩
    let k : ℤ := ⌊r - c⌋
    let r' : ℝ := Int.fract (r - c)
    have hr_eq : r - c = (k : ℝ) + r' := (Int.floor_add_fract (r - c)).symm
    have hlam2 : (2 : ℝ) ^ c = lam := Real.rpow_logb two_pos one_lt_two.ne' hlam
    have hcell_pre : ∀ j : ℤ,
        scaleY lam ⁻¹' (dartboardCell m i r' (j + k)) = dartboardCell m i r j :=
      preimage_scaleY_dartboardCell i hlam hlam2 hr_eq
    exact pcsaSubsketchGRA_map_of_preimage (measurable_scaleY lam) hlam2 hr_eq.symm hcell_pre N
  have hsupp : ∀ᵐ r ∂(volume.restrict (Ico (0 : ℝ) 1)), 0 ≤ r + 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr; linarith [hr.1]
  have hm_lam : AEMeasurable (fun ω : ℝ × Measure (ℝ × ℝ) ↦ pcsaSubsketchGRA m i ω.1 τ ω.2)
      (pcsaSingleMeasure lam) := by
    unfold pcsaSingleMeasure
    simpa only [add_zero] using aemeasurable_pcsaSubsketchGRA_prod i 0 hlam hτ hsupp
  have hm_1 : AEMeasurable (fun ω : ℝ × Measure (ℝ × ℝ) ↦ pcsaSubsketchGRA m i ω.1 τ ω.2)
      (pcsaSingleMeasure 1) := by
    unfold pcsaSingleMeasure
    simpa only [add_zero] using aemeasurable_pcsaSubsketchGRA_prod i 0 one_pos hτ hsupp
  have hm_rhs : AEMeasurable (fun ω ↦ lam ^ (-τ) * pcsaSubsketchGRA m i ω.1 τ ω.2)
      (pcsaSingleMeasure 1) := (measurable_const_mul _).comp_aemeasurable hm_1
  refine ⟨hm_lam, hm_rhs, ?_⟩
  have hfun : (fun ω : ℝ × Measure (ℝ × ℝ) ↦ pcsaSubsketchGRA m i ω.1 τ ω.2) =
      (fun ω ↦ lam ^ (-τ) * pcsaSubsketchGRA m i ω.1 τ ω.2) ∘ T := funext halg
  calc
    (pcsaSingleMeasure lam).map (fun ω : ℝ × Measure (ℝ × ℝ) ↦ pcsaSubsketchGRA m i ω.1 τ ω.2)
        = (pcsaSingleMeasure lam).map
            ((fun ω ↦ lam ^ (-τ) * pcsaSubsketchGRA m i ω.1 τ ω.2) ∘ T) := by
          rw [hfun]
    _ = ((pcsaSingleMeasure lam).map T).map
          (fun ω ↦ lam ^ (-τ) * pcsaSubsketchGRA m i ω.1 τ ω.2) := by
          rw [← AEMeasurable.map_map_of_aemeasurable (by rwa [hT_map]) hT_meas.aemeasurable]
    _ = (pcsaSingleMeasure 1).map (fun ω ↦ lam ^ (-τ) * pcsaSubsketchGRA m i ω.1 τ ω.2) := by
          rw [hT_map]

/-! ### Proposition 2 (`prop:pcsa`, `main.tex:965-971`) -/

/-- Uniform `O(1/m)` bounds for the shifted uniform-offset PCSA mean and sum of variances across
all `λ > 0`, `τ > 0`, `m > 0`, and shift `θ : ℝ`. -/
private lemma prop_pcsa_shifted_bounds {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    {m : ℕ} (hm : 0 < m) (θ : ℝ) :
    |(m : ℝ) ^ (-1 - τ) *
        (∑ i : Fin m, ∫ N, pcsaSubsketchGRA m i (θ + (i : ℝ) / m) τ N ∂(dartboardLaw lam)) -
      lam ^ (-τ) * (Real.Gamma τ / Real.log 2)| ≤ 2 * psiPeak lam τ / m ∧
    |(m : ℝ) ^ (-1 - 2 * τ) *
        (∑ i : Fin m, variance (pcsaSubsketchGRA m i (θ + (i : ℝ) / m) τ) (dartboardLaw lam)) -
      lam ^ (-(2 * τ)) * ((1 - (2 : ℝ) ^ (-(2 * τ))) * Real.Gamma (2 * τ) / Real.log 2)| ≤
      2 * (psiPeak lam (2 * τ) + psiPeak (2 * lam) (2 * τ)) / m := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2log : (2 : ℝ) ^ (-Real.logb 2 (m : ℝ)) = (m : ℝ)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos one_lt_two.ne' hmR]
  -- Helper: reindex `m ^ (-1 - α) * ∑_i ∑'_j exp(-c m⁻¹ 2^{-(j + θ + i/m)}) 2^{-(j + θ + i/m) α}`
  have hreindex : ∀ (c α : ℝ) (_hc : 0 < c) (_hα : 0 < α),
      (m : ℝ) ^ (-1 - α) *
          (∑ i : Fin m, ∑' j : ℤ,
            Real.exp (-(c * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)))) *
              (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * α)) =
        (m : ℝ)⁻¹ * ∑' n : ℤ,
          Real.exp (-(c * (2 : ℝ) ^ (-((n : ℝ) / m + (θ + Real.logb 2 m))))) *
            (2 : ℝ) ^ (-(α * ((n : ℝ) / m + (θ + Real.logb 2 m)))) := by
    intro c α hc hα
    let g : ℤ → ℝ := fun n ↦
      Real.exp (-(c * (2 : ℝ) ^ (-((n : ℝ) / m + (θ + Real.logb 2 m))))) *
        (2 : ℝ) ^ (-(α * ((n : ℝ) / m + (θ + Real.logb 2 m))))
    have hg_sum : Summable g := (summable_and_abs_psi_riemannSum_le hc hα hm _).1
    have hprod_sum : Summable (fun p : Fin m × ℤ ↦ g (finProdIntEquiv hm p)) :=
      hg_sum.comp_injective (finProdIntEquiv hm).injective
    have hcol_sum : ∀ i : Fin m, Summable (fun j : ℤ ↦ g (finProdIntEquiv hm (i, j))) := fun i ↦
      hprod_sum.comp_injective (i := fun j : ℤ ↦ (i, j)) fun a b hab ↦ by
        simpa only [Prod.mk.injEq, true_and] using hab
    have heq_tsum : ∑' n : ℤ, g n = ∑ i : Fin m, ∑' j : ℤ, g (finProdIntEquiv hm (i, j)) := by
      rw [← (finProdIntEquiv hm).tsum_eq g, hprod_sum.tsum_prod' hcol_sum, tsum_fintype]
    have hterm_eq : ∀ (i : Fin m) (j : ℤ),
        g (finProdIntEquiv hm (i, j)) = (m : ℝ) ^ (-α) *
          (Real.exp (-(c * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)))) *
            (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * α)) := by
      intro i j
      simp only [g, finProdIntEquiv_div hm (i, j)]
      have he1 : (2 : ℝ) ^ (-((j : ℝ) + (i : ℝ) / m + (θ + Real.logb 2 m))) =
          (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)) := by
        have h : -((j : ℝ) + (i : ℝ) / m + (θ + Real.logb 2 m)) =
            -Real.logb 2 m + (-(j : ℝ) - (θ + (i : ℝ) / m)) := by ring
        rw [h, Real.rpow_add two_pos, h2log]
      have he2 : (2 : ℝ) ^ (-(α * ((j : ℝ) + (i : ℝ) / m + (θ + Real.logb 2 m)))) =
          (m : ℝ) ^ (-α) * (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * α) := by
        have h : -(α * ((j : ℝ) + (i : ℝ) / m + (θ + Real.logb 2 m))) =
            (-Real.logb 2 m) * α + (-((j : ℝ) + (θ + (i : ℝ) / m)) * α) := by ring
        rw [h, Real.rpow_add two_pos, Real.rpow_mul zero_le_two, h2log, Real.inv_rpow hmR.le,
          Real.rpow_neg hmR.le]
      rw [he1, he2, mul_assoc]; ring
    rw [heq_tsum]
    simp_rw [hterm_eq, tsum_mul_left, ← Finset.mul_sum]
    have hm_split : (m : ℝ) ^ (-1 - α) = (m : ℝ)⁻¹ * (m : ℝ) ^ (-α) := by
      rw [sub_eq_add_neg, Real.rpow_add hmR, Real.rpow_neg_one]
    rw [hm_split, mul_assoc]
  constructor
  · have hint_i : ∀ i : Fin m, ∫ N, pcsaSubsketchGRA m i (θ + (i : ℝ) / m) τ N ∂(dartboardLaw lam) =
        ∑' j : ℤ, Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)))) *
          (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * τ) := fun i ↦
      (ae_summable_and_integral_pcsaSubsketchGRA i (θ + (i : ℝ) / m) hlam hτ).2.2
    simp_rw [hint_i]
    rw [hreindex lam τ hlam hτ]
    have h := (summable_and_abs_psi_riemannSum_le hlam hτ hm (θ + Real.logb 2 m)).2
    rwa [mul_div_assoc] at h
  · have hvar_i : ∀ i : Fin m,
        variance (pcsaSubsketchGRA m i (θ + (i : ℝ) / m) τ) (dartboardLaw lam) =
          (∑' j : ℤ, Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)))) *
              (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * (2 * τ))) -
          (∑' j : ℤ, Real.exp (-(2 * lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)))) *
              (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * (2 * τ))) := by
      intro i
      rw [(memLp2_and_variance_pcsaSubsketchGRA i (θ + (i : ℝ) / m) hlam hτ).2]
      have hs1 : Summable (fun j : ℤ ↦
          Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)))) *
            (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * (2 * τ))) := by
        have h := (summable_and_le_psi_col_sum hlam (by positivity : 0 < 2 * τ) hm
          (θ + (i : ℝ) / m)).1
        refine (h.mul_left ((m : ℝ) ^ (2 * τ))).congr fun j ↦ ?_
        have hcan : (m : ℝ) ^ (2 * τ) * (m : ℝ) ^ (-(2 * τ)) = 1 := by
          rw [← Real.rpow_add hmR, add_neg_cancel, Real.rpow_zero]
        calc
          (m : ℝ) ^ (2 * τ) *
              (Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)))) *
                ((m : ℝ) ^ (-(2 * τ)) * (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * (2 * τ))))
              = ((m : ℝ) ^ (2 * τ) * (m : ℝ) ^ (-(2 * τ))) *
                  (Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)))) *
                    (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * (2 * τ))) := by ring
          _ = Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)))) *
                (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * (2 * τ)) := by rw [hcan, one_mul]
      have hs2 : Summable (fun j : ℤ ↦
          Real.exp (-(2 * lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)))) *
            (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * (2 * τ))) := by
        have h := (summable_and_le_psi_col_sum (by positivity : 0 < 2 * lam)
          (by positivity : 0 < 2 * τ) hm (θ + (i : ℝ) / m)).1
        refine (h.mul_left ((m : ℝ) ^ (2 * τ))).congr fun j ↦ ?_
        have hcan : (m : ℝ) ^ (2 * τ) * (m : ℝ) ^ (-(2 * τ)) = 1 := by
          rw [← Real.rpow_add hmR, add_neg_cancel, Real.rpow_zero]
        calc
          (m : ℝ) ^ (2 * τ) *
              (Real.exp (-(2 * lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)))) *
                ((m : ℝ) ^ (-(2 * τ)) * (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * (2 * τ))))
              = ((m : ℝ) ^ (2 * τ) * (m : ℝ) ^ (-(2 * τ))) *
                  (Real.exp (-(2 * lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)))) *
                    (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * (2 * τ))) := by ring
          _ = Real.exp (-(2 * lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - (θ + (i : ℝ) / m)))) *
                (2 : ℝ) ^ (-((j : ℝ) + (θ + (i : ℝ) / m)) * (2 * τ)) := by rw [hcan, one_mul]
      rw [← hs1.tsum_sub hs2]
      refine tsum_congr fun j ↦ by ring
    simp_rw [hvar_i]
    rw [Finset.sum_sub_distrib, mul_sub,
      hreindex lam (2 * τ) hlam (by positivity),
      hreindex (2 * lam) (2 * τ) (by positivity) (by positivity)]
    have h1 := (summable_and_abs_psi_riemannSum_le hlam (by positivity : 0 < 2 * τ) hm
      (θ + Real.logb 2 m)).2
    have h2 := (summable_and_abs_psi_riemannSum_le (by positivity : 0 < 2 * lam)
      (by positivity : 0 < 2 * τ) hm (θ + Real.logb 2 m)).2
    have hlim_eq : lam ^ (-(2 * τ)) * Real.Gamma (2 * τ) / Real.log 2 -
        (2 * lam) ^ (-(2 * τ)) * Real.Gamma (2 * τ) / Real.log 2 =
        lam ^ (-(2 * τ)) * ((1 - (2 : ℝ) ^ (-(2 * τ))) * Real.Gamma (2 * τ) / Real.log 2) := by
      rw [Real.mul_rpow zero_le_two hlam.le]; ring
    rw [← hlim_eq]
    have htri : ∀ a b c d : ℝ, |(a - b) - (c - d)| ≤ |a - c| + |b - d| := fun a b c d ↦ by
      rw [show (a - b) - (c - d) = (a - c) - (b - d) by ring]
      exact abs_sub _ _
    calc
      _ ≤ _ := htri _ _ _ _
      _ ≤ 2 * psiPeak lam (2 * τ) / m + 2 * psiPeak (2 * lam) (2 * τ) / m := add_le_add h1 h2
      _ = 2 * (psiPeak lam (2 * τ) + psiPeak (2 * lam) (2 * τ)) / m := by ring

/-- Proposition 2 (`prop:pcsa`, `main.tex:965-971`): under uniform offsetting `R_i = i / m` at
cardinality `λ = 1`, for every `τ > 0`,
`m^{-1-τ} ∑_i 𝔼[A_{1;τ}^{(i)}] → Γ(τ) / log 2` and
`m^{-1-2τ} ∑_i Var(A_{1;τ}^{(i)}) → (1 - 2^{-2τ}) Γ(2τ) / log 2`. -/
theorem prop_pcsa {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-1 - τ) *
        ∑ i : Fin m, ∫ N, pcsaSubsketchGRA m i ((i : ℝ) / m) τ N ∂(dartboardLaw 1))
      atTop (𝓝 (Real.Gamma τ / Real.log 2)) ∧
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-1 - 2 * τ) *
        ∑ i : Fin m, variance (pcsaSubsketchGRA m i ((i : ℝ) / m) τ) (dartboardLaw 1))
      atTop (𝓝 ((1 - (2 : ℝ) ^ (-(2 * τ))) * Real.Gamma (2 * τ) / Real.log 2)) := by
  have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hinv.const_mul (2 * psiPeak 1 τ))
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hb := (prop_pcsa_shifted_bounds one_pos hτ (by omega : 0 < m) 0).1
    simpa [Real.norm_eq_abs, Real.one_rpow, div_eq_mul_inv] using hb
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hinv.const_mul (2 * (psiPeak 1 (2 * τ) + psiPeak 2 (2 * τ))))
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hb := (prop_pcsa_shifted_bounds one_pos hτ (by omega : 0 < m) 0).2
    simpa [Real.norm_eq_abs, Real.one_rpow, div_eq_mul_inv] using hb

/-! ### Unified shifted-sequence delta-method theorem for PCSA -/

/-- PCSA `τ`-GRA estimator for uniform offsets shifted by a deterministic `θ : ℝ`. -/
@[expose] noncomputable def pcsaOffsetEstimator (m : ℕ) (θ τ : ℝ) (N : Measure (ℝ × ℝ)) : ℝ :=
  (m : ℝ) * pcsaBiasConst τ *
    ((m : ℝ)⁻¹ * ∑ i : Fin m, pcsaSubsketchGRA m i (θ + (i : ℝ) / m) τ N) ^ (-τ⁻¹)

/-- Nonnegativity of `pcsaOffsetEstimator` for any `τ > 0`. -/
theorem pcsaOffsetEstimator_nonneg (m : ℕ) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (N : Measure (ℝ × ℝ)) :
    0 ≤ pcsaOffsetEstimator m θ τ N := by
  unfold pcsaOffsetEstimator
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (pcsaBiasConst_pos hτ).le)
    (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (Finset.sum_nonneg fun i _ ↦ pcsaSubsketchGRA_nonneg m i _ τ N)) _)

/-- Algebraic rewrite of `pcsaOffsetEstimator` as `pcsaBiasConst τ * tGRAEstimatorStar` on the
rescaled subsketches `X_i = m ^ (-τ) * A_i`. -/
theorem pcsaOffsetEstimator_eq {m : ℕ} (hm : 0 < m) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (N : Measure (ℝ × ℝ)) :
    pcsaOffsetEstimator m θ τ N =
      pcsaBiasConst τ *
        tGRAEstimatorStar m τ
          (fun i N' ↦ (m : ℝ) ^ (-τ) * pcsaSubsketchGRA m i (θ + (i : ℝ) / m) τ N') N := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [tGRAEstimatorStar_const_mul (Real.rpow_pos_of_pos hmR (-τ)).le
    fun i ↦ pcsaSubsketchGRA_nonneg m i _ τ N, ← Real.rpow_mul hmR.le]
  have hexp : -τ * -τ⁻¹ = 1 := by field_simp [hτ.ne']
  rw [hexp, Real.rpow_one]
  unfold pcsaOffsetEstimator
  change (m : ℝ) * pcsaBiasConst τ *
      tGRAEstimatorStar m τ (fun i N' ↦ pcsaSubsketchGRA m i (θ + (i : ℝ) / m) τ N') N =
    pcsaBiasConst τ * ((m : ℝ) *
      tGRAEstimatorStar m τ (fun i N' ↦ pcsaSubsketchGRA m i (θ + (i : ℝ) / m) τ N') N)
  ring

/-- Unified asymptotic unbiasedness, limiting normalized relative variance `pcsaLimVar τ`, and
`o(m^{-1/2})` bias rate for ANY sequence of shifts `u : ℕ → ℝ`. -/
theorem pcsa_seq_asymp {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (u : ℕ → ℝ) :
    Tendsto (fun m : ℕ ↦ ∫ N, pcsaOffsetEstimator m (u m) τ N ∂(dartboardLaw lam))
      atTop (𝓝 lam) ∧
    Tendsto (fun m : ℕ ↦ (m : ℝ) * lam ^ (-2 : ℝ) *
        variance (pcsaOffsetEstimator m (u m) τ) (dartboardLaw lam))
      atTop (𝓝 (pcsaLimVar τ)) ∧
    Tendsto (fun m : ℕ ↦ (m : ℝ) *
        (∫ N, pcsaOffsetEstimator m (u m) τ N ∂(dartboardLaw lam) - lam) ^ 2)
      atTop (𝓝 0) := by
  let X : ∀ m : ℕ, Fin m → Measure (ℝ × ℝ) → ℝ :=
    fun m i N ↦ (m : ℝ) ^ (-τ) * pcsaSubsketchGRA m i (u m + (i : ℝ) / m) τ N
  let μ : ℝ := lam ^ (-τ) * (Real.Gamma τ / Real.log 2)
  let σsq : ℝ := lam ^ (-(2 * τ)) *
    ((1 - (2 : ℝ) ^ (-(2 * τ))) * Real.Gamma (2 * τ) / Real.log 2)
  have hG_pos : 0 < Real.Gamma τ := Real.Gamma_pos_of_pos hτ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hμ_pos : 0 < μ := by positivity
  have hX_meas : ∀ m (i : Fin m), AEMeasurable (X m i) (dartboardLaw lam) := fun m i ↦
    ((measurable_const_mul _).comp (measurable_pcsaSubsketchGRA m i _ hτ)).aemeasurable
  have hX_pos : ∀ m (i : Fin m), ∀ᵐ N ∂(dartboardLaw lam), 0 < X m i N := fun m i ↦ by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
    filter_upwards [ae_pos_pcsaSubsketchGRA i (u m + (i : ℝ) / m) hlam hτ] with N hN
    exact mul_pos (Real.rpow_pos_of_pos hmR _) hN
  have hX_indep : ∀ m, iIndepFun (X m) (dartboardLaw lam) := fun m ↦
    (iIndepFun_pcsaSubsketchGRA m (fun i ↦ u m + (i : ℝ) / m) hτ).comp
      (fun _ x ↦ (m : ℝ) ^ (-τ) * x) (fun _ ↦ measurable_const_mul _)
  have hX_L2 : ∀ m (i : Fin m), MemLp (X m i) 2 (dartboardLaw lam) := fun m i ↦
    (memLp2_and_variance_pcsaSubsketchGRA i _ hlam hτ).1.const_mul _
  have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hμ_rate : ∀ m : ℕ, 0 < m →
      |(m : ℝ)⁻¹ * ∑ i : Fin m, ∫ N, X m i N ∂(dartboardLaw lam) - μ| ≤
        2 * psiPeak lam τ / m := by
    intro m hm
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hb := (prop_pcsa_shifted_bounds hlam hτ hm (u m)).1
    have heq : (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ N, X m i N ∂(dartboardLaw lam) =
        (m : ℝ) ^ (-1 - τ) *
          ∑ i : Fin m, ∫ N, pcsaSubsketchGRA m i (u m + (i : ℝ) / m) τ N ∂(dartboardLaw lam) := by
      simp_rw [X, integral_const_mul, ← Finset.mul_sum]
      rw [← mul_assoc, sub_eq_add_neg, Real.rpow_add hmR, Real.rpow_neg_one]
    rwa [heq]
  have hmean : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ N, X m i N ∂(dartboardLaw lam))
      atTop (𝓝 μ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hinv.const_mul (2 * psiPeak lam τ))
    filter_upwards [eventually_ge_atTop 1] with m hm
    simpa [Real.norm_eq_abs, div_eq_mul_inv] using hμ_rate m (by omega)
  have hvar : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, variance (X m i) (dartboardLaw lam))
      atTop (𝓝 σsq) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hinv.const_mul (2 * (psiPeak lam (2 * τ) + psiPeak (2 * lam) (2 * τ))))
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hb := (prop_pcsa_shifted_bounds hlam hτ (by omega : 0 < m) (u m)).2
    have heq : (m : ℝ)⁻¹ * ∑ i : Fin m, variance (X m i) (dartboardLaw lam) =
        (m : ℝ) ^ (-1 - 2 * τ) * ∑ i : Fin m,
          variance (pcsaSubsketchGRA m i (u m + (i : ℝ) / m) τ) (dartboardLaw lam) := by
      have hterm : ∀ i : Fin m, variance (X m i) (dartboardLaw lam) =
          (m : ℝ) ^ (-(2 * τ)) *
            variance (pcsaSubsketchGRA m i (u m + (i : ℝ) / m) τ) (dartboardLaw lam) := fun i ↦ by
        simp only [X]
        rw [variance_const_mul ((m : ℝ) ^ (-τ))
          (pcsaSubsketchGRA m i (u m + (i : ℝ) / m) τ), ← Real.rpow_natCast,
          ← Real.rpow_mul hmR.le]
        congr 2; push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← mul_assoc, sub_eq_add_neg, Real.rpow_add hmR, Real.rpow_neg_one]
    simpa [Real.norm_eq_abs, heq, σsq, div_eq_mul_inv] using hb
  obtain ⟨Cneg, _, hCneg⟩ := pcsaSubsketchGRA_neg_moment_bound hlam hτ
  have hneg_mom : ∃ α : ℝ, 0 < α ∧ ∃ C_neg : ℝ, ∀ m (i : Fin m),
      Integrable (fun N ↦ (X m i N) ^ (-α)) (dartboardLaw lam) ∧
        ∫ N, (X m i N) ^ (-α) ∂(dartboardLaw lam) ≤ C_neg :=
    ⟨(2 * τ)⁻¹, by positivity, Cneg, fun m i ↦ hCneg i (u m + (i : ℝ) / m)⟩
  obtain ⟨C4, hC4_pos, hC4⟩ := pcsaSubsketchGRA_fourth_moment_bound hlam hτ
  have hsq_le : ∀ m (i : Fin m), ∫ N, (X m i N) ^ 2 ∂(dartboardLaw lam) ≤ 1 + C4 := by
    intro m i
    have h4i := (hC4 i (u m + (i : ℝ) / m)).1
    have h2i := (hX_L2 m i).integrable_sq
    have hle : ∫ N, (X m i N) ^ 2 ∂(dartboardLaw lam) ≤
        ∫ N, (1 + (X m i N) ^ 4) ∂(dartboardLaw lam) := by
      refine integral_mono h2i ((integrable_const 1).add h4i) fun N ↦ ?_
      have hsq_nn : 0 ≤ (X m i N) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg ((X m i N) ^ 2 - 1)]
    rw [integral_add (integrable_const 1) h4i, integral_const, probReal_univ, one_smul] at hle
    linarith [(hC4 i (u m + (i : ℝ) / m)).2]
  have hsq_bdd : ∃ C_sq : ℝ, 0 < C_sq ∧ ∀ m : ℕ, 0 < m →
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ N, (X m i N) ^ 2 ∂(dartboardLaw lam) ≤ C_sq := by
    refine ⟨1 + C4, by positivity, fun m hm ↦ ?_⟩
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    calc
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ N, (X m i N) ^ 2 ∂(dartboardLaw lam)
          ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (1 + C4) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsq_le m i)
              (inv_nonneg.mpr hmR.le)
      _ = 1 + C4 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hmR.ne']
  have hUI : ∀ ε > 0, ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, 0 < m →
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ N in {N | M < |X m i N - ∫ N', X m i N' ∂(dartboardLaw lam)|},
          (X m i N - ∫ N', X m i N' ∂(dartboardLaw lam)) ^ 2 ∂(dartboardLaw lam) ≤ ε := by
    intro ε hε
    let C4' : ℝ := 8 * C4 + 8 * (1 + C4) ^ 2
    have hC4'_pos : 0 < C4' := by positivity
    let M : ℝ := Real.sqrt (C4' / ε) + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨M, hM_pos, fun m hm ↦ ?_⟩
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hterm_le : ∀ i : Fin m,
        ∫ N in {N | M < |X m i N - ∫ N', X m i N' ∂(dartboardLaw lam)|},
          (X m i N - ∫ N', X m i N' ∂(dartboardLaw lam)) ^ 2 ∂(dartboardLaw lam) ≤ ε := by
      intro i
      set μi := ∫ N', X m i N' ∂(dartboardLaw lam)
      have hμi_sq : μi ^ 2 ≤ 1 + C4 := by
        have hv : 0 ≤ variance (X m i) (dartboardLaw lam) := variance_nonneg _ _
        rw [variance_eq_sub (hX_L2 m i)] at hv
        change 0 ≤ (∫ N, (X m i N) ^ 2 ∂(dartboardLaw lam)) - μi ^ 2 at hv
        linarith [hsq_le m i]
      have hμi4 : μi ^ 4 ≤ (1 + C4) ^ 2 := by
        have := pow_le_pow_left₀ (sq_nonneg μi) hμi_sq 2
        linarith [show (μi ^ 2) ^ 2 = μi ^ 4 by ring]
      have h4i : Integrable (fun N ↦ (X m i N) ^ 4) (dartboardLaw lam) :=
        (hC4 i (u m + (i : ℝ) / m)).1
      have hpw4 : ∀ N, (X m i N - μi) ^ 4 ≤ 8 * (X m i N) ^ 4 + 8 * μi ^ 4 := fun N ↦ by
        have h1 : (X m i N - μi) ^ 2 ≤ 2 * (X m i N) ^ 2 + 2 * μi ^ 2 := by
          nlinarith [sq_nonneg (X m i N + μi)]
        have h2 : (X m i N - μi) ^ 4 ≤ (2 * (X m i N) ^ 2 + 2 * μi ^ 2) ^ 2 := by
          have := pow_le_pow_left₀ (sq_nonneg (X m i N - μi)) h1 2
          linarith [show ((X m i N - μi) ^ 2) ^ 2 = (X m i N - μi) ^ 4 by ring]
        have h3 : (2 * (X m i N) ^ 2 + 2 * μi ^ 2) ^ 2 ≤ 8 * (X m i N) ^ 4 + 8 * μi ^ 4 := by
          have := sq_nonneg ((X m i N) ^ 2 - μi ^ 2)
          linarith [show 8 * (X m i N) ^ 4 + 8 * μi ^ 4 - (2 * (X m i N) ^ 2 + 2 * μi ^ 2) ^ 2 =
            4 * ((X m i N) ^ 2 - μi ^ 2) ^ 2 by ring]
        exact h2.trans h3
      have hdom4 : Integrable (fun N ↦ 8 * (X m i N) ^ 4 + 8 * μi ^ 4) (dartboardLaw lam) :=
        (h4i.const_mul 8).add (integrable_const (8 * μi ^ 4))
      have hW4_int : Integrable (fun N ↦ (X m i N - μi) ^ 4) (dartboardLaw lam) :=
        hdom4.mono' (((hX_L2 m i).aestronglyMeasurable.sub aestronglyMeasurable_const).pow 4)
          (Eventually.of_forall fun N ↦ by
            rw [Real.norm_of_nonneg (by positivity)]; exact hpw4 N)
      have hW4_le : ∫ N, (X m i N - μi) ^ 4 ∂(dartboardLaw lam) ≤ C4' := by
        have hle := integral_mono hW4_int hdom4 hpw4
        rw [integral_add (h4i.const_mul 8) (integrable_const (8 * μi ^ 4)), integral_const_mul,
          integral_const, probReal_univ, one_smul] at hle
        have := (hC4 i (u m + (i : ℝ) / m)).2
        simp only [C4']; linarith
      have hW2_int : Integrable (fun N ↦ (X m i N - μi) ^ 2) (dartboardLaw lam) :=
        ((hX_L2 m i).sub (memLp_const μi)).integrable_sq
      have hM_sq : C4' / ε ≤ M ^ 2 := by
        have h1 : Real.sqrt (C4' / ε) ≤ M := by simp only [M]; linarith
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (div_nonneg hC4'_pos.le hε.le)] at h2
      have hS_meas : MeasurableSet {N : Measure (ℝ × ℝ) | M < |X m i N - μi|} :=
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp
            (((measurable_const_mul _).comp (measurable_pcsaSubsketchGRA m i _ hτ)).sub
              measurable_const))
      calc
        ∫ N in {N | M < |X m i N - μi|}, (X m i N - μi) ^ 2 ∂(dartboardLaw lam)
            ≤ ∫ N in {N | M < |X m i N - μi|},
                M ^ (-2 : ℝ) * (X m i N - μi) ^ 4 ∂(dartboardLaw lam) := by
              refine setIntegral_mono_on hW2_int.integrableOn (hW4_int.const_mul _).integrableOn
                hS_meas fun N hN ↦ ?_
              have hMlt : M < |X m i N - μi| := hN
              have hsq_lt : M ^ 2 ≤ (X m i N - μi) ^ 2 := by
                have := pow_le_pow_left₀ hM_pos.le hMlt.le 2
                rwa [sq_abs] at this
              have hMneg : M ^ (-2 : ℝ) = (M ^ 2)⁻¹ := by
                rw [Real.rpow_neg hM_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]
              rw [hMneg, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hM_pos 2)]
              nlinarith [sq_nonneg (X m i N - μi)]
        _ ≤ ∫ N, M ^ (-2 : ℝ) * (X m i N - μi) ^ 4 ∂(dartboardLaw lam) :=
              setIntegral_le_integral (hW4_int.const_mul _)
                (Eventually.of_forall fun N ↦ mul_nonneg (Real.rpow_pos_of_pos hM_pos _).le
                  (by positivity))
        _ = (M ^ 2)⁻¹ * ∫ N, (X m i N - μi) ^ 4 ∂(dartboardLaw lam) := by
              rw [integral_const_mul, Real.rpow_neg hM_pos.le,
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ (M ^ 2)⁻¹ * C4' := mul_le_mul_of_nonneg_left hW4_le (inv_nonneg.mpr (sq_nonneg M))
        _ ≤ ε := by
              rw [inv_mul_le_iff₀ (pow_pos hM_pos 2)]
              have := (div_le_iff₀ hε).mp hM_sq
              linarith
    calc
      (m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ N in {N | M < |X m i N - ∫ N', X m i N' ∂(dartboardLaw lam)|},
            (X m i N - ∫ N', X m i N' ∂(dartboardLaw lam)) ^ 2 ∂(dartboardLaw lam)
          ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, ε :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i)
              (inv_nonneg.mpr hmR.le)
      _ = ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hmR.ne']
  have hdelta := asymp_indep_array hτ hμ_pos hX_meas hX_pos hX_indep hX_L2
    hmean hvar hneg_mom hsq_bdd hUI
  have hbias_mul_μ : pcsaBiasConst τ * μ ^ (-τ⁻¹) = lam :=
    pcsaBiasConst_mul_rpow_neg hlam hτ
  have hvar_const : (pcsaBiasConst τ) ^ 2 * lam ^ (-2 : ℝ) *
      (τ⁻¹ ^ 2 * μ ^ (-2 * τ⁻¹ - 2) * σsq) = pcsaLimVar τ := by
    have hc_pos : 0 < Real.Gamma τ / Real.log 2 := div_pos hG_pos hlog2_pos
    have hbc2 : (pcsaBiasConst τ) ^ 2 = (Real.Gamma τ / Real.log 2) ^ (2 * τ⁻¹) :=
      pcsaBiasConst_sq hτ
    have hμpow : μ ^ (-2 * τ⁻¹ - 2) =
        lam ^ (2 + 2 * τ) * (Real.Gamma τ / Real.log 2) ^ (-2 * τ⁻¹ - 2) := by
      simp only [μ]
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hlam _).le hc_pos.le, ← Real.rpow_mul hlam.le]
      congr 2; field_simp [hτ.ne']; ring
    rw [hbc2, hμpow]
    simp only [σsq]
    have hlam_can : lam ^ (-2 : ℝ) * lam ^ (2 + 2 * τ) * lam ^ (-(2 * τ)) = 1 := by
      rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
      have : (-2 : ℝ) + (2 + 2 * τ) + -(2 * τ) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hc_can : (Real.Gamma τ / Real.log 2) ^ (2 * τ⁻¹) *
        (Real.Gamma τ / Real.log 2) ^ (-2 * τ⁻¹ - 2) = (Real.Gamma τ / Real.log 2) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hc_pos]; congr 1; ring
    have hc_neg2 : (Real.Gamma τ / Real.log 2) ^ (-2 : ℝ) = (Real.log 2 / Real.Gamma τ) ^ 2 := by
      rw [Real.rpow_neg hc_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← inv_pow, inv_div]
    calc
      (Real.Gamma τ / Real.log 2) ^ (2 * τ⁻¹) * lam ^ (-2 : ℝ) *
          (τ⁻¹ ^ 2 * (lam ^ (2 + 2 * τ) * (Real.Gamma τ / Real.log 2) ^ (-2 * τ⁻¹ - 2)) *
            (lam ^ (-(2 * τ)) * ((1 - (2 : ℝ) ^ (-(2 * τ))) * Real.Gamma (2 * τ) / Real.log 2)))
          = (lam ^ (-2 : ℝ) * lam ^ (2 + 2 * τ) * lam ^ (-(2 * τ))) *
            ((Real.Gamma τ / Real.log 2) ^ (2 * τ⁻¹) *
              (Real.Gamma τ / Real.log 2) ^ (-2 * τ⁻¹ - 2)) *
            (τ⁻¹ ^ 2 * ((1 - (2 : ℝ) ^ (-(2 * τ))) * Real.Gamma (2 * τ) / Real.log 2)) := by ring
      _ = (Real.log 2 / Real.Gamma τ) ^ 2 *
            (τ⁻¹ ^ 2 * ((1 - (2 : ℝ) ^ (-(2 * τ))) * Real.Gamma (2 * τ) / Real.log 2)) := by
            rw [hlam_can, one_mul, hc_can, hc_neg2]
      _ = pcsaLimVar τ := pcsaLimVar_eq_variance_ratio hτ
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hdelta.1.const_mul (pcsaBiasConst τ)
    rw [hbias_mul_μ] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [← integral_const_mul]
    congr 1; ext N
    exact (pcsaOffsetEstimator_eq (by omega) (u m) hτ N).symm
  · have h2 := hdelta.2.1.const_mul ((pcsaBiasConst τ) ^ 2 * lam ^ (-2 : ℝ))
    rw [hvar_const] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have heq : pcsaOffsetEstimator m (u m) τ =
        fun N ↦ pcsaBiasConst τ * tGRAEstimatorStar m τ (X m) N :=
      funext fun N ↦ pcsaOffsetEstimator_eq (by omega) (u m) hτ N
    rw [heq, variance_const_mul (pcsaBiasConst τ) (tGRAEstimatorStar m τ (X m))]
    ring
  · -- Combine `m * (∫ Star - μ_m^(-τ⁻¹))^2 → 0` with `m * (μ_m^(-τ⁻¹) - μ^(-τ⁻¹))^2 = O(1/m) → 0`
    let μ_seq : ℕ → ℝ := fun m ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ N, X m i N ∂(dartboardLaw lam)
    have hμ_pow_rate : Tendsto (fun m : ℕ ↦ (m : ℝ) * ((μ_seq m) ^ (-τ⁻¹) - μ ^ (-τ⁻¹)) ^ 2)
        atTop (𝓝 0) := by
      let c0 : ℝ := μ / 2
      have hc0 : 0 < c0 := by positivity
      let M1 : ℝ := τ⁻¹ * c0 ^ (-τ⁻¹ - 1)
      have hM1_nn : 0 ≤ M1 := by positivity
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hmean (μ / 2) (by positivity)
      have hbound : ∀ᶠ m : ℕ in atTop,
          (m : ℝ) * ((μ_seq m) ^ (-τ⁻¹) - μ ^ (-τ⁻¹)) ^ 2 ≤
            (M1 * (2 * psiPeak lam τ)) ^ 2 * (m : ℝ)⁻¹ := by
        filter_upwards [eventually_ge_atTop (max N0 1)] with m hm
        have hm1 : 0 < m := by omega
        have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hdist := hN0 m (by omega)
        rw [Real.dist_eq] at hdist
        have hc0_le : c0 ≤ μ_seq m := by simp only [c0, μ_seq]; linarith [(abs_lt.mp hdist).1]
        have hmv : |(μ_seq m) ^ (-τ⁻¹) - μ ^ (-τ⁻¹)| ≤ M1 * |μ_seq m - μ| := by
          have hd : ∀ x ∈ Ici c0, HasDerivAt (fun t : ℝ ↦ t ^ (-τ⁻¹)) (-τ⁻¹ * x ^ (-τ⁻¹ - 1)) x :=
            fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hc0 hx).ne')
          have hnorm : ∀ x ∈ Ici c0, ‖-τ⁻¹ * x ^ (-τ⁻¹ - 1)‖ ≤ M1 := fun x hx ↦ by
            have hx_pos : 0 < x := lt_of_lt_of_le hc0 hx
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hτ),
              abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hc0 hx (by linarith [inv_pos.mpr hτ]))
              (inv_nonneg.mpr hτ.le)
          have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun t : ℝ ↦ t ^ (-τ⁻¹)) (s := Ici c0) (C := M1)
            (fun x hx ↦ (hd x hx).hasDerivWithinAt) hnorm (convex_Ici c0)
            (by simp only [mem_Ici, c0]; linarith : μ ∈ Ici c0) hc0_le
          simpa [Real.norm_eq_abs] using hlip
        have habs_le : |(μ_seq m) ^ (-τ⁻¹) - μ ^ (-τ⁻¹)| ≤ M1 * (2 * psiPeak lam τ) / m := by
          calc
            |(μ_seq m) ^ (-τ⁻¹) - μ ^ (-τ⁻¹)| ≤ M1 * |μ_seq m - μ| := hmv
            _ ≤ M1 * (2 * psiPeak lam τ / m) := mul_le_mul_of_nonneg_left (hμ_rate m hm1) hM1_nn
            _ = M1 * (2 * psiPeak lam τ) / m := by ring
        have hsq : ((μ_seq m) ^ (-τ⁻¹) - μ ^ (-τ⁻¹)) ^ 2 ≤
            (M1 * (2 * psiPeak lam τ) / m) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
          rwa [sq_abs] at this
        have hmul := mul_le_mul_of_nonneg_left hsq hmR.le
        refine hmul.trans_eq ?_
        field_simp [hmR.ne']
      exact squeeze_zero'
        (Eventually.of_forall fun m ↦ mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _))
        hbound (by simpa using hinv.const_mul ((M1 * (2 * psiPeak lam τ)) ^ 2))
    have hcomb := (hdelta.2.2.const_mul 2).add (hμ_pow_rate.const_mul 2)
    rw [mul_zero, add_zero] at hcomb
    have hscaled := hcomb.const_mul ((pcsaBiasConst τ) ^ 2)
    rw [mul_zero] at hscaled
    refine squeeze_zero'
      (Eventually.of_forall fun m ↦ mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _)) ?_ hscaled
    filter_upwards [eventually_ge_atTop 1] with m hm
    have heq_int : ∫ N, pcsaOffsetEstimator m (u m) τ N ∂(dartboardLaw lam) =
        pcsaBiasConst τ * ∫ N, tGRAEstimatorStar m τ (X m) N ∂(dartboardLaw lam) := by
      rw [← integral_const_mul]
      congr 1; ext N; exact pcsaOffsetEstimator_eq (by omega) (u m) hτ N
    set a := ∫ N, tGRAEstimatorStar m τ (X m) N ∂(dartboardLaw lam) - (μ_seq m) ^ (-τ⁻¹)
    set b := (μ_seq m) ^ (-τ⁻¹) - μ ^ (-τ⁻¹)
    have hdiff_fac : ∫ N, pcsaOffsetEstimator m (u m) τ N ∂(dartboardLaw lam) - lam =
        pcsaBiasConst τ * (a + b) := by
      rw [heq_int]
      have h1 : pcsaBiasConst τ * (a + b) =
          pcsaBiasConst τ * ∫ N, tGRAEstimatorStar m τ (X m) N ∂(dartboardLaw lam) -
            pcsaBiasConst τ * μ ^ (-τ⁻¹) := by simp only [a, b]; ring
      rw [h1, hbias_mul_μ]
    rw [hdiff_fac, mul_pow]
    have hsq_le : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hmul1 := mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg (α := ℝ) m)
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 (sq_nonneg (pcsaBiasConst τ))
    linarith

/-! ### Column-shift identity shared by fixed and randomly-shifted PCSA -/

/-- Exact column-by-column transport of shifted uniform-offset PCSA total GRA under
`shiftColScaleY m k lam` whenever `u - logb 2 lam = u' + k / m`. -/
theorem pcsaOffsetTotalGRA_map_shiftColScaleY {m : ℕ} (hm : 0 < m) (k : ℤ) (τ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) {u u' : ℝ} (hu : u - Real.logb 2 lam = u' + (k : ℝ) / m)
    (N : Measure (ℝ × ℝ)) :
    (∑ i : Fin m, pcsaSubsketchGRA m i (u + (i : ℝ) / m) τ N) =
      lam ^ (-τ) * ∑ i : Fin m,
        pcsaSubsketchGRA m i (u' + (i : ℝ) / m) τ (N.map (shiftColScaleY m k lam)) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  let c : ℝ := Real.logb 2 lam
  have hlam2 : (2 : ℝ) ^ c = lam := Real.rpow_logb two_pos one_lt_two.ne' hlam
  let σ : Fin m → Fin m := fun i ↦
    ⟨Int.toNat (((i : ℤ) + k) % (m : ℤ)), by
      have hnn := Int.emod_nonneg ((i : ℤ) + k) hmZ.ne'
      have hlt := Int.emod_lt_of_pos ((i : ℤ) + k) hmZ
      omega⟩
  have hσ_val : ∀ i : Fin m, ((σ i : ℕ) : ℤ) = ((i : ℤ) + k) % (m : ℤ) := fun i ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
  have hσ_bij : Function.Bijective σ := by
    refine Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦ ?_
    have heq : ((i₁ : ℤ) + k) % (m : ℤ) = ((i₂ : ℤ) + k) % (m : ℤ) := by
      rw [← hσ_val i₁, ← hσ_val i₂, h]
    have hdiv1 := Int.mul_ediv_add_emod ((i₁ : ℤ) + k) (m : ℤ)
    have hdiv2 := Int.mul_ediv_add_emod ((i₂ : ℤ) + k) (m : ℤ)
    set q : ℤ := ((i₁ : ℤ) + k) / (m : ℤ) - ((i₂ : ℤ) + k) / (m : ℤ)
    have hq : (i₁ : ℤ) - (i₂ : ℤ) = (m : ℤ) * q := by simp only [q]; linarith
    have hlt1 : (i₁ : ℤ) < m := Int.ofNat_lt.mpr i₁.isLt
    have hlt2 : (i₂ : ℤ) < m := Int.ofNat_lt.mpr i₂.isLt
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    exact Fin.ext (by omega)
  let q : Fin m → ℤ := fun i ↦ ((i : ℤ) + k) / (m : ℤ)
  have hq_eq : ∀ i : Fin m, (m : ℤ) * q i + ((σ i : ℕ) : ℤ) = (i : ℤ) + k := fun i ↦ by
    rw [hσ_val i]; exact Int.mul_ediv_add_emod ((i : ℤ) + k) (m : ℤ)
  -- Preimage of shifted horizontal column interval under `shiftColX m k`
  have hpre_x : ∀ i : Fin m,
      shiftColX m k ⁻¹' Ico ((σ i : ℝ) / m) (((σ i : ℕ) + 1 : ℝ) / m) =
        Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) := by
    intro i
    ext x
    simp only [mem_preimage, mem_Ico]
    constructor
    · intro hx
      have hx01 : 0 ≤ x ∧ x < 1 := by
        by_contra hnot
        have hfx : shiftColX m k x = x := shiftColX_eq_self_of_not_mem_Ico k hnot
        rw [hfx] at hx
        have h0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg _) hmR.le).trans hx.1
        have h1 : x < 1 := hx.2.trans_le
          ((div_le_one hmR).mpr (by exact_mod_cast Nat.succ_le_of_lt (σ i).isLt))
        exact hnot ⟨h0, h1⟩
      have hlt_m : ⌊x * m⌋₊ < m := by
        rw [Nat.floor_lt (mul_nonneg hx01.1 hmR.le)]; nlinarith
      let i0 : Fin m := ⟨⌊x * m⌋₊, hlt_m⟩
      have hxi0 : x ∈ Ico ((i0 : ℝ) / m) (((i0 : ℕ) + 1 : ℝ) / m) :=
        ⟨(div_le_iff₀ hmR).mpr (Nat.floor_le (mul_nonneg hx01.1 hmR.le)),
          (lt_div_iff₀ hmR).mpr (Nat.lt_floor_add_one (x * m))⟩
      have hsh := shiftColX_eq_of_mem_Ico k i0 hxi0
      rw [← hσ_val i0, Int.cast_natCast] at hsh
      have hmem_σi0 : shiftColX m k x ∈ Ico ((σ i0 : ℝ) / m) (((σ i0 : ℕ) + 1 : ℝ) / m) := by
        rw [hsh]
        refine ⟨?_, ?_⟩
        · linarith [hxi0.1]
        · have h1 : (((i0 : ℕ) + 1 : ℝ) / m) - (i0 : ℝ) / m = (m : ℝ)⁻¹ := by
            field_simp [hmR.ne']; ring
          have h2 : (((σ i0 : ℕ) + 1 : ℝ) / m) - (σ i0 : ℝ) / m = (m : ℝ)⁻¹ := by
            field_simp [hmR.ne']; ring
          linarith [hxi0.2]
      have heq_σ : σ i0 = σ i := by
        by_contra hne
        have hdisj : Disjoint (Ico ((σ i0 : ℝ) / m) (((σ i0 : ℕ) + 1 : ℝ) / m))
            (Ico ((σ i : ℝ) / m) (((σ i : ℕ) + 1 : ℝ) / m)) := by
          rw [Set.disjoint_left]
          intro y hy1 hy2
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have : (((σ i0 : ℕ) + 1 : ℝ) / m) ≤ (σ i : ℝ) / m :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hmR.le
            linarith [hy1.2, hy2.1]
          · have : (((σ i : ℕ) + 1 : ℝ) / m) ≤ (σ i0 : ℝ) / m :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hmR.le
            linarith [hy2.2, hy1.1]
        exact Set.disjoint_left.mp hdisj hmem_σi0 hx
      have hi0_eq : i0 = i := hσ_bij.1 heq_σ
      rwa [← hi0_eq]
    · intro hx
      have hsh := shiftColX_eq_of_mem_Ico k i hx
      rw [← hσ_val i, Int.cast_natCast] at hsh
      rw [hsh]
      have h1 : (((i : ℕ) + 1 : ℝ) / m) - (i : ℝ) / m = (m : ℝ)⁻¹ := by
        field_simp [hmR.ne']; ring
      have h2 : (((σ i : ℕ) + 1 : ℝ) / m) - (σ i : ℝ) / m = (m : ℝ)⁻¹ := by
        field_simp [hmR.ne']; ring
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- Column-by-column equality for each `i : Fin m`
  have hcol_eq : ∀ i : Fin m,
      pcsaSubsketchGRA m i (u + (i : ℝ) / m) τ N =
        lam ^ (-τ) * pcsaSubsketchGRA m (σ i) (u' + (σ i : ℝ) / m) τ
          (N.map (shiftColScaleY m k lam)) := by
    intro i
    have hshift_exp : (q i : ℝ) + (u' + (σ i : ℝ) / m) = u + (i : ℝ) / m - c := by
      have hqR : (m : ℝ) * (q i : ℝ) + (σ i : ℝ) = (i : ℝ) + (k : ℝ) := by
        exact_mod_cast hq_eq i
      have hdiv : (q i : ℝ) + (σ i : ℝ) / m = (i : ℝ) / m + (k : ℝ) / m := by
        field_simp [hmR.ne']; linarith
      simp only [c] at hu ⊢
      linarith
    have hcell_pre : ∀ j : ℤ,
        shiftColScaleY m k lam ⁻¹' (dartboardCell m (σ i) (u' + (σ i : ℝ) / m) (j + q i)) =
          dartboardCell m i (u + (i : ℝ) / m) j :=
      preimage_shiftColScaleY_dartboardCell k hlam hlam2 hshift_exp (hpre_x i)
    exact pcsaSubsketchGRA_map_of_preimage (measurable_shiftColScaleY m k lam) hlam2
      hshift_exp hcell_pre N
  simp_rw [hcol_eq, ← Finset.mul_sum]
  congr 1
  exact (Equiv.ofBijective σ hσ_bij).sum_comp
    (fun i' ↦ pcsaSubsketchGRA m i' (u' + (i' : ℝ) / m) τ (N.map (shiftColScaleY m k lam)))

/-! ### Theorem 4 under deterministic uniform offsets (`thm:pcsa-tGRA`, `main.tex:996-1008`) -/

/-- Theorem 4 (`thm:pcsa-tGRA`, `main.tex:996-1008`) for deterministic uniform offsets
`R_i = i / m`: exact discrete scale-invariance at `λ = 2^{k/m}` (`k ∈ ℤ`), asymptotic
unbiasedness as `m → ∞` for every `λ > 0`, and asymptotic normalized relative variance
`pcsaLimVar τ` for every `λ > 0`. -/
theorem thm_pcsa_fixed_tGRA {τ : ℝ} (hτ : 0 < τ) :
    (∀ m : ℕ, 0 < m → ∀ k : ℤ,
      let lam : ℝ := (2 : ℝ) ^ ((k : ℝ) / m)
      IdentDistrib (fun N ↦ pcsaFixedEstimator m τ N / lam) (pcsaFixedEstimator m τ)
        (dartboardLaw lam) (dartboardLaw 1)) ∧
    (∀ lam : ℝ, 0 < lam →
      Tendsto (fun m : ℕ ↦ ∫ N, pcsaFixedEstimator m τ N ∂(dartboardLaw lam))
        atTop (𝓝 lam) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ) * lam ^ (-2 : ℝ) *
          variance (pcsaFixedEstimator m τ) (dartboardLaw lam))
        atTop (𝓝 (pcsaLimVar τ))) := by
  constructor
  · intro m hm k lam
    have hlam : 0 < lam := Real.rpow_pos_of_pos two_pos _
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlog_lam : Real.logb 2 lam = (k : ℝ) / m := Real.logb_rpow two_pos one_lt_two.ne'
    have hu : (0 : ℝ) - Real.logb 2 lam = 0 + ((-k : ℤ) : ℝ) / m := by
      rw [hlog_lam, Int.cast_neg]; ring
    have hest_eq : ∀ N : Measure (ℝ × ℝ),
        pcsaFixedEstimator m τ N / lam =
          pcsaFixedEstimator m τ (N.map (shiftColScaleY m (-k) lam)) := by
      intro N
      have htot := pcsaOffsetTotalGRA_map_shiftColScaleY hm (-k) τ hlam hu N
      simp only [zero_add] at htot
      have hnn : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m,
          pcsaSubsketchGRA m i ((i : ℝ) / m) τ (N.map (shiftColScaleY m (-k) lam)) :=
        mul_nonneg (inv_nonneg.mpr hmR.le)
          (Finset.sum_nonneg fun i _ ↦ pcsaSubsketchGRA_nonneg m i _ τ _)
      unfold pcsaFixedEstimator pcsaFixedTotalGRA
      rw [htot, mul_left_comm ((m : ℝ)⁻¹) (lam ^ (-τ)),
        Real.mul_rpow (Real.rpow_pos_of_pos hlam _).le hnn, ← Real.rpow_mul hlam.le]
      have hexp : -τ * -τ⁻¹ = 1 := by field_simp [hτ.ne']
      rw [hexp, Real.rpow_one]
      field_simp [hlam.ne']
    have hmeas_est : Measurable (pcsaFixedEstimator m τ) := by
      unfold pcsaFixedEstimator pcsaFixedTotalGRA
      exact measurable_const.mul ((measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_pcsaSubsketchGRA m i ((i : ℝ) / m) hτ)).pow_const (-τ⁻¹))
    have hcomp := (identDistrib_map_shiftColScaleY_dartboardLaw hm (-k) hlam).comp hmeas_est
    have hfun : (fun N ↦ pcsaFixedEstimator m τ N / lam) =
        pcsaFixedEstimator m τ ∘ fun N ↦ N.map (shiftColScaleY m (-k) lam) := funext hest_eq
    simpa only [Function.comp_id] using hfun ▸ hcomp
  · intro lam hlam
    have hseq := pcsa_seq_asymp hlam hτ (fun _ ↦ 0)
    have heq_f : ∀ m : ℕ, pcsaOffsetEstimator m 0 τ = pcsaFixedEstimator m τ := fun m ↦ by
      ext N; simp [pcsaOffsetEstimator, pcsaFixedEstimator, pcsaFixedTotalGRA]
    exact ⟨hseq.1.congr fun m ↦ by rw [heq_f m], hseq.2.1.congr fun m ↦ by rw [heq_f m]⟩

end Papers.arxiv_2208_10578
