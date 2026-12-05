module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, "A simplified
   counterexample to the integral representation of the relaxation of double integrals",
   arXiv:2212.11200, https://arxiv.org/abs/2212.11200, DOI: https://doi.org/10.5802/crmath.558.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11200.LowerBound

/-!
# Constant and step-indicator test functions on $(0, 1)$

This module develops the evaluation API for constant `L¹(0, 1)` functions
`Lp.const 1 unitLebesgue c` and step-indicator functions `stepIndicatorLp p t` (`1_{(0, t]}`),
computing their integrals, extended essential extrema, and exact `ℝ≥0∞`- and `ℝ`-valued double
integrals without measurability assumptions on the test integrand `g`.

## Main declarations

* Measure helpers on subintervals of `(0, 1)`:
  `unitLebesgue_Ioc_of_mem_Icc`, `unitLebesgueReal_Ioc_of_mem_Icc`,
  `exists_mem_of_unitLebesgue_pos_ae`.
* Constant `L¹(0, 1)` functions: `integral_lpConst`, `doubleIntegral_lpConst`,
  `braidesEnergy_lpConst`, `integrable_comp_sub_lpConst`, `integral_comp_sub_lpConst`.
* Step-indicator functions `1_{(0, t]}`: `stepIndicatorFun`, `stepIndicatorFun_def`,
  `stepIndicatorFun_apply`, `measurable_stepIndicatorFun`, `memLp_stepIndicatorFun`,
  `stepIndicatorLp`, `stepIndicatorLp_def`, `coeFn_stepIndicatorLp`,
  `lpToL1CLM_stepIndicatorLp`, `integral_stepIndicatorLp`, `essInfEReal_stepIndicatorLp`,
  `essSupEReal_stepIndicatorLp`, `doubleIntegral_stepIndicatorLp`,
  `integrable_comp_sub_stepIndicatorLp`, `integral_comp_sub_stepIndicatorLp`.

## Source correspondence

* Source paper: `main.tex` (`arXiv:2212.11200`):
  - Lines 160–165: `integral_lpConst`, `doubleIntegral_lpConst`, `braidesEnergy_lpConst`,
    `integral_comp_sub_lpConst`.
  - Lines 173–185: `stepIndicatorFun`, `stepIndicatorLp`, `integral_stepIndicatorLp`,
    `essInfEReal_stepIndicatorLp`, `essSupEReal_stepIndicatorLp`,
    `doubleIntegral_stepIndicatorLp`, `integral_comp_sub_stepIndicatorLp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11200

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-! ### Subinterval measure helpers on `(0, 1)` -/

/-- Measure of `(a, b] ⊆ [0, 1]` under `unitLebesgue`. -/
theorem unitLebesgue_Ioc_of_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    unitLebesgue (Set.Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [unitLebesgue_apply]
  have hsub₁ : Set.Ioo a b ⊆ Set.Ioc a b ∩ unitIntervalOpen := fun x hx ↦
    ⟨⟨hx.1, hx.2.le⟩, mem_unitIntervalOpen_iff.mpr ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩⟩
  have hsub₂ : Set.Ioc a b ∩ unitIntervalOpen ⊆ Set.Ioc a b := Set.inter_subset_left
  refine le_antisymm ?_ ?_
  · exact (measure_mono hsub₂).trans_eq Real.volume_Ioc
  · exact (Real.volume_Ioo (a := a) (b := b)).symm.trans_le (measure_mono hsub₁)

/-- Real-valued measure of `(a, b]` (`0 ≤ a ≤ b ≤ 1`) under `unitLebesgue`. -/
theorem unitLebesgueReal_Ioc_of_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitLebesgue.real (Set.Ioc a b) = b - a := by
  rw [measureReal_def, unitLebesgue_Ioc_of_mem_Icc ha hb,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Every set of positive `unitLebesgue` measure contains a point satisfying an a.e. property. -/
theorem exists_mem_of_unitLebesgue_pos_ae {s : Set ℝ} (hs : 0 < unitLebesgue s)
    {P : ℝ → Prop} (hp : ∀ᵐ x ∂unitLebesgue, P x) : ∃ x ∈ s, P x := by
  by_contra! hnot
  exact hs.not_ge ((measure_mono fun x hx ↦ hnot x hx).trans_eq (ae_iff.mp hp))

/-! ### Constant functions -/

/-- The integral of a constant function `Lp.const 1 unitLebesgue c` over `(0, 1)` is `c`. -/
theorem integral_lpConst (c : ℝ) : ∫ x, (Lp.const 1 unitLebesgue c) x ∂unitLebesgue = c := by
  rw [integral_congr_ae (Lp.coeFn_const 1 unitLebesgue c)]
  simp only [Function.const_apply, integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- The double integral of `g (u x - u y)` for a constant `u = c` equals `g 0` in `EReal`. -/
theorem doubleIntegral_lpConst (g : ℝ → ℝ≥0∞) (c : ℝ) :
    doubleIntegral g (Lp.const 1 unitLebesgue c) = (g 0 : EReal) := by
  rw [doubleIntegral_congr_fun_ae g (Lp.coeFn_const 1 unitLebesgue c)]
  simp only [Function.const_apply, sub_self, lintegral_const, measure_univ, mul_one]

/-- The Braides energy of any constant `L¹(0, 1)` function equals `1`. -/
theorem braidesEnergy_lpConst (c : ℝ) : braidesEnergy (Lp.const 1 unitLebesgue c) = 1 := by
  rw [braidesEnergy_eq_doubleIntegral, doubleIntegral_lpConst, braidesIntegrand_zero,
    EReal.coe_ennreal_one]

/-- Any function `g (u x - u y)` of differences of a constant `L¹` function is integrable on
`(0, 1) × (0, 1)`. -/
theorem integrable_comp_sub_lpConst (g : ℝ → ℝ) (c : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ g ((Lp.const 1 unitLebesgue c) p.1 -
      (Lp.const 1 unitLebesgue c) p.2)) (unitLebesgue.prod unitLebesgue) := by
  refine (integrable_const (g 0)).congr ?_
  have hconst := Lp.coeFn_const 1 unitLebesgue c
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hconst,
    Measure.quasiMeasurePreserving_snd.ae hconst] with p hp1 hp2
  rw [hp1, hp2]
  simp only [Function.const_apply, sub_self]

/-- The double integral of `g (u x - u y)` for a constant `L¹` function equals `g 0`. -/
theorem integral_comp_sub_lpConst (g : ℝ → ℝ) (c : ℝ) :
    ∫ p : ℝ × ℝ, g ((Lp.const 1 unitLebesgue c) p.1 - (Lp.const 1 unitLebesgue c) p.2)
      ∂(unitLebesgue.prod unitLebesgue) = g 0 := by
  have hconst := Lp.coeFn_const 1 unitLebesgue c
  have hae : (fun p : ℝ × ℝ ↦ g ((Lp.const 1 unitLebesgue c) p.1 -
      (Lp.const 1 unitLebesgue c) p.2)) =ᵐ[unitLebesgue.prod unitLebesgue] fun _ ↦ g 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hconst,
      Measure.quasiMeasurePreserving_snd.ae hconst] with p hp1 hp2
    rw [hp1, hp2]
    simp only [Function.const_apply, sub_self]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]

/-! ### Step-indicator functions `1_{(0, t]}` -/

/-- The characteristic function of `(0, t]` on `ℝ`. -/
def stepIndicatorFun (t x : ℝ) : ℝ := Set.indicator (Set.Ioc (0 : ℝ) t) (fun _ ↦ 1) x

/-- Definitional unfolding of `stepIndicatorFun`. -/
theorem stepIndicatorFun_def (t x : ℝ) :
    stepIndicatorFun t x = Set.indicator (Set.Ioc (0 : ℝ) t) (fun _ ↦ 1) x := by rfl

/-- Pointwise evaluation of `stepIndicatorFun`. -/
@[simp, grind =]
theorem stepIndicatorFun_apply (t x : ℝ) :
    stepIndicatorFun t x = if 0 < x ∧ x ≤ t then 1 else 0 := by
  by_cases hx : 0 < x ∧ x ≤ t <;> simp [stepIndicatorFun_def, hx]

/-- `stepIndicatorFun t` is Borel measurable for every `t : ℝ`. -/
theorem measurable_stepIndicatorFun (t : ℝ) : Measurable (stepIndicatorFun t) := by
  have hfun : stepIndicatorFun t = Set.indicator (Set.Ioc (0 : ℝ) t) (fun _ : ℝ ↦ (1 : ℝ)) :=
    funext (stepIndicatorFun_def t)
  rw [hfun]
  exact measurable_const.indicator measurableSet_Ioc

/-- `stepIndicatorFun t` belongs to `Lᵖ(0, 1)` for every `p : ℝ≥0∞` and `t : ℝ`. -/
theorem memLp_stepIndicatorFun (p : ℝ≥0∞) (t : ℝ) :
    MemLp (stepIndicatorFun t) p unitLebesgue :=
  MemLp.of_bound (measurable_stepIndicatorFun t).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [stepIndicatorFun_apply]; split_ifs <;> norm_num)

/-- The `Lᵖ(0, 1)` class of the step function `1_{(0, t]}`. -/
def stepIndicatorLp (p : ℝ≥0∞) (t : ℝ) : Lp ℝ p unitLebesgue :=
  (memLp_stepIndicatorFun p t).toLp (stepIndicatorFun t)

/-- Definitional unfolding of `stepIndicatorLp`. -/
theorem stepIndicatorLp_def (p : ℝ≥0∞) (t : ℝ) :
    stepIndicatorLp p t = (memLp_stepIndicatorFun p t).toLp (stepIndicatorFun t) := by rfl

/-- Almost-everywhere representative of `stepIndicatorLp p t`. -/
theorem coeFn_stepIndicatorLp (p : ℝ≥0∞) (t : ℝ) :
    ⇑(stepIndicatorLp p t) =ᵐ[unitLebesgue] stepIndicatorFun t := by
  rw [stepIndicatorLp_def]
  exact (memLp_stepIndicatorFun p t).coeFn_toLp

/-- Embedding `stepIndicatorLp p t` into `L¹(0, 1)` yields `stepIndicatorLp 1 t`. -/
theorem lpToL1CLM_stepIndicatorLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) :
    Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) (stepIndicatorLp p t) =
      stepIndicatorLp 1 t :=
  Lp.ext ((Filter.EventuallyEq.of_eq
    (Lp.coeFn_ofExponentLEL (𝕜 := ℝ) (Fact.out : 1 ≤ p) _)).trans
    ((coeFn_stepIndicatorLp p t).trans (coeFn_stepIndicatorLp 1 t).symm))

/-- For `t ∈ [0, 1]`, the integral of `stepIndicatorLp 1 t` over `(0, 1)` equals `t`. -/
theorem integral_stepIndicatorLp {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∫ x, (stepIndicatorLp 1 t) x ∂unitLebesgue = t := by
  have hfun : stepIndicatorFun t = (Set.Ioc (0 : ℝ) t).indicator (fun _ ↦ (1 : ℝ)) :=
    funext (stepIndicatorFun_def t)
  rw [integral_congr_ae (coeFn_stepIndicatorLp 1 t), hfun,
    integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]
  simpa only [sub_zero] using unitLebesgueReal_Ioc_of_mem_Icc (le_refl 0) ht.1 ht.2

/-- For `t ∈ (0, 1)`, `essInfEReal (stepIndicatorLp 1 t) = 0`. -/
theorem essInfEReal_stepIndicatorLp {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    essInfEReal (stepIndicatorLp 1 t) = 0 := by
  have hge : (0 : EReal) ≤ essInfEReal (stepIndicatorLp 1 t) := by
    refine le_essInfEReal_of_ae_le ((coeFn_stepIndicatorLp 1 t).mono fun x hx ↦ ?_)
    rw [hx, stepIndicatorFun_apply]
    split_ifs <;> simp
  have hpos : 0 < unitLebesgue (Set.Ioo t 1) := by
    rw [unitLebesgue_apply]
    have hsub : Set.Ioo t 1 ⊆ Set.Ioo t 1 ∩ unitIntervalOpen := fun x hx ↦
      ⟨hx, mem_unitIntervalOpen_iff.mpr ⟨ht.1.trans hx.1, hx.2⟩⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr ht.2
  obtain ⟨x, hx, h1, h2⟩ := exists_mem_of_unitLebesgue_pos_ae hpos
    ((ae_essInfEReal_le (stepIndicatorLp 1 t)).and (coeFn_stepIndicatorLp 1 t))
  have hzero : stepIndicatorFun t x = 0 := by
    simp [stepIndicatorFun_apply, not_le.mpr hx.1]
  rw [h2, hzero, EReal.coe_zero] at h1
  exact le_antisymm h1 hge

/-- For `t ∈ (0, 1)`, `essSupEReal (stepIndicatorLp 1 t) = 1`. -/
theorem essSupEReal_stepIndicatorLp {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    essSupEReal (stepIndicatorLp 1 t) = 1 := by
  have hle : essSupEReal (stepIndicatorLp 1 t) ≤ 1 := by
    refine essSupEReal_le_of_ae_le ((coeFn_stepIndicatorLp 1 t).mono fun x hx ↦ ?_)
    rw [hx, stepIndicatorFun_apply]
    split_ifs <;> simp
  have hpos : 0 < unitLebesgue (Set.Ioc 0 t) := by
    rw [unitLebesgue_Ioc_of_mem_Icc (le_refl 0) ht.2.le, sub_zero, ENNReal.ofReal_pos]
    exact ht.1
  obtain ⟨x, hx, h1, h2⟩ := exists_mem_of_unitLebesgue_pos_ae hpos
    ((ae_le_essSupEReal (stepIndicatorLp 1 t)).and (coeFn_stepIndicatorLp 1 t))
  have hone : stepIndicatorFun t x = 1 := by
    simp [stepIndicatorFun_apply, hx.1, hx.2]
  rw [h2, hone, EReal.coe_one] at h1
  exact le_antisymm hle h1

private lemma comp_sub_stepIndicatorFun_eq {β : Type*} [AddCommMonoid β]
    (g : ℝ → β) (t : ℝ) :
    (fun p : ℝ × ℝ ↦ g (stepIndicatorFun t p.1 - stepIndicatorFun t p.2)) =
      (((Set.Ioc (0 : ℝ) t ×ˢ Set.Ioc (0 : ℝ) t).indicator (fun _ ↦ g 0) +
        ((Set.Ioc (0 : ℝ) t)ᶜ ×ˢ (Set.Ioc (0 : ℝ) t)ᶜ).indicator (fun _ ↦ g 0)) +
       (Set.Ioc (0 : ℝ) t ×ˢ (Set.Ioc (0 : ℝ) t)ᶜ).indicator (fun _ ↦ g 1)) +
      ((Set.Ioc (0 : ℝ) t)ᶜ ×ˢ Set.Ioc (0 : ℝ) t).indicator (fun _ ↦ g (-1)) := by
  ext p
  simp only [Pi.add_apply, stepIndicatorFun_apply]
  by_cases h1 : p.1 ∈ Set.Ioc (0 : ℝ) t <;> by_cases h2 : p.2 ∈ Set.Ioc (0 : ℝ) t
  · have h1' : 0 < p.1 ∧ p.1 ≤ t := h1
    have h2' : 0 < p.2 ∧ p.2 ≤ t := h2
    simp [h1, h2, h1', h2']
  · have h1' : 0 < p.1 ∧ p.1 ≤ t := h1
    have h2' : ¬ (0 < p.2 ∧ p.2 ≤ t) := h2
    simp [h1, h2, h1', h2']
  · have h1' : ¬ (0 < p.1 ∧ p.1 ≤ t) := h1
    have h2' : 0 < p.2 ∧ p.2 ≤ t := h2
    simp [h1, h2, h1', h2']
  · have h1' : ¬ (0 < p.1 ∧ p.1 ≤ t) := h1
    have h2' : ¬ (0 < p.2 ∧ p.2 ≤ t) := h2
    simp [h1, h2, h1', h2']

private lemma comp_sub_stepIndicatorLp_ae {β : Type*} [AddCommMonoid β]
    (g : ℝ → β) (t : ℝ) :
    (fun p : ℝ × ℝ ↦ g ((stepIndicatorLp 1 t) p.1 - (stepIndicatorLp 1 t) p.2))
      =ᵐ[unitLebesgue.prod unitLebesgue]
      ((((Set.Ioc (0 : ℝ) t ×ˢ Set.Ioc (0 : ℝ) t).indicator (fun _ ↦ g 0) +
        ((Set.Ioc (0 : ℝ) t)ᶜ ×ˢ (Set.Ioc (0 : ℝ) t)ᶜ).indicator (fun _ ↦ g 0)) +
       (Set.Ioc (0 : ℝ) t ×ˢ (Set.Ioc (0 : ℝ) t)ᶜ).indicator (fun _ ↦ g 1)) +
      ((Set.Ioc (0 : ℝ) t)ᶜ ×ˢ Set.Ioc (0 : ℝ) t).indicator (fun _ ↦ g (-1))) := by
  have hstep := coeFn_stepIndicatorLp 1 t
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hstep,
    Measure.quasiMeasurePreserving_snd.ae hstep] with p hp1 hp2
  have heq := congrFun (comp_sub_stepIndicatorFun_eq g t) p
  rw [hp1, hp2]
  exact heq

private lemma unitLebesgue_Ioc_zero_compl {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    unitLebesgue (Set.Ioc (0 : ℝ) t)ᶜ = ENNReal.ofReal (1 - t) := by
  rw [measure_compl measurableSet_Ioc (measure_ne_top _ _), measure_univ,
    unitLebesgue_Ioc_of_mem_Icc (le_refl 0) ht.2, sub_zero, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 ht.1]

/-- Exact evaluation of `doubleIntegral g (stepIndicatorLp 1 t)` for `t ∈ [0, 1]` and arbitrary
`g : ℝ → ℝ≥0∞` (no measurability assumed on `g`). -/
theorem doubleIntegral_stepIndicatorLp (g : ℝ → ℝ≥0∞) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    doubleIntegral g (stepIndicatorLp 1 t) =
      ((ENNReal.ofReal (t ^ 2 + (1 - t) ^ 2) * g 0 +
        ENNReal.ofReal (t * (1 - t)) * g 1 +
        ENNReal.ofReal (t * (1 - t)) * g (-1) : ℝ≥0∞) : EReal) := by
  rw [doubleIntegral_eq_coe_lintegral]
  let A : Set ℝ := Set.Ioc (0 : ℝ) t
  let B : Set ℝ := Aᶜ
  have hA : MeasurableSet A := measurableSet_Ioc
  have hB : MeasurableSet B := hA.compl
  have hmBB : Measurable (fun p : ℝ × ℝ ↦ (B ×ˢ B).indicator (fun _ ↦ g 0) p) :=
    measurable_const.indicator (hB.prod hB)
  have hmAB : Measurable (fun p : ℝ × ℝ ↦ (A ×ˢ B).indicator (fun _ ↦ g 1) p) :=
    measurable_const.indicator (hA.prod hB)
  have hmBA : Measurable (fun p : ℝ × ℝ ↦ (B ×ˢ A).indicator (fun _ ↦ g (-1)) p) :=
    measurable_const.indicator (hB.prod hA)
  rw [lintegral_congr_ae (comp_sub_stepIndicatorLp_ae g t)]
  simp only [Pi.add_apply]
  rw [lintegral_add_right _ hmBA, lintegral_add_right _ hmAB, lintegral_add_right _ hmBB,
    lintegral_indicator (hA.prod hA), lintegral_indicator (hB.prod hB),
    lintegral_indicator (hA.prod hB), lintegral_indicator (hB.prod hA),
    setLIntegral_const, setLIntegral_const, setLIntegral_const, setLIntegral_const,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  have hμA : unitLebesgue A = ENNReal.ofReal t := by
    simpa only [sub_zero] using unitLebesgue_Ioc_of_mem_Icc (le_refl 0) ht.2
  have hμB : unitLebesgue B = ENNReal.ofReal (1 - t) := unitLebesgue_Ioc_zero_compl ht
  rw [hμA, hμB]
  have ht0 : 0 ≤ t := ht.1
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hsq : ENNReal.ofReal t * ENNReal.ofReal t + ENNReal.ofReal (1 - t) * ENNReal.ofReal (1 - t) =
      ENNReal.ofReal (t ^ 2 + (1 - t) ^ 2) := by
    rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul h1t,
      ← ENNReal.ofReal_add (mul_nonneg ht0 ht0) (mul_nonneg h1t h1t), sq, sq]
  have hcr : ENNReal.ofReal t * ENNReal.ofReal (1 - t) = ENNReal.ofReal (t * (1 - t)) :=
    (ENNReal.ofReal_mul ht0).symm
  have hcr' : ENNReal.ofReal (1 - t) * ENNReal.ofReal t = ENNReal.ofReal (t * (1 - t)) := by
    rw [mul_comm, hcr]
  congr 1
  calc
    g 0 * (ENNReal.ofReal t * ENNReal.ofReal t) +
        g 0 * (ENNReal.ofReal (1 - t) * ENNReal.ofReal (1 - t)) +
        g 1 * (ENNReal.ofReal t * ENNReal.ofReal (1 - t)) +
        g (-1) * (ENNReal.ofReal (1 - t) * ENNReal.ofReal t)
      = (ENNReal.ofReal t * ENNReal.ofReal t +
          ENNReal.ofReal (1 - t) * ENNReal.ofReal (1 - t)) * g 0 +
          (ENNReal.ofReal t * ENNReal.ofReal (1 - t)) * g 1 +
          (ENNReal.ofReal (1 - t) * ENNReal.ofReal t) * g (-1) := by ring
    _ = ENNReal.ofReal (t ^ 2 + (1 - t) ^ 2) * g 0 + ENNReal.ofReal (t * (1 - t)) * g 1 +
          ENNReal.ofReal (t * (1 - t)) * g (-1) := by rw [hsq, hcr, hcr']

/-- Any composition `g (u x - u y)` with `u = stepIndicatorLp 1 t` is integrable on
`(0, 1) × (0, 1)`, without measurability assumptions on `g`. -/
theorem integrable_comp_sub_stepIndicatorLp (g : ℝ → ℝ) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ g ((stepIndicatorLp 1 t) p.1 - (stepIndicatorLp 1 t) p.2))
      (unitLebesgue.prod unitLebesgue) := by
  let A : Set ℝ := Set.Ioc (0 : ℝ) t
  let B : Set ℝ := Aᶜ
  have hA : MeasurableSet A := measurableSet_Ioc
  have hB : MeasurableSet B := hA.compl
  let μ2 := unitLebesgue.prod unitLebesgue
  have hi (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (c : ℝ) :
      Integrable (s.indicator (fun _ : ℝ × ℝ ↦ c)) μ2 :=
    (integrableOn_const (hs := measure_ne_top μ2 s)).integrable_indicator hs
  refine (((hi (A ×ˢ A) (hA.prod hA) (g 0)).add (hi (B ×ˢ B) (hB.prod hB) (g 0))).add
    (hi (A ×ˢ B) (hA.prod hB) (g 1))).add (hi (B ×ˢ A) (hB.prod hA) (g (-1))) |>.congr ?_
  exact (comp_sub_stepIndicatorLp_ae g t).symm

/-- Exact evaluation of `∫_{(0,1)×(0,1)} g(u(x) - u(y)) dx dy` for `u = stepIndicatorLp 1 t`
with `t ∈ [0, 1]`. -/
theorem integral_comp_sub_stepIndicatorLp (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∫ p : ℝ × ℝ, g ((stepIndicatorLp 1 t) p.1 - (stepIndicatorLp 1 t) p.2)
      ∂(unitLebesgue.prod unitLebesgue) =
      (t ^ 2 + (1 - t) ^ 2) * g 0 + t * (1 - t) * g 1 + t * (1 - t) * g (-1) := by
  let A : Set ℝ := Set.Ioc (0 : ℝ) t
  let B : Set ℝ := Aᶜ
  have hA : MeasurableSet A := measurableSet_Ioc
  have hB : MeasurableSet B := hA.compl
  let μ2 := unitLebesgue.prod unitLebesgue
  have hi (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (c : ℝ) :
      Integrable (fun p : ℝ × ℝ ↦ s.indicator (fun _ ↦ c) p) μ2 :=
    (integrableOn_const (hs := measure_ne_top μ2 s)).integrable_indicator hs
  have hiAA := hi (A ×ˢ A) (hA.prod hA) (g 0)
  have hiBB := hi (B ×ˢ B) (hB.prod hB) (g 0)
  have hiAB := hi (A ×ˢ B) (hA.prod hB) (g 1)
  have hiBA := hi (B ×ˢ A) (hB.prod hA) (g (-1))
  have hiAABB : Integrable (fun p : ℝ × ℝ ↦ (A ×ˢ A).indicator (fun _ ↦ g 0) p +
      (B ×ˢ B).indicator (fun _ ↦ g 0) p) μ2 := hiAA.add hiBB
  have hiAABB_AB : Integrable (fun p : ℝ × ℝ ↦ (A ×ˢ A).indicator (fun _ ↦ g 0) p +
      (B ×ˢ B).indicator (fun _ ↦ g 0) p +
      (A ×ˢ B).indicator (fun _ ↦ g 1) p) μ2 := hiAABB.add hiAB
  rw [integral_congr_ae (comp_sub_stepIndicatorLp_ae g t)]
  simp only [Pi.add_apply]
  rw [integral_add hiAABB_AB hiBA, integral_add hiAABB hiAB, integral_add hiAA hiBB,
    integral_indicator (hA.prod hA), integral_indicator (hB.prod hB),
    integral_indicator (hA.prod hB), integral_indicator (hB.prod hA),
    setIntegral_const, setIntegral_const, setIntegral_const, setIntegral_const]
  have hrA : unitLebesgue.real A = t := by
    simpa only [sub_zero] using unitLebesgueReal_Ioc_of_mem_Icc (le_refl 0) ht.1 ht.2
  have hrB : unitLebesgue.real B = 1 - t := by
    rw [measureReal_def, unitLebesgue_Ioc_zero_compl ht,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
  have hreal (s₁ s₂ : Set ℝ) :
      μ2.real (s₁ ×ˢ s₂) = unitLebesgue.real s₁ * unitLebesgue.real s₂ := by
    simp [μ2, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hreal A A, hreal B B, hreal A B, hreal B A, hrA, hrB]
  ring

end Papers.arxiv_2212_11200

end

end
