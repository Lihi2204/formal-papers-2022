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

public import Papers.arxiv_2212_11200.NonRepresentability

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Function.IntervalStep
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Counterexample to uncoercive monotone finite-integrand approximation

This module formalizes the compiling counterexample showing that the remark at lines 196–200 of
`main.tex` (`arXiv:2212.11200`) fails without a coercivity
hypothesis on the approximating integrands `f_n`. Specifically, for the everywhere-finite monotone
truncation `boundedMonotoneApprox n z = min (braidesIntegrand z) n` and the two-step function
`twoStepLp` (`2` on `(0, 1 / 2]` and `0` on `(1 / 2, 1)`), the sequence `counterexampleSeqLp n j`
oscillating between `1` and `n + 1` on `(0, 1 / 2]` converges weakly in `L¹(0, 1)` to `twoStepLp`
as `j → ∞` while maintaining double-integral energy at most `3 / 2`, whereas
`weakLscEnvelope braidesEnergy twoStepLp = ⊤`.

## Main declarations

* Two-step witness: `twoStepFun`, `twoStepFun_def`, `measurable_twoStepFun`, `memLp_twoStepFun`,
  `twoStepLp`, `twoStepLp_def`, `weakLscEnvelope_braidesEnergy_twoStepLp`.
* Everywhere-finite monotone truncation: `boundedMonotoneApprox`, `boundedMonotoneApprox_def`,
  `monotone_boundedMonotoneApprox`, `tendsto_boundedMonotoneApprox`, `boundedMonotoneApprox_lt_top`.
* Refutation of uncoercive monotone approximation: `not_tendsto_weakLscEnvelope_of_monotone_only`,
  `not_tendsto_weakSeqLscEnvelope_of_monotone_only`.

## Source correspondence

* Source paper: `main.tex` (`arXiv:2212.11200`), lines 196–200:
  counterexample to uncoercive monotone convergence of relaxed functionals (`twoStepLp`,
  `boundedMonotoneApprox`, `not_tendsto_weakLscEnvelope_of_monotone_only`,
  `not_tendsto_weakSeqLscEnvelope_of_monotone_only`).

## Formalization Notes

* `main.tex`, lines 196–200 (`arXiv:2212.11200`): the remark states
  that whenever `f_n` increasingly converges to `braidesIntegrand`, the relaxed functionals
  `\overline{F}_n` converge to `\overline{F}`. Without a uniform superlinear coercivity lower
  bound (or similar coercivity hypothesis), `boundedMonotoneApprox` provides an everywhere-finite
  monotone sequence converging pointwise to `braidesIntegrand` for which
  `weakLscEnvelope (doubleIntegral (boundedMonotoneApprox n)) twoStepLp ≤ 3 / 2` for every
  `n ≥ 1`, while `weakLscEnvelope braidesEnergy twoStepLp = ⊤`
  (`not_tendsto_weakLscEnvelope_of_monotone_only`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11200

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-! ### Private measure helpers on half-open subintervals of `(0, 1)` -/

private lemma unitLebesgue_singleton_zero (x : ℝ) : unitLebesgue {x} = 0 := by
  rw [unitLebesgue_apply]
  exact le_antisymm ((measure_mono Set.inter_subset_left).trans_eq (measure_singleton x)) bot_le

private lemma unitLebesgueReal_Ico_of_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitLebesgue.real (Set.Ico a b) = b - a := by
  have : NullSingletonClass unitLebesgue := ⟨unitLebesgue_singleton_zero⟩
  rw [measureReal_congr (Ico_ae_eq_Ioc (μ := unitLebesgue) (a := a) (b := b)),
    unitLebesgueReal_Ioc_of_mem_Icc ha hab hb]

private lemma unitLebesgue_Ico_of_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    unitLebesgue (Set.Ico a b) = ENNReal.ofReal (b - a) := by
  have : NullSingletonClass unitLebesgue := ⟨unitLebesgue_singleton_zero⟩
  rw [measure_congr (Ico_ae_eq_Ioc (μ := unitLebesgue) (a := a) (b := b)),
    unitLebesgue_Ioc_of_mem_Icc ha hb]

private lemma unitLebesgue_Ioo_of_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    unitLebesgue (Set.Ioo a b) = ENNReal.ofReal (b - a) := by
  have : NullSingletonClass unitLebesgue := ⟨unitLebesgue_singleton_zero⟩
  rw [measure_congr (Ioo_ae_eq_Ioc (μ := unitLebesgue) (a := a) (b := b)),
    unitLebesgue_Ioc_of_mem_Icc ha hb]

/-! ### Two-step function with essential oscillation `2` -/

/-- Two-step function on `ℝ` taking value `2` on `(0, 1 / 2]` and `0` elsewhere. -/
def twoStepFun (x : ℝ) : ℝ := 2 * stepIndicatorFun (1 / 2) x

/-- Definitional unfolding of `twoStepFun`. -/
theorem twoStepFun_def (x : ℝ) :
    twoStepFun x = 2 * stepIndicatorFun (1 / 2) x := by rfl

/-- Borel measurability of `twoStepFun`. -/
theorem measurable_twoStepFun : Measurable twoStepFun :=
  measurable_const.mul (measurable_stepIndicatorFun (1 / 2))

/-- Membership of `twoStepFun` in `L¹(0, 1)`. -/
theorem memLp_twoStepFun : MemLp twoStepFun 1 unitLebesgue :=
  (memLp_stepIndicatorFun 1 (1 / 2)).const_smul (2 : ℝ)

/-- The `L¹(0, 1)` class of `twoStepFun`. -/
def twoStepLp : Lp ℝ 1 unitLebesgue :=
  memLp_twoStepFun.toLp twoStepFun

/-- Definitional unfolding of `twoStepLp`. -/
theorem twoStepLp_def : twoStepLp = memLp_twoStepFun.toLp twoStepFun := by rfl

private lemma coeFn_twoStepLp : ⇑twoStepLp =ᵐ[unitLebesgue] twoStepFun :=
  memLp_twoStepFun.coeFn_toLp

/-- `weakLscEnvelope braidesEnergy twoStepLp = ⊤` since `essSupEReal - essInfEReal = 2 > 1`. -/
theorem weakLscEnvelope_braidesEnergy_twoStepLp :
    weakLscEnvelope braidesEnergy twoStepLp = ⊤ := by
  have hnot : ¬ essSupEReal twoStepLp - essInfEReal twoStepLp ≤ 1 := by
    intro hle
    have hinf_le : essInfEReal twoStepLp ≤ 0 := by
      have hpos : 0 < unitLebesgue (Set.Ioo (1 / 2 : ℝ) 1) := by
        rw [unitLebesgue_Ioo_of_mem_Icc (by norm_num) (le_refl 1), ENNReal.ofReal_pos]
        norm_num
      obtain ⟨x, hx, h1, h2⟩ := exists_mem_of_unitLebesgue_pos_ae hpos
        ((ae_essInfEReal_le twoStepLp).and coeFn_twoStepLp)
      have hxnot : ¬ (0 < x ∧ x ≤ 1 / 2) := fun h ↦ not_le.mpr hx.1 h.2
      have hzero : twoStepFun x = 0 := by
        rw [twoStepFun_def, stepIndicatorFun_apply, ite_eq_right_iff.mpr (fun h ↦ (hxnot h).elim),
          mul_zero]
      rwa [h2, hzero, EReal.coe_zero] at h1
    have hsup_ge : (2 : EReal) ≤ essSupEReal twoStepLp := by
      have hpos : 0 < unitLebesgue (Set.Ioc (0 : ℝ) (1 / 2)) := by
        rw [unitLebesgue_Ioc_of_mem_Icc (le_refl 0) (by norm_num), sub_zero, ENNReal.ofReal_pos]
        norm_num
      obtain ⟨x, hx, h1, h2⟩ := exists_mem_of_unitLebesgue_pos_ae hpos
        ((ae_le_essSupEReal twoStepLp).and coeFn_twoStepLp)
      have hx' : 0 < x ∧ x ≤ 1 / 2 := hx
      have htwo : twoStepFun x = 2 := by
        rw [twoStepFun_def, stepIndicatorFun_apply, ite_eq_left_iff.mpr (fun h ↦ (h hx').elim),
          mul_one]
      rwa [h2, htwo] at h1
    have hge2 : (2 : EReal) ≤ essSupEReal twoStepLp - essInfEReal twoStepLp := by
      calc
        (2 : EReal) = (2 : EReal) - 0 := (sub_zero _).symm
        _ ≤ essSupEReal twoStepLp - essInfEReal twoStepLp := EReal.sub_le_sub hsup_ge hinf_le
    have hbad : (2 : EReal) ≤ 1 := hge2.trans hle
    rw [← EReal.coe_one, show (2 : EReal) = ((2 : ℝ) : EReal) by rfl,
      EReal.coe_le_coe_iff] at hbad
    norm_num at hbad
  rw [weakLscEnvelope_braidesEnergy_eq, braidesCharacFormula_eq_top_of_not_essOsc hnot]

/-! ### Bounded monotone truncation `min (braidesIntegrand z) n` -/

/-- Everywhere-finite monotone truncation `n ↦ min (braidesIntegrand z) (n : ℝ≥0∞)`. -/
def boundedMonotoneApprox (n : ℕ) (z : ℝ) : ℝ≥0∞ :=
  min (braidesIntegrand z) (n : ℝ≥0∞)

/-- Definitional unfolding of `boundedMonotoneApprox`. -/
theorem boundedMonotoneApprox_def (n : ℕ) (z : ℝ) :
    boundedMonotoneApprox n z = min (braidesIntegrand z) (n : ℝ≥0∞) := by rfl

/-- `boundedMonotoneApprox` is monotone increasing in `n`. -/
theorem monotone_boundedMonotoneApprox (z : ℝ) :
    Monotone (fun n ↦ boundedMonotoneApprox n z) := fun _ _ hmn ↦
  min_le_min le_rfl (Nat.cast_le.mpr hmn)

/-- `boundedMonotoneApprox n z` converges pointwise to `braidesIntegrand z` for every `z : ℝ`. -/
theorem tendsto_boundedMonotoneApprox (z : ℝ) :
    Tendsto (fun n ↦ boundedMonotoneApprox n z) atTop (𝓝 (braidesIntegrand z)) := by
  have hiSup : (⨆ n : ℕ, boundedMonotoneApprox n z) = braidesIntegrand z := by
    refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
    by_cases hz : braidesIntegrand z = ⊤
    · rw [hz, top_le_iff, iSup_eq_top]
      intro b hb
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.mp hb)
      refine ⟨n, ?_⟩
      simpa [boundedMonotoneApprox_def, hz] using hn
    · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hz
      exact le_iSup_of_le N (by simp [boundedMonotoneApprox_def, hN.le])
  simpa only [hiSup] using tendsto_atTop_iSup (monotone_boundedMonotoneApprox z)

/-- Every truncation `boundedMonotoneApprox n` is everywhere finite. -/
theorem boundedMonotoneApprox_lt_top (n : ℕ) (z : ℝ) :
    boundedMonotoneApprox n z < ⊤ :=
  (min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)

private lemma boundedMonotoneApprox_zero {n : ℕ} (hn : 1 ≤ n) :
    boundedMonotoneApprox n 0 = 1 := by
  rw [boundedMonotoneApprox_def, braidesIntegrand_zero]
  exact min_eq_left (by exact_mod_cast hn)

private lemma boundedMonotoneApprox_one (n : ℕ) : boundedMonotoneApprox n 1 = 0 := by
  simp [boundedMonotoneApprox_def]

private lemma boundedMonotoneApprox_neg_one (n : ℕ) : boundedMonotoneApprox n (-1) = 0 := by
  simp [boundedMonotoneApprox_def]

/-! ### Oscillating concentration sequence converging weakly to `twoStepLp` -/

private noncomputable def counterexampleSeqFun (n j : ℕ) (x : ℝ) : ℝ :=
  if 1 / 2 < x then 0
  else
    let k : ℕ := ⌊x * 2 * ((j : ℝ) + 1)⌋₊
    if x * 2 * ((j : ℝ) + 1) - (k : ℝ) < 1 / (n : ℝ) then (n : ℝ) + 1 else 1

private lemma measurable_counterexampleSeqFun (n j : ℕ) :
    Measurable (counterexampleSeqFun n j) := by
  have h1 : MeasurableSet {x : ℝ | 1 / 2 < x} := measurableSet_Ioi
  have hm_mul : Measurable (fun x : ℝ ↦ x * 2 * ((j : ℝ) + 1)) :=
    (measurable_id.mul_const 2).mul_const _
  have hm_floor : Measurable (fun x : ℝ ↦ (⌊x * 2 * ((j : ℝ) + 1)⌋₊ : ℝ)) :=
    (measurable_from_nat).comp hm_mul.nat_floor
  have hm_diff : Measurable (fun x : ℝ ↦
      x * 2 * ((j : ℝ) + 1) - (⌊x * 2 * ((j : ℝ) + 1)⌋₊ : ℝ)) :=
    hm_mul.sub hm_floor
  have h2 : MeasurableSet {x : ℝ |
      x * 2 * ((j : ℝ) + 1) - (⌊x * 2 * ((j : ℝ) + 1)⌋₊ : ℝ) < 1 / (n : ℝ)} :=
    hm_diff measurableSet_Iio
  change Measurable (fun x : ℝ ↦ if 1 / 2 < x then (0 : ℝ) else
    if x * 2 * ((j : ℝ) + 1) - (⌊x * 2 * ((j : ℝ) + 1)⌋₊ : ℝ) < 1 / (n : ℝ) then
      (n : ℝ) + 1 else 1)
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)

private lemma memLp_counterexampleSeqFun (n j : ℕ) :
    MemLp (counterexampleSeqFun n j) 1 unitLebesgue := by
  refine MemLp.of_bound (measurable_counterexampleSeqFun n j).aestronglyMeasurable
    ((n : ℝ) + 1) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [counterexampleSeqFun]
  split_ifs <;> constructor <;> linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

private noncomputable def counterexampleSeqLp (n j : ℕ) : Lp ℝ 1 unitLebesgue :=
  (memLp_counterexampleSeqFun n j).toLp (counterexampleSeqFun n j)

private lemma coeFn_counterexampleSeqLp (n j : ℕ) :
    ⇑(counterexampleSeqLp n j) =ᵐ[unitLebesgue] counterexampleSeqFun n j :=
  (memLp_counterexampleSeqFun n j).coeFn_toLp

private lemma counterexampleSeqFun_mem_values (n j : ℕ) (x : ℝ) :
    counterexampleSeqFun n j x = 0 ∨ counterexampleSeqFun n j x = 1 ∨
      counterexampleSeqFun n j x = (n : ℝ) + 1 := by
  dsimp only [counterexampleSeqFun]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

private lemma counterexampleSeqFun_setIntegral_subcell {n j k : ℕ} (hn : 1 ≤ n)
    (hk : k < j + 1) :
    ∫ x in Set.Ico ((k : ℝ) / (2 * ((j : ℝ) + 1))) (((k : ℝ) + 1) / (2 * ((j : ℝ) + 1))),
        counterexampleSeqFun n j x ∂unitLebesgue =
      2 * ((((k : ℝ) + 1) / (2 * ((j : ℝ) + 1))) - (k : ℝ) / (2 * ((j : ℝ) + 1))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2j_pos : (0 : ℝ) < 2 * ((j : ℝ) + 1) := by positivity
  have ha : (0 : ℝ) ≤ (k : ℝ) / (2 * ((j : ℝ) + 1)) := by positivity
  have hb : ((k : ℝ) + 1) / (2 * ((j : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h2j_pos (by norm_num)]
    have hk' : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast hk
    linarith
  have hb1 : ((k : ℝ) + 1) / (2 * ((j : ℝ) + 1)) ≤ 1 := hb.trans (by norm_num)
  let c : ℝ := ((k : ℝ) + 1 / (n : ℝ)) / (2 * ((j : ℝ) + 1))
  let A : Set ℝ := Set.Ico ((k : ℝ) / (2 * ((j : ℝ) + 1))) c
  let B : Set ℝ := Set.Ico c (((k : ℝ) + 1) / (2 * ((j : ℝ) + 1)))
  have hinv_le : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
  have hA_le : (k : ℝ) / (2 * ((j : ℝ) + 1)) ≤ c :=
    div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]) h2j_pos.le
  have hc_le : c ≤ ((k : ℝ) + 1) / (2 * ((j : ℝ) + 1)) :=
    div_le_div_of_nonneg_right (by linarith) h2j_pos.le
  have hunion : A ∪ B = Set.Ico ((k : ℝ) / (2 * ((j : ℝ) + 1)))
      (((k : ℝ) + 1) / (2 * ((j : ℝ) + 1))) := by
    ext x
    simp only [Set.mem_union, Set.mem_Ico, A, B]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans_le hc_le⟩
      · exact ⟨hA_le.trans h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge x c with hxc | hxc
      · exact Or.inl ⟨h1, hxc⟩
      · exact Or.inr ⟨hxc, h2⟩
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hxA hxB ↦ not_lt_of_ge hxB.1 hxA.2
  have hEqA : Set.EqOn (counterexampleSeqFun n j) (fun _ ↦ (n : ℝ) + 1) A := by
    intro x hx
    have hx_le : x ≤ 1 / 2 := (hx.2.le.trans hc_le).trans hb
    have hnot : ¬ (1 / 2 < x) := not_lt.mpr hx_le
    have hxlo : (k : ℝ) ≤ x * 2 * ((j : ℝ) + 1) := by
      have := (div_le_iff₀ h2j_pos).mp hx.1
      linarith
    have h1 : x * (2 * ((j : ℝ) + 1)) < (k : ℝ) + 1 / (n : ℝ) := (lt_div_iff₀ h2j_pos).mp hx.2
    have hlt : x * 2 * ((j : ℝ) + 1) - (k : ℝ) < 1 / (n : ℝ) := by linarith
    have hxhi : x * 2 * ((j : ℝ) + 1) < (k : ℝ) + 1 := by linarith
    have hfloor : ⌊x * 2 * ((j : ℝ) + 1)⌋₊ = k :=
      (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) k])).mpr
        ⟨hxlo, by simpa [Nat.cast_add, Nat.cast_one] using hxhi⟩
    dsimp only [counterexampleSeqFun]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), hfloor,
      ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]
  have hEqB : Set.EqOn (counterexampleSeqFun n j) (fun _ ↦ 1) B := by
    intro x hx
    have hx_le : x ≤ 1 / 2 := hx.2.le.trans hb
    have hnot : ¬ (1 / 2 < x) := not_lt.mpr hx_le
    have hxlo : (k : ℝ) ≤ x * 2 * ((j : ℝ) + 1) := by
      have := (div_le_iff₀ h2j_pos).mp (hA_le.trans hx.1)
      linarith
    have hxhi : x * 2 * ((j : ℝ) + 1) < (k : ℝ) + 1 := by
      have := (lt_div_iff₀ h2j_pos).mp hx.2
      linarith
    have hfloor : ⌊x * 2 * ((j : ℝ) + 1)⌋₊ = k :=
      (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) k])).mpr
        ⟨hxlo, by simpa [Nat.cast_add, Nat.cast_one] using hxhi⟩
    have h1 : (k : ℝ) + 1 / (n : ℝ) ≤ x * (2 * ((j : ℝ) + 1)) := (div_le_iff₀ h2j_pos).mp hx.1
    have hge : ¬ (x * 2 * ((j : ℝ) + 1) - (k : ℝ) < 1 / (n : ℝ)) := not_lt.mpr (by linarith)
    dsimp only [counterexampleSeqFun]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), hfloor,
      ite_eq_right_iff.mpr (fun h ↦ (hge h).elim)]
  have hmeasA : MeasurableSet A := measurableSet_Ico
  have hmeasB : MeasurableSet B := measurableSet_Ico
  have hIntA : IntegrableOn (counterexampleSeqFun n j) A unitLebesgue :=
    ((memLp_counterexampleSeqFun n j).integrable le_rfl).integrableOn
  have hIntB : IntegrableOn (counterexampleSeqFun n j) B unitLebesgue :=
    ((memLp_counterexampleSeqFun n j).integrable le_rfl).integrableOn
  have hc1 : c ≤ 1 := hc_le.trans hb1
  have hμA : unitLebesgue.real A = (1 / (n : ℝ)) / (2 * ((j : ℝ) + 1)) := by
    rw [unitLebesgueReal_Ico_of_mem_Icc ha hA_le hc1]
    dsimp only [c]
    ring
  have hμB : unitLebesgue.real B = (1 - 1 / (n : ℝ)) / (2 * ((j : ℝ) + 1)) := by
    rw [unitLebesgueReal_Ico_of_mem_Icc (ha.trans hA_le) hc_le hb1]
    dsimp only [c]
    ring
  rw [← hunion, setIntegral_union hdisj hmeasB hIntA hIntB,
    setIntegral_congr_fun hmeasA hEqA, setIntegral_congr_fun hmeasB hEqB,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hμA, hμB]
  have hjne : 2 * ((j : ℝ) + 1) ≠ 0 := h2j_pos.ne'
  have hnne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp
  ring

private lemma tendsto_toWeakSpace_counterexampleSeqLp {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (counterexampleSeqLp n j))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) twoStepLp)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro φ
  let h : ℝ → ℝ := ⇑((Lp.dualOneEquiv ℝ unitLebesgue).symm φ)
  have hh : Integrable h unitLebesgue := (Lp.memLp _).integrable le_top
  have hval (j : ℕ) : φ (counterexampleSeqLp n j) =
      ∫ x, h x * counterexampleSeqFun n j x ∂unitLebesgue := by
    rw [← Lp.integral_dualOneEquiv_symm_mul φ (counterexampleSeqLp n j)]
    exact integral_congr_ae ((coeFn_counterexampleSeqLp n j).mono fun x hx ↦ by
      dsimp only [h]; rw [hx])
  have htwo_val : φ twoStepLp = ∫ x, h x * twoStepFun x ∂unitLebesgue := by
    rw [← Lp.integral_dualOneEquiv_symm_mul φ twoStepLp]
    exact integral_congr_ae (coeFn_twoStepLp.mono fun x hx ↦ by dsimp only [h]; rw [hx])
  refine Filter.Tendsto.congr (fun j ↦ (hval j).symm) ?_
  rw [htwo_val, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN, g, hg_approx⟩ :=
    (integrable_of_unitLebesgue_integrableOn hh).exists_intervalStep_integral_norm_sub_le
      zero_lt_one (div_pos hε (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1)))
  let s : ℝ → ℝ := intervalStep 0 (1 / (N : ℝ)) g
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hNpos
  have hvol : unitLebesgue = volume.restrict (Set.Ioc 0 1) := by
    rw [unitLebesgue_def, unitIntervalOpen_def]
    exact Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))
  have hs_approx : ∫ x, |s x - h x| ∂unitLebesgue ≤ ε / (2 * ((n : ℝ) + 1)) := by
    rw [hvol]
    simpa [s, Real.norm_eq_abs, sub_zero, one_div] using hg_approx
  have hs_int : Integrable s unitLebesgue := by
    rw [hvol]
    exact integrableOn_intervalStep 0 1 (1 / (N : ℝ)) g
  have hdiff_bdd (j : ℕ) : ∀ᵐ x ∂unitLebesgue, |counterexampleSeqFun n j x - twoStepFun x| ≤
      (n : ℝ) + 1 := by
    filter_upwards [ae_unitLebesgue_mem_unitIntervalOpen] with x hx
    rw [mem_unitIntervalOpen_iff] at hx
    rcases le_or_gt x (1 / 2) with hx_le | hx_gt
    · have hx' : 0 < x ∧ x ≤ 1 / 2 := ⟨hx.1, hx_le⟩
      have htwo : twoStepFun x = 2 := by
        rw [twoStepFun_def, stepIndicatorFun_apply, ite_eq_left_iff.mpr (fun h ↦ (h hx').elim),
          mul_one]
      rw [htwo, abs_le]
      rcases counterexampleSeqFun_mem_values n j x with h0 | h1 | hn1
      · rw [h0]; constructor <;> linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
      · rw [h1]; constructor <;> linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
      · rw [hn1]; constructor <;> linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
    · have hseq : counterexampleSeqFun n j x = 0 := by
        dsimp only [counterexampleSeqFun]
        exact ite_eq_left_iff.mpr (fun h ↦ (h hx_gt).elim)
      have hxnot : ¬ (0 < x ∧ x ≤ 1 / 2) := fun h ↦ not_le.mpr hx_gt h.2
      have htwo : twoStepFun x = 0 := by
        rw [twoStepFun_def, stepIndicatorFun_apply, ite_eq_right_iff.mpr (fun h ↦ (hxnot h).elim),
          mul_zero]
      rw [hseq, htwo, sub_self, abs_zero]
      positivity
  have hc_bdd (j : ℕ) : ∀ᵐ x ∂unitLebesgue, ‖counterexampleSeqFun n j x‖ ≤ (n : ℝ) + 1 :=
    ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      rcases counterexampleSeqFun_mem_values n j x with h0 | h1 | hn1 <;>
        [rw [h0]; rw [h1]; rw [hn1]] <;> constructor <;>
          linarith [show (0 : ℝ) ≤ n from by positivity]
  have ht_bdd : ∀ᵐ x ∂unitLebesgue, ‖twoStepFun x‖ ≤ 2 :=
    ae_of_all _ fun x ↦ by
      rw [twoStepFun_def, stepIndicatorFun_apply, Real.norm_eq_abs]
      split_ifs <;> norm_num
  have hmul_c (j : ℕ) : Integrable (fun x ↦ h x * counterexampleSeqFun n j x) unitLebesgue := by
    simpa only [mul_comm] using
      hh.bdd_mul (measurable_counterexampleSeqFun n j).aestronglyMeasurable (hc_bdd j)
  have hmul_t : Integrable (fun x ↦ h x * twoStepFun x) unitLebesgue := by
    simpa only [mul_comm] using hh.bdd_mul measurable_twoStepFun.aestronglyMeasurable ht_bdd
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (((N : ℝ) + 1) * (‖g‖ * ((n : ℝ) + 1)) / (ε / 2))
  refine ⟨j₀, fun j hj ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hmul_c j) hmul_t]
  have hae_diff : ∀ᵐ x ∂unitLebesgue, ‖counterexampleSeqFun n j x - twoStepFun x‖ ≤ (n : ℝ) + 1 :=
    (hdiff_bdd j).mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx
  have hm_diff : AEStronglyMeasurable (fun x ↦ counterexampleSeqFun n j x - twoStepFun x)
      unitLebesgue :=
    (measurable_counterexampleSeqFun n j).aestronglyMeasurable.sub
      measurable_twoStepFun.aestronglyMeasurable
  have hmul_s : Integrable (fun x ↦ s x * (counterexampleSeqFun n j x - twoStepFun x))
      unitLebesgue := by
    simpa only [mul_comm] using hs_int.bdd_mul hm_diff hae_diff
  have hmul_hs : Integrable (fun x ↦ (h x - s x) * (counterexampleSeqFun n j x - twoStepFun x))
      unitLebesgue := by
    convert (hh.sub hs_int).bdd_mul hm_diff hae_diff using 1
    ext x; simp only [Pi.sub_apply]; ring
  have hsplit : (fun x ↦ h x * counterexampleSeqFun n j x - h x * twoStepFun x) =
      fun x ↦ (h x - s x) * (counterexampleSeqFun n j x - twoStepFun x) +
        s x * (counterexampleSeqFun n j x - twoStepFun x) := by
    ext x; ring
  rw [hsplit, integral_add hmul_hs hmul_s]
  have hterm1 : |∫ x, (h x - s x) * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue| ≤
      ε / 2 := by
    rw [← Real.norm_eq_abs]
    have hnorm_bound :
        ∫ x, ‖(h x - s x) * (counterexampleSeqFun n j x - twoStepFun x)‖ ∂unitLebesgue ≤
          ((n : ℝ) + 1) * ∫ x, |s x - h x| ∂unitLebesgue := by
      rw [← integral_const_mul]
      refine integral_mono_ae hmul_hs.norm ((hs_int.sub hh).abs.const_mul _) ?_
      filter_upwards [hdiff_bdd j] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_sub_comm (h x) (s x), mul_comm]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    calc
      ‖∫ x, (h x - s x) * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue‖
        ≤ ∫ x, ‖(h x - s x) * (counterexampleSeqFun n j x - twoStepFun x)‖ ∂unitLebesgue :=
          norm_integral_le_integral_norm _
      _ ≤ ((n : ℝ) + 1) * ∫ x, |s x - h x| ∂unitLebesgue := hnorm_bound
      _ ≤ ((n : ℝ) + 1) * (ε / (2 * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hs_approx (by positivity)
      _ = ε / 2 := by
          have hnne : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp
  let subcell (k : ℕ) : Set ℝ :=
    Set.Ico ((k : ℝ) / (2 * ((j : ℝ) + 1))) (((k : ℝ) + 1) / (2 * ((j : ℝ) + 1)))
  have h2j_pos : (0 : ℝ) < 2 * ((j : ℝ) + 1) := by positivity
  have hsubcell_eq :
      ∫ x, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue =
        ∑ k ∈ Finset.range (j + 1),
          ∫ x in subcell k, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue := by
    have hzero_hi : ∀ᵐ x ∂unitLebesgue.restrict (Set.Ioo (1 / 2 : ℝ) 1),
        s x * (counterexampleSeqFun n j x - twoStepFun x) = 0 := by
      refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
      have hseq : counterexampleSeqFun n j x = 0 := by
        dsimp only [counterexampleSeqFun]
        exact ite_eq_left_iff.mpr (fun h ↦ (h hx.1).elim)
      have hxnot : ¬ (0 < x ∧ x ≤ 1 / 2) := fun h ↦ not_le.mpr hx.1 h.2
      have htwo : twoStepFun x = 0 := by
        rw [twoStepFun_def, stepIndicatorFun_apply, ite_eq_right_iff.mpr (fun h ↦ (hxnot h).elim),
          mul_zero]
      rw [hseq, htwo, sub_zero, mul_zero]
    have hae_half : ∀ᵐ x ∂unitLebesgue,
        x ∈ (⋃ k ∈ Finset.range (j + 1), subcell k) ∪ Set.Ioo (1 / 2 : ℝ) 1 := by
      have hne0 : ∀ᵐ x ∂unitLebesgue, x ≠ (1 / 2 : ℝ) :=
        ae_iff.mpr (by simpa using unitLebesgue_singleton_zero (1 / 2))
      filter_upwards [ae_unitLebesgue_mem_unitIntervalOpen, hne0] with x hx hne
      rw [mem_unitIntervalOpen_iff] at hx
      rcases lt_or_gt_of_ne hne with hx_lt | hx_gt
      · left
        simp only [Set.mem_iUnion, Finset.mem_range, subcell, Set.mem_Ico]
        let m : ℕ := ⌊x * 2 * ((j : ℝ) + 1)⌋₊
        have hxpos : 0 < x := hx.1
        have hx0 : 0 ≤ x * 2 * ((j : ℝ) + 1) := by positivity
        have hm_lt : m < j + 1 := by
          refine (Nat.floor_lt' (by omega)).mpr ?_
          have hmul1 : x * 2 < 1 := by linarith
          calc
            x * 2 * ((j : ℝ) + 1) < 1 * ((j : ℝ) + 1) :=
              mul_lt_mul_of_pos_right hmul1 (by positivity)
            _ = ((j + 1 : ℕ) : ℝ) := by norm_num
        refine ⟨m, hm_lt, ?_, ?_⟩
        · exact (div_le_iff₀ h2j_pos).mpr (by
            have := Nat.floor_le hx0
            linarith)
        · exact (lt_div_iff₀ h2j_pos).mpr (by
            have := Nat.lt_floor_add_one (x * 2 * ((j : ℝ) + 1))
            linarith)
      · exact Or.inr ⟨hx_gt, hx.2⟩
    let halfSet : Set ℝ := ⋃ k ∈ Finset.range (j + 1), subcell k
    have hdisj_top : Disjoint halfSet (Set.Ioo (1 / 2 : ℝ) 1) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [halfSet, Set.mem_iUnion, Finset.mem_range, subcell, Set.mem_Ico] at hx1
      obtain ⟨k, hk, _, hxk2⟩ := hx1
      have hle : ((k : ℝ) + 1) / (2 * ((j : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h2j_pos (by norm_num)]
        have hk' : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast hk
        linarith
      linarith [hxk2, hle, hx2.1]
    have hdisj_sub :
        (↑(Finset.range (j + 1)) : Set ℕ).Pairwise (Function.onFun Disjoint subcell) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((k₁ : ℝ) + 1) / (2 * ((j : ℝ) + 1)) ≤ (k₂ : ℝ) / (2 * ((j : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) h2j_pos.le
        linarith [hx1.2, hx2.1]
      · have : ((k₂ : ℝ) + 1) / (2 * ((j : ℝ) + 1)) ≤ (k₁ : ℝ) / (2 * ((j : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hgt) h2j_pos.le
        linarith [hx2.2, hx1.1]
    calc
      ∫ x, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue
        = ∫ x in halfSet ∪ Set.Ioo (1 / 2 : ℝ) 1,
            s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue := by
          conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hae_half]
      _ = ∫ x in halfSet, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue +
            ∫ x in Set.Ioo (1 / 2 : ℝ) 1,
              s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue :=
          setIntegral_union hdisj_top measurableSet_Ioo hmul_s.integrableOn hmul_s.integrableOn
      _ = ∫ x in halfSet, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue := by
          rw [integral_congr_ae hzero_hi, integral_zero, add_zero]
      _ = ∑ k ∈ Finset.range (j + 1),
            ∫ x in subcell k, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue :=
          integral_biUnion_finset (Finset.range (j + 1)) (fun _ _ ↦ measurableSet_Ico)
            hdisj_sub (fun _ _ ↦ hmul_s.integrableOn)
  let bad : Finset ℕ := (Finset.range (j + 1)).filter fun k ↦
    ((⌊((k : ℝ) / (2 * ((j : ℝ) + 1))) * (N : ℝ)⌋₊ : ℝ) + 1) / (N : ℝ) ≤
      ((k : ℝ) + 1) / (2 * ((j : ℝ) + 1))
  have hgood (k : ℕ) (hk : k ∈ Finset.range (j + 1)) (hnot : k ∉ bad) :
      ∫ x in subcell k, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue = 0 := by
    simp only [bad, Finset.mem_filter, hk, true_and, not_le] at hnot
    let m : ℕ := ⌊((k : ℝ) / (2 * ((j : ℝ) + 1))) * (N : ℝ)⌋₊
    have hnonneg : 0 ≤ ((k : ℝ) / (2 * ((j : ℝ) + 1))) * (N : ℝ) := by positivity
    have hm_le : 0 + (m : ℝ) * (1 / (N : ℝ)) ≤ (k : ℝ) / (2 * ((j : ℝ) + 1)) := by
      have := mul_le_mul_of_nonneg_right (Nat.floor_le hnonneg) hδ.le
      have h1 : ((k : ℝ) / (2 * ((j : ℝ) + 1))) * (N : ℝ) * (1 / (N : ℝ)) =
          (k : ℝ) / (2 * ((j : ℝ) + 1)) := by field_simp [hNpos.ne']
      simpa only [zero_add, h1] using this
    have hm_hi : ((k : ℝ) + 1) / (2 * ((j : ℝ) + 1)) < 0 + ((m : ℝ) + 1) * (1 / (N : ℝ)) := by
      simpa only [zero_add, mul_one_div] using hnot
    have hconst : ∀ᵐ x ∂unitLebesgue.restrict (subcell k),
        s x = g (0 + (m : ℝ) * (1 / (N : ℝ))) :=
      (ae_restrict_mem measurableSet_Ico).mono fun x hx ↦
        intervalStep_eq hδ g m ⟨hm_le.trans hx.1, hx.2.trans hm_hi⟩
    have hae_mul : (fun x ↦ s x * (counterexampleSeqFun n j x - twoStepFun x))
        =ᵐ[unitLebesgue.restrict (subcell k)]
        fun x ↦ g (0 + (m : ℝ) * (1 / (N : ℝ))) *
          (counterexampleSeqFun n j x - twoStepFun x) :=
      hconst.mono fun x hx ↦ by dsimp only; rw [hx]
    have ha : (0 : ℝ) ≤ (k : ℝ) / (2 * ((j : ℝ) + 1)) := by positivity
    have hab : (k : ℝ) / (2 * ((j : ℝ) + 1)) ≤ ((k : ℝ) + 1) / (2 * ((j : ℝ) + 1)) :=
      div_le_div_of_nonneg_right (by linarith) h2j_pos.le
    have hb : ((k : ℝ) + 1) / (2 * ((j : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h2j_pos (by norm_num)]
      have hk' : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Finset.mem_range.mp hk
      linarith
    have hInt_c : IntegrableOn (counterexampleSeqFun n j) (subcell k) unitLebesgue :=
      ((memLp_counterexampleSeqFun n j).integrable le_rfl).integrableOn
    have hInt_t : IntegrableOn twoStepFun (subcell k) unitLebesgue :=
      (memLp_twoStepFun.integrable le_rfl).integrableOn
    have hc_int : ∫ x in subcell k, counterexampleSeqFun n j x ∂unitLebesgue =
        2 * ((((k : ℝ) + 1) / (2 * ((j : ℝ) + 1))) - (k : ℝ) / (2 * ((j : ℝ) + 1))) :=
      counterexampleSeqFun_setIntegral_subcell hn (Finset.mem_range.mp hk)
    have ht_int : ∫ x in subcell k, twoStepFun x ∂unitLebesgue =
        2 * ((((k : ℝ) + 1) / (2 * ((j : ℝ) + 1))) - (k : ℝ) / (2 * ((j : ℝ) + 1))) := by
      have hae_two : ∀ᵐ x ∂unitLebesgue.restrict (subcell k), twoStepFun x = (2 : ℝ) := by
        have hne0 : ∀ᵐ x ∂unitLebesgue, x ≠ (0 : ℝ) := by
          rw [ae_iff]
          simp [unitLebesgue_singleton_zero 0]
        filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae hne0] with x hx hne
        have hx0 : 0 < x := lt_of_le_of_ne (ha.trans hx.1) hne.symm
        have hx' : 0 < x ∧ x ≤ 1 / 2 := ⟨hx0, hx.2.le.trans hb⟩
        rw [twoStepFun_def, stepIndicatorFun_apply, ite_eq_left_iff.mpr (fun h ↦ (h hx').elim),
          mul_one]
      rw [integral_congr_ae hae_two, setIntegral_const, smul_eq_mul,
        unitLebesgueReal_Ico_of_mem_Icc ha hab (hb.trans (by norm_num)), mul_comm]
    rw [integral_congr_ae hae_mul, integral_const_mul, integral_sub hInt_c hInt_t, hc_int, ht_int,
      sub_self, mul_zero]
  have hbad_card : bad.card ≤ N + 1 := by
    let f (k : ℕ) : ℕ := ⌊((k : ℝ) / (2 * ((j : ℝ) + 1))) * (N : ℝ)⌋₊ + 1
    refine (Finset.card_le_card_of_injOn f (fun k hk ↦ ?_)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)).trans_eq (Finset.card_range (N + 1))
    · simp only [bad, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      have hklt : (k : ℝ) / (2 * ((j : ℝ) + 1)) < 1 := by
        have hk' : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast hk.1
        rw [div_lt_one h2j_pos]
        linarith [show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity]
      have hfloor : ⌊((k : ℝ) / (2 * ((j : ℝ) + 1))) * (N : ℝ)⌋₊ < N := by
        refine (Nat.floor_lt' hN.ne').mpr ?_
        have := mul_lt_mul_of_pos_right hklt hNpos
        simpa using this
      simpa only [Finset.coe_range, Set.mem_Iio, f] using Nat.add_lt_add_right hfloor 1
    · simp only [bad, Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hk₁ hk₂
      have hpt1 : ((f k₁ : ℝ) / (N : ℝ)) ∈
          Set.Ioc ((k₁ : ℝ) / (2 * ((j : ℝ) + 1))) (((k₁ : ℝ) + 1) / (2 * ((j : ℝ) + 1))) := by
        have h1 : (k₁ : ℝ) / (2 * ((j : ℝ) + 1)) < ((f k₁ : ℝ)) / (N : ℝ) := by
          have := Nat.lt_floor_add_one (((k₁ : ℝ) / (2 * ((j : ℝ) + 1))) * (N : ℝ))
          rw [lt_div_iff₀ hNpos]
          simpa only [f, Nat.cast_add, Nat.cast_one] using this
        exact ⟨h1, by simpa only [f, Nat.cast_add, Nat.cast_one] using hk₁.2⟩
      have hpt2 : ((f k₂ : ℝ) / (N : ℝ)) ∈
          Set.Ioc ((k₂ : ℝ) / (2 * ((j : ℝ) + 1))) (((k₂ : ℝ) + 1) / (2 * ((j : ℝ) + 1))) := by
        have h1 : (k₂ : ℝ) / (2 * ((j : ℝ) + 1)) < ((f k₂ : ℝ)) / (N : ℝ) := by
          have := Nat.lt_floor_add_one (((k₂ : ℝ) / (2 * ((j : ℝ) + 1))) * (N : ℝ))
          rw [lt_div_iff₀ hNpos]
          simpa only [f, Nat.cast_add, Nat.cast_one] using this
        exact ⟨h1, by simpa only [f, Nat.cast_add, Nat.cast_one] using hk₂.2⟩
      rw [← heq] at hpt2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((k₁ : ℝ) + 1) / (2 * ((j : ℝ) + 1)) ≤ (k₂ : ℝ) / (2 * ((j : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) h2j_pos.le
        linarith [hpt1.2, hpt2.1]
      · have : ((k₂ : ℝ) + 1) / (2 * ((j : ℝ) + 1)) ≤ (k₁ : ℝ) / (2 * ((j : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hgt) h2j_pos.le
        linarith [hpt2.2, hpt1.1]
  have hterm2 : |∫ x, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue| <
      ε / 2 := by
    rw [hsubcell_eq]
    have hsum_eq : ∑ k ∈ Finset.range (j + 1),
        ∫ x in subcell k, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue =
        ∑ k ∈ bad,
          ∫ x in subcell k, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue := by
      have hsub : bad ⊆ Finset.range (j + 1) := Finset.filter_subset _ _
      rw [← Finset.sum_sdiff hsub]
      have hzero : ∑ k ∈ Finset.range (j + 1) \ bad,
          ∫ x in subcell k, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          hgood k (Finset.mem_sdiff.mp hk).1 (Finset.mem_sdiff.mp hk).2
      rw [hzero, zero_add]
    rw [hsum_eq]
    have hintervalStep_norm : ∀ᵐ x ∂unitLebesgue, ‖s x‖ ≤ ‖g‖ := by
      refine ae_unitLebesgue_mem_unitIntervalOpen.mono fun x hx ↦ ?_
      rw [mem_unitIntervalOpen_iff] at hx
      let i : ℕ := ⌊x / (1 / (N : ℝ))⌋₊
      have hx0 : 0 ≤ x / (1 / (N : ℝ)) := div_nonneg hx.1.le hδ.le
      have hlo : 0 + (i : ℝ) * (1 / (N : ℝ)) ≤ x := by
        have := mul_le_mul_of_nonneg_right (Nat.floor_le hx0) hδ.le
        rw [div_mul_cancel₀ _ hδ.ne'] at this
        simpa only [zero_add] using this
      have hhi : x < 0 + ((i : ℝ) + 1) * (1 / (N : ℝ)) := by
        have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (x / (1 / (N : ℝ)))) hδ
        rw [div_mul_cancel₀ _ hδ.ne'] at this
        simpa only [zero_add] using this
      rw [show s x = intervalStep 0 (1 / (N : ℝ)) g x by rfl, intervalStep_eq hδ g i ⟨hlo, hhi⟩]
      exact g.norm_coe_le_norm _
    have hcell_bound (k : ℕ) (hk : k ∈ bad) :
        |∫ x in subcell k, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue| ≤
          (‖g‖ * ((n : ℝ) + 1)) / (2 * ((j : ℝ) + 1)) := by
      have hk' : k < j + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have ha : (0 : ℝ) ≤ (k : ℝ) / (2 * ((j : ℝ) + 1)) := by positivity
      have hab : (k : ℝ) / (2 * ((j : ℝ) + 1)) ≤ ((k : ℝ) + 1) / (2 * ((j : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (by linarith) h2j_pos.le
      have hb : ((k : ℝ) + 1) / (2 * ((j : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one h2j_pos]
        have hk'' : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast hk'
        linarith [show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity]
      have hμ_sub : unitLebesgue.real (subcell k) = 1 / (2 * ((j : ℝ) + 1)) := by
        rw [unitLebesgueReal_Ico_of_mem_Icc ha hab hb]
        field_simp [h2j_pos.ne']
        ring
      rw [← Real.norm_eq_abs]
      calc
        ‖∫ x in subcell k, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue‖
          ≤ ∫ x in subcell k,
              ‖s x * (counterexampleSeqFun n j x - twoStepFun x)‖ ∂unitLebesgue :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in subcell k, (‖g‖ * ((n : ℝ) + 1)) ∂unitLebesgue := by
            refine integral_mono_ae hmul_s.integrableOn.norm integrableOn_const ?_
            filter_upwards [ae_restrict_of_ae hintervalStep_norm,
              ae_restrict_of_ae (hdiff_bdd j)] with x hgx hdx
            rw [norm_mul, Real.norm_eq_abs (counterexampleSeqFun n j x - twoStepFun x)]
            exact mul_le_mul hgx hdx (abs_nonneg _) (norm_nonneg _)
        _ = (‖g‖ * ((n : ℝ) + 1)) / (2 * ((j : ℝ) + 1)) := by
            rw [setIntegral_const, smul_eq_mul, hμ_sub, mul_comm, mul_one_div]
    have hsum_le :
        |∑ k ∈ bad, ∫ x in subcell k,
            s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue| ≤
          (bad.card : ℝ) * ((‖g‖ * ((n : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ k ∈ bad,
            |∫ x in subcell k, s x * (counterexampleSeqFun n j x - twoStepFun x) ∂unitLebesgue|
          ≤ ∑ _k ∈ bad, ((‖g‖ * ((n : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) :=
            Finset.sum_le_sum hcell_bound
        _ = (bad.card : ℝ) * ((‖g‖ * ((n : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) := by
            simp [Finset.sum_const]
    have hgn : (bad.card : ℝ) * ((‖g‖ * ((n : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) ≤
        ((N : ℝ) + 1) * (‖g‖ * ((n : ℝ) + 1)) / ((j : ℝ) + 1) := by
      have hcard_r : (bad.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hbad_card
      have hdiv_le : (‖g‖ * ((n : ℝ) + 1)) / (2 * ((j : ℝ) + 1)) ≤
          (‖g‖ * ((n : ℝ) + 1)) / ((j : ℝ) + 1) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        linarith [show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity]
      calc
        (bad.card : ℝ) * ((‖g‖ * ((n : ℝ) + 1)) / (2 * ((j : ℝ) + 1)))
          ≤ ((N : ℝ) + 1) * ((‖g‖ * ((n : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ ≤ ((N : ℝ) + 1) * ((‖g‖ * ((n : ℝ) + 1)) / ((j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = ((N : ℝ) + 1) * (‖g‖ * ((n : ℝ) + 1)) / ((j : ℝ) + 1) := mul_div_assoc' _ _ _
    have hlt_half : ((N : ℝ) + 1) * (‖g‖ * ((n : ℝ) + 1)) / ((j : ℝ) + 1) < ε / 2 := by
      have hj0_lt : ((N : ℝ) + 1) * (‖g‖ * ((n : ℝ) + 1)) / (ε / 2) < (j : ℝ) + 1 :=
        hj₀.trans_le (by exact_mod_cast Nat.le_add_right_of_le hj)
      rwa [div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1), ← div_lt_iff₀' (half_pos hε)]
    exact hsum_le.trans_lt (hgn.trans_lt hlt_half)
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma doubleIntegral_boundedMonotoneApprox_counterexample {n j : ℕ} (hn : 1 ≤ n) :
    doubleIntegral (boundedMonotoneApprox n) (counterexampleSeqLp n j) ≤
      ((3 / 2 : ℝ) : EReal) := by
  rw [doubleIntegral_congr_fun_ae _ (coeFn_counterexampleSeqLp n j)]
  let u : ℝ → ℝ := counterexampleSeqFun n j
  let S₀ : Set ℝ := Set.Ioo (1 / 2 : ℝ) 1
  let spikeCell (k : ℕ) : Set ℝ :=
    Set.Ico ((k : ℝ) / (2 * ((j : ℝ) + 1))) (((k : ℝ) + 1 / (n : ℝ)) / (2 * ((j : ℝ) + 1)))
  let S₂ : Set ℝ := ⋃ k ∈ Finset.range (j + 1), spikeCell k
  let S₁ : Set ℝ := Set.Ioo (0 : ℝ) (1 / 2) \ S₂
  have hS₀_meas : MeasurableSet S₀ := measurableSet_Ioo
  have hS₂_meas : MeasurableSet S₂ :=
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico
  have hS₁_meas : MeasurableSet S₁ := measurableSet_Ioo.diff hS₂_meas
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2j_pos : (0 : ℝ) < 2 * ((j : ℝ) + 1) := by positivity
  have hinv_le : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
  have hu_S₀ : ∀ x ∈ S₀, u x = 0 := fun x hx ↦ by
    dsimp only [u, counterexampleSeqFun]
    exact ite_eq_left_iff.mpr (fun h ↦ (h hx.1).elim)
  have hu_S₁ : ∀ x ∈ S₁, u x = 1 := fun x hx ↦ by
    have hx_lo : 0 < x := hx.1.1
    have hx_hi : x < 1 / 2 := hx.1.2
    have hx_not_gt : ¬ (1 / 2 < x) := not_lt.mpr hx_hi.le
    let k : ℕ := ⌊x * 2 * ((j : ℝ) + 1)⌋₊
    have hx0 : 0 ≤ x * 2 * ((j : ℝ) + 1) := by positivity
    have hk_lt : k < j + 1 := by
      refine (Nat.floor_lt' (by omega)).mpr ?_
      have hmul1 : x * 2 < 1 := by linarith
      calc
        x * 2 * ((j : ℝ) + 1) < 1 * ((j : ℝ) + 1) :=
          mul_lt_mul_of_pos_right hmul1 (by positivity)
        _ = ((j + 1 : ℕ) : ℝ) := by norm_num
    have hnot_spike : ¬ (x * 2 * ((j : ℝ) + 1) - (k : ℝ) < 1 / (n : ℝ)) := by
      intro hlt
      refine hx.2 (Set.mem_biUnion (Finset.mem_range.mpr hk_lt) ⟨?_, ?_⟩)
      · exact (div_le_iff₀ h2j_pos).mpr (by have := Nat.floor_le hx0; linarith)
      · exact (lt_div_iff₀ h2j_pos).mpr (by linarith)
    dsimp only [u, counterexampleSeqFun]
    exact (ite_eq_right_iff.mpr (fun h ↦ (hx_not_gt h).elim)).trans
      (ite_eq_right_iff.mpr (fun h ↦ (hnot_spike h).elim))
  have hae_part : ∀ᵐ x ∂unitLebesgue, x ∈ S₀ ∨ x ∈ S₁ ∨ x ∈ S₂ := by
    have hne0 : ∀ᵐ x ∂unitLebesgue, x ≠ (1 / 2 : ℝ) := by
      rw [ae_iff]
      simpa using unitLebesgue_singleton_zero (1 / 2)
    filter_upwards [ae_unitLebesgue_mem_unitIntervalOpen, hne0] with x hx hne
    rw [mem_unitIntervalOpen_iff] at hx
    by_cases hx2 : x ∈ S₂
    · exact Or.inr (Or.inr hx2)
    · rcases lt_or_gt_of_ne hne with hx_lt | hx_gt
      · exact Or.inr (Or.inl ⟨⟨hx.1, hx_lt⟩, hx2⟩)
      · exact Or.inl ⟨hx_gt, hx.2⟩
  let diagProd : Set (ℝ × ℝ) := (S₀ ×ˢ S₀) ∪ (S₁ ×ˢ S₁)
  let badProd : Set (ℝ × ℝ) := (S₂ ×ˢ Set.univ) ∪ (Set.univ ×ˢ S₂)
  have hdiag_meas : MeasurableSet diagProd :=
    (hS₀_meas.prod hS₀_meas).union (hS₁_meas.prod hS₁_meas)
  have hbad_meas : MeasurableSet badProd :=
    (hS₂_meas.prod MeasurableSet.univ).union (MeasurableSet.univ.prod hS₂_meas)
  have hpw_ae : ∀ᵐ p : ℝ × ℝ ∂(unitLebesgue.prod unitLebesgue),
      boundedMonotoneApprox n (u p.1 - u p.2) ≤
        diagProd.indicator (fun _ ↦ (1 : ℝ≥0∞)) p +
          badProd.indicator (fun _ ↦ (n : ℝ≥0∞)) p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_part,
      Measure.quasiMeasurePreserving_snd.ae hae_part] with p hp1 hp2
    by_cases hp_bad : p ∈ badProd
    · rw [Set.indicator_of_mem hp_bad]
      exact (min_le_right _ _).trans le_add_self
    · have hp1_not : p.1 ∉ S₂ := fun h ↦ hp_bad (Or.inl ⟨h, Set.mem_univ _⟩)
      have hp2_not : p.2 ∉ S₂ := fun h ↦ hp_bad (Or.inr ⟨Set.mem_univ _, h⟩)
      have hp1' : p.1 ∈ S₀ ∨ p.1 ∈ S₁ := by
        rcases hp1 with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hp1_not h)
      have hp2' : p.2 ∈ S₀ ∨ p.2 ∈ S₁ := by
        rcases hp2 with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hp2_not h)
      rcases hp1' with hp1_0 | hp1_1 <;> rcases hp2' with hp2_0 | hp2_1
      · have hp_diag : p ∈ diagProd := Or.inl ⟨hp1_0, hp2_0⟩
        rw [Set.indicator_of_mem hp_diag, Set.indicator_of_notMem hp_bad, add_zero,
          hu_S₀ _ hp1_0, hu_S₀ _ hp2_0, sub_self, boundedMonotoneApprox_zero hn]
      · rw [hu_S₀ _ hp1_0, hu_S₁ _ hp2_1, zero_sub, boundedMonotoneApprox_neg_one]
        exact bot_le
      · rw [hu_S₁ _ hp1_1, hu_S₀ _ hp2_0, sub_zero, boundedMonotoneApprox_one]
        exact bot_le
      · have hp_diag : p ∈ diagProd := Or.inr ⟨hp1_1, hp2_1⟩
        rw [Set.indicator_of_mem hp_diag, Set.indicator_of_notMem hp_bad, add_zero,
          hu_S₁ _ hp1_1, hu_S₁ _ hp2_1, sub_self, boundedMonotoneApprox_zero hn]
  have hS₂_measure : unitLebesgue S₂ ≤ ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
    have hdisj_spike : (↑(Finset.range (j + 1)) : Set ℕ).Pairwise
        (Function.onFun Disjoint spikeCell) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      have hk1_hi : ((k₁ : ℝ) + 1 / (n : ℝ)) / (2 * ((j : ℝ) + 1)) ≤
          ((k₁ : ℝ) + 1) / (2 * ((j : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (by linarith) h2j_pos.le
      have hk2_hi : ((k₂ : ℝ) + 1 / (n : ℝ)) / (2 * ((j : ℝ) + 1)) ≤
          ((k₂ : ℝ) + 1) / (2 * ((j : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (by linarith) h2j_pos.le
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((k₁ : ℝ) + 1) / (2 * ((j : ℝ) + 1)) ≤ (k₂ : ℝ) / (2 * ((j : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) h2j_pos.le
        linarith [hx1.2, hk1_hi, hx2.1]
      · have : ((k₂ : ℝ) + 1) / (2 * ((j : ℝ) + 1)) ≤ (k₁ : ℝ) / (2 * ((j : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hgt) h2j_pos.le
        linarith [hx2.2, hk2_hi, hx1.1]
    rw [measure_biUnion_finset hdisj_spike (fun _ _ ↦ measurableSet_Ico)]
    have hcell_meas (k : ℕ) (hk : k ∈ Finset.range (j + 1)) :
        unitLebesgue (spikeCell k) = ENNReal.ofReal ((1 / (n : ℝ)) / (2 * ((j : ℝ) + 1))) := by
      have ha : (0 : ℝ) ≤ (k : ℝ) / (2 * ((j : ℝ) + 1)) := by positivity
      have hb : ((k : ℝ) + 1 / (n : ℝ)) / (2 * ((j : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one h2j_pos]
        have hk' : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Finset.mem_range.mp hk
        linarith [hinv_le, show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity]
      rw [unitLebesgue_Ico_of_mem_Icc ha hb]
      congr 1
      ring
    refine le_of_eq ?_
    calc
      ∑ k ∈ Finset.range (j + 1), unitLebesgue (spikeCell k)
        = ∑ _k ∈ Finset.range (j + 1), ENNReal.ofReal ((1 / (n : ℝ)) / (2 * ((j : ℝ) + 1))) :=
          Finset.sum_congr rfl hcell_meas
      _ = ((j + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / (n : ℝ)) / (2 * ((j : ℝ) + 1))) := by
          simp [Finset.sum_const]
      _ = ENNReal.ofReal (((j : ℝ) + 1) * ((1 / (n : ℝ)) / (2 * ((j : ℝ) + 1)))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          push_cast
          ring
      _ = ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
          congr 1
          have hne : (j : ℝ) + 1 ≠ 0 := by positivity
          field_simp
  have hdiag_le : (unitLebesgue.prod unitLebesgue) diagProd ≤ ENNReal.ofReal (1 / 2) := by
    have hS₀_meas_val : unitLebesgue S₀ = ENNReal.ofReal (1 / 2) := by
      rw [unitLebesgue_Ioo_of_mem_Icc (by norm_num) (le_refl 1)]
      norm_num
    have hS₁_le : unitLebesgue S₁ ≤ ENNReal.ofReal (1 / 2) := by
      refine (measure_mono Set.sdiff_subset).trans_eq ?_
      rw [unitLebesgue_Ioo_of_mem_Icc (le_refl 0) (by norm_num), sub_zero]
    calc
      (unitLebesgue.prod unitLebesgue) diagProd
        ≤ (unitLebesgue.prod unitLebesgue) (S₀ ×ˢ S₀) +
            (unitLebesgue.prod unitLebesgue) (S₁ ×ˢ S₁) := measure_union_le _ _
      _ = unitLebesgue S₀ * unitLebesgue S₀ + unitLebesgue S₁ * unitLebesgue S₁ := by
          rw [Measure.prod_prod, Measure.prod_prod]
      _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) +
            ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) :=
          add_le_add (mul_le_mul' hS₀_meas_val.le hS₀_meas_val.le) (mul_le_mul' hS₁_le hS₁_le)
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have hbad_le : (unitLebesgue.prod unitLebesgue) badProd ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
    have hadd_half : ENNReal.ofReal (1 / (2 * (n : ℝ))) + ENNReal.ofReal (1 / (2 * (n : ℝ))) =
        ENNReal.ofReal (1 / (n : ℝ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      have hnne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
      ring
    calc
      (unitLebesgue.prod unitLebesgue) badProd
        ≤ (unitLebesgue.prod unitLebesgue) (S₂ ×ˢ Set.univ) +
            (unitLebesgue.prod unitLebesgue) (Set.univ ×ˢ S₂) := measure_union_le _ _
      _ = unitLebesgue S₂ * 1 + 1 * unitLebesgue S₂ := by
          rw [Measure.prod_prod, Measure.prod_prod, measure_univ]
      _ = unitLebesgue S₂ + unitLebesgue S₂ := by rw [mul_one, one_mul]
      _ ≤ ENNReal.ofReal (1 / (2 * (n : ℝ))) + ENNReal.ofReal (1 / (2 * (n : ℝ))) :=
          add_le_add hS₂_measure hS₂_measure
      _ = ENNReal.ofReal (1 / (n : ℝ)) := hadd_half
  have hlin_le : ∫⁻ p : ℝ × ℝ, boundedMonotoneApprox n (u p.1 - u p.2)
      ∂(unitLebesgue.prod unitLebesgue) ≤ ENNReal.ofReal (3 / 2) := by
    have h1_meas : Measurable (diagProd.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞))) :=
      measurable_const.indicator hdiag_meas
    have h2_meas : Measurable (badProd.indicator (fun _ : ℝ × ℝ ↦ (n : ℝ≥0∞))) :=
      measurable_const.indicator hbad_meas
    have hn_mul : (n : ℝ≥0∞) * ENNReal.ofReal (1 / (n : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
        mul_one_div_cancel hn_pos.ne', ENNReal.ofReal_one]
    calc
      ∫⁻ p : ℝ × ℝ, boundedMonotoneApprox n (u p.1 - u p.2) ∂(unitLebesgue.prod unitLebesgue)
        ≤ ∫⁻ p : ℝ × ℝ, diagProd.indicator (fun _ ↦ (1 : ℝ≥0∞)) p +
            badProd.indicator (fun _ ↦ (n : ℝ≥0∞)) p ∂(unitLebesgue.prod unitLebesgue) :=
          lintegral_mono_ae hpw_ae
      _ = ∫⁻ p : ℝ × ℝ, diagProd.indicator (fun _ ↦ (1 : ℝ≥0∞)) p
              ∂(unitLebesgue.prod unitLebesgue) +
            ∫⁻ p : ℝ × ℝ, badProd.indicator (fun _ ↦ (n : ℝ≥0∞)) p
              ∂(unitLebesgue.prod unitLebesgue) :=
          lintegral_add_left h1_meas _
      _ = (unitLebesgue.prod unitLebesgue) diagProd +
            (n : ℝ≥0∞) * (unitLebesgue.prod unitLebesgue) badProd := by
          rw [lintegral_indicator hdiag_meas, lintegral_indicator hbad_meas,
            setLIntegral_const, setLIntegral_const, one_mul]
      _ ≤ ENNReal.ofReal (1 / 2) + (n : ℝ≥0∞) * ENNReal.ofReal (1 / (n : ℝ)) :=
          add_le_add hdiag_le (mul_le_mul_right hbad_le _)
      _ = ENNReal.ofReal (3 / 2) := by
          rw [hn_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have hcoe := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlin_le
  rwa [EReal.coe_ennreal_ofReal, max_eq_left (by norm_num)] at hcoe

private lemma weakSeqLscEnvelope_boundedMonotoneApprox_twoStepLp_le
    {n : ℕ} (hn : 1 ≤ n) :
    weakSeqLscEnvelope (doubleIntegral (boundedMonotoneApprox n)) twoStepLp ≤
      ((3 / 2 : ℝ) : EReal) := by
  rw [weakSeqLscEnvelope_def]
  refine (weakSeqLscEnvelopeLp_le_of_tendsto (tendsto_toWeakSpace_counterexampleSeqLp hn)).trans ?_
  refine Filter.liminf_le_of_frequently_le' (Eventually.of_forall (fun j ↦ ?_)).frequently
  exact doubleIntegral_boundedMonotoneApprox_counterexample hn

/-- Refutation of uncoercive monotone finite-integrand approximation for `weakLscEnvelope`:
even though `boundedMonotoneApprox n ↑ braidesIntegrand` pointwise with every
`boundedMonotoneApprox n` everywhere finite,
`weakLscEnvelope (doubleIntegral (boundedMonotoneApprox n)) twoStepLp ≤ 3 / 2` for all `n ≥ 1`
while `weakLscEnvelope braidesEnergy twoStepLp = ⊤`. -/
theorem not_tendsto_weakLscEnvelope_of_monotone_only :
    (∀ z, Monotone (fun n ↦ boundedMonotoneApprox n z)) ∧
      (∀ z, Tendsto (fun n ↦ boundedMonotoneApprox n z) atTop (𝓝 (braidesIntegrand z))) ∧
      (∀ n z, boundedMonotoneApprox n z < ⊤) ∧
      (∀ n, 1 ≤ n →
        weakLscEnvelope (doubleIntegral (boundedMonotoneApprox n)) twoStepLp ≤
          ((3 / 2 : ℝ) : EReal)) ∧
      ¬ Tendsto (fun n ↦ weakLscEnvelope (doubleIntegral (boundedMonotoneApprox n)) twoStepLp)
        atTop (𝓝 (weakLscEnvelope braidesEnergy twoStepLp)) := by
  refine ⟨monotone_boundedMonotoneApprox, tendsto_boundedMonotoneApprox,
    boundedMonotoneApprox_lt_top, ?_, ?_⟩
  · intro n hn
    exact (weakLscEnvelope_le_weakSeqLscEnvelope _ twoStepLp).trans
      (weakSeqLscEnvelope_boundedMonotoneApprox_twoStepLp_le hn)
  · intro hlim
    have hle : weakLscEnvelope braidesEnergy twoStepLp ≤ ((3 / 2 : ℝ) : EReal) :=
      le_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun n hn ↦
        (weakLscEnvelope_le_weakSeqLscEnvelope _ twoStepLp).trans
          (weakSeqLscEnvelope_boundedMonotoneApprox_twoStepLp_le hn)⟩)
    rw [weakLscEnvelope_braidesEnergy_twoStepLp] at hle
    exact (EReal.coe_lt_top (3 / 2 : ℝ)).not_ge hle

/-- Sequential analogue of `not_tendsto_weakLscEnvelope_of_monotone_only`. -/
theorem not_tendsto_weakSeqLscEnvelope_of_monotone_only :
    (∀ n, 1 ≤ n →
      weakSeqLscEnvelope (doubleIntegral (boundedMonotoneApprox n)) twoStepLp ≤
        ((3 / 2 : ℝ) : EReal)) ∧
    ¬ Tendsto (fun n ↦ weakSeqLscEnvelope (doubleIntegral (boundedMonotoneApprox n)) twoStepLp)
      atTop (𝓝 (weakSeqLscEnvelope braidesEnergy twoStepLp)) := by
  refine ⟨fun n hn ↦ weakSeqLscEnvelope_boundedMonotoneApprox_twoStepLp_le hn, fun hlim ↦ ?_⟩
  have hle : weakSeqLscEnvelope braidesEnergy twoStepLp ≤ ((3 / 2 : ℝ) : EReal) :=
    le_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun n hn ↦
      weakSeqLscEnvelope_boundedMonotoneApprox_twoStepLp_le hn⟩)
  rw [weakSeqLscEnvelope_braidesEnergy_eq, ← weakLscEnvelope_braidesEnergy_eq,
    weakLscEnvelope_braidesEnergy_twoStepLp] at hle
  exact (EReal.coe_lt_top (3 / 2 : ℝ)).not_ge hle

end Papers.arxiv_2212_11200

end

end
