module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "From Schwartz space to Mellin transform", arXiv:2207.10706 (v1),
https://arxiv.org/abs/2207.10706. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2207_10706.Basic
public import Papers.arxiv_2207_10706.MellinTransform
public import Papers.arxiv_2207_10706.StructureSpace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2207_10706.FrechetSpace

/-!
# Homeomorphism Between the Structure Space $\Delta(\mathcal{S}(\mathbb{R}_+), \star)$
and $\mathbb{R}$

This module proves that the bijection $\omega : \Delta(\mathcal{S}(\mathbb{R}_+), \star) \to
\mathbb{R}$ (`structureSpaceToReal`) is both continuous and an open map with respect to the weak*
topology on `WeakDual.characterSpace ℝ SchwartzPos`, yielding the homeomorphism
$\Delta(\mathcal{S}(\mathbb{R}_+), \star) \simeq_t \mathbb{R}$ (`structureSpaceHomeo`) and the
factorization of the Mellin transform through the non-unital Gelfand transform.

## Main declarations

* `Papers.arxiv_2207_10706.structureSpaceEnergy`,
  `Papers.arxiv_2207_10706.strictMono_structureSpaceEnergy`,
  `Papers.arxiv_2207_10706.mellinCharacter_sub_smoothBumpOneThree`: the strictly increasing
  auxiliary function $E_c(s) = \int_1^3 (x^s - x^c) \exp(-1/((3-x)(x-1)))\,dx$ and its relation
  to `mellinCharacter`.
* `Papers.arxiv_2207_10706.continuous_structureSpaceToReal`: continuity of $\omega$ on the weak*
  structure space `WeakDual.characterSpace ℝ SchwartzPos`.
* `Papers.arxiv_2207_10706.exists_nhds_and_Icc_integral_lt`: uniform tail integral control for a
  finite family in `SchwartzPos` around any exponent $s_* \in \mathbb{R}$.
* `Papers.arxiv_2207_10706.isOpenMap_structureSpaceToReal`,
  `Papers.arxiv_2207_10706.structureSpaceHomeo`,
  `Papers.arxiv_2207_10706.structureSpaceHomeo_apply`,
  `Papers.arxiv_2207_10706.structureSpaceHomeo_symm_apply`: openness of $\omega$ and the
  structure-space homeomorphism $\Delta(\mathcal{S}(\mathbb{R}_+), \star) \simeq_t \mathbb{R}$.
* `Papers.arxiv_2207_10706.mellinTransform_eq_nonUnitalGelfandTransform`: identification of the
  Mellin transform $\mathfrak{M}_f(s)$ with the Gelfand transform $\gamma(f)(\omega^{-1}(s))$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.10706`, Section 4 lines
906–1100 and Section 5 lines 1111–1113):

* Section 4 (`\label{Ecisincreasing}`, lines 908–927):
  `Papers.arxiv_2207_10706.structureSpaceEnergy`,
  `Papers.arxiv_2207_10706.strictMono_structureSpaceEnergy`.
* Section 4 (`\label{omegaiscontinuous}`, lines 932–975):
  `Papers.arxiv_2207_10706.mellinCharacter_sub_smoothBumpOneThree`,
  `Papers.arxiv_2207_10706.continuous_structureSpaceToReal`.
* Section 4 (`\label{existenceofWsstar}`, lines 979–1050):
  `Papers.arxiv_2207_10706.exists_nhds_and_Icc_integral_lt`.
* Section 4 (`\label{omegaisopen}`, lines 1054–1100):
  `Papers.arxiv_2207_10706.isOpenMap_structureSpaceToReal`,
  `Papers.arxiv_2207_10706.structureSpaceHomeo`.
* Section 5 (lines 1111–1113):
  `Papers.arxiv_2207_10706.mellinTransform_eq_nonUnitalGelfandTransform`.

## Formalization Notes

* In Section 4, Theorem `\label{omegaiscontinuous}` (line 966), the identity
  $m(f) - m_{s_{**}}(f) = \int_0^\infty (x^s - x^{s_{**}}) f(x)\,dx = E_{s_{**}}(s)$ omits the
  $-1$ shift from the character definition $m_s(f) = \int_0^\infty x^{s-1} f(x)\,dx$ (line 791),
  refuted by `Papers.arxiv_2207_10706.mellinCharacter_sub_smoothBumpOneThree_ne_energy`; the
  exact identity is $m_s(f) - m_{s_{**}}(f) = E_{s_{**}-1}(s - 1)$
  (`Papers.arxiv_2207_10706.mellinCharacter_sub_smoothBumpOneThree`).
-/

public section

namespace Papers.arxiv_2207_10706

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal Topology

/-! ### Auxiliary integral $E_c$ and continuity of $\omega$ -/

/-- Auxiliary function $E_c(s) = \int_1^3 (x^s - x^c) \exp(-1/((3-x)(x-1)))\,dx$ for
$c, s \in \mathbb{R}$, realized via `smoothBumpOneThree`. -/
noncomputable def structureSpaceEnergy (c s : ℝ) : ℝ :=
  ∫ x : ℝ in Set.Ioc 1 3, (x ^ s - x ^ c) * smoothBumpOneThree x

/-- Unapplied definitional equality for `Papers.arxiv_2207_10706.structureSpaceEnergy`. -/
theorem structureSpaceEnergy_def (c s : ℝ) :
    structureSpaceEnergy c s =
      ∫ x : ℝ in Set.Ioc 1 3, (x ^ s - x ^ c) * smoothBumpOneThree x := by
  rfl

/-- `structureSpaceEnergy c s` agrees with the explicit exponential integral on `(1, 3]`. -/
theorem structureSpaceEnergy_eq_integral_exp (c s : ℝ) :
    structureSpaceEnergy c s =
      ∫ x : ℝ in Set.Ioc 1 3, (x ^ s - x ^ c) * Real.exp (-1 / ((3 - x) * (x - 1))) := by
  rw [structureSpaceEnergy_def,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hpos : 0 < (3 - x) * (x - 1) := mul_pos (by linarith [hx.2]) (by linarith [hx.1])
  rw [smoothBumpOneThree_apply, expNegInvGlue, ite_eq_right (not_le.mpr hpos)]
  ring_nf

/-- `structureSpaceEnergy c` vanishes at `s = c`. -/
@[simp]
theorem structureSpaceEnergy_self (c : ℝ) : structureSpaceEnergy c c = 0 := by
  simp [structureSpaceEnergy_def]

private theorem integrableOn_structureSpaceEnergy_term (s : ℝ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ s * smoothBumpOneThree x) (Set.Ioc 1 3) := by
  have h0 : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ x ^ s * iteratedDeriv 0 smoothBumpOneThree x) (Set.Ioi 0) :=
    smoothBumpOneThree.integrableOn_rpow_mul_iteratedDeriv s 0
  have hsub : Set.Ioc (1 : ℝ) 3 ⊆ Set.Ioi 0 :=
    fun _ hx ↦ lt_trans zero_lt_one hx.1
  simpa only [iteratedDeriv_zero] using h0.mono_set hsub

/-- Lemma `\label{Ecisincreasing}`: for every `c : ℝ`, `structureSpaceEnergy c` is strictly
increasing on `ℝ`. -/
theorem strictMono_structureSpaceEnergy (c : ℝ) : StrictMono (structureSpaceEnergy c) := by
  intro s₁ s₂ hlt
  have h1 : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (x ^ s₁ - x ^ c) * smoothBumpOneThree x) (Set.Ioc 1 3) :=
    ((integrableOn_structureSpaceEnergy_term s₁).sub
      (integrableOn_structureSpaceEnergy_term c)).congr_fun
      (fun x _ ↦ (sub_mul _ _ _).symm) measurableSet_Ioc
  have h2 : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (x ^ s₂ - x ^ c) * smoothBumpOneThree x) (Set.Ioc 1 3) :=
    ((integrableOn_structureSpaceEnergy_term s₂).sub
      (integrableOn_structureSpaceEnergy_term c)).congr_fun
      (fun x _ ↦ (sub_mul _ _ _).symm) measurableSet_Ioc
  have hdiff : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (x ^ s₂ - x ^ s₁) * smoothBumpOneThree x) (Set.Ioc 1 3) :=
    ((integrableOn_structureSpaceEnergy_term s₂).sub
      (integrableOn_structureSpaceEnergy_term s₁)).congr_fun
      (fun x _ ↦ (sub_mul _ _ _).symm) measurableSet_Ioc
  have hsub_eq : structureSpaceEnergy c s₂ - structureSpaceEnergy c s₁ =
      ∫ x : ℝ in Set.Ioc 1 3, (x ^ s₂ - x ^ s₁) * smoothBumpOneThree x := by
    rw [structureSpaceEnergy_def, structureSpaceEnergy_def, ← MeasureTheory.integral_sub h2 h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    ring
  rw [← sub_pos, hsub_eq, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_
    (hdiff.mono_set Set.Ioo_subset_Ioc_self)).mpr ?_
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hx.1.le hlt.le))
      (smoothBumpOneThree_nonneg x)
  · have hsub_supp : Set.Ioo (1 : ℝ) 3 ⊆
        Function.support (fun x : ℝ ↦ (x ^ s₂ - x ^ s₁) * smoothBumpOneThree x) := by
      intro x hx
      rw [Function.mem_support]
      exact ne_of_gt (mul_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hx.1 hlt))
        (smoothBumpOneThree_pos hx))
    have hvol : MeasureTheory.volume (Set.Ioo (1 : ℝ) 3) = ENNReal.ofReal 2 := by
      rw [Real.volume_Ioo]
      norm_num
    exact lt_of_lt_of_le (by rw [hvol]; simp)
      (MeasureTheory.measure_mono (Set.subset_inter hsub_supp subset_rfl))

/-- Evaluation of `mellinCharacter s - mellinCharacter c` on `smoothBumpOneThree` in terms of
`structureSpaceEnergy`. -/
theorem mellinCharacter_sub_smoothBumpOneThree (s c : ℝ) :
    mellinCharacter s smoothBumpOneThree - mellinCharacter c smoothBumpOneThree =
      structureSpaceEnergy (c - 1) (s - 1) := by
  have hint_eq : ∀ r : ℝ,
      mellinCharacter r smoothBumpOneThree =
        ∫ x : ℝ in Set.Ioc 1 3, x ^ (r - 1) * smoothBumpOneThree x := by
    intro r
    rw [mellinCharacter_apply, mellinCharacterFun_def,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1
    ext x
    by_cases hx : x ∈ Set.Ioo (1 : ℝ) 3
    · have hmem1 : x ∈ Set.Ioi (0 : ℝ) := lt_trans zero_lt_one hx.1
      have hmem2 : x ∈ Set.Ioc (1 : ℝ) 3 := ⟨hx.1, hx.2.le⟩
      simp [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
    · have hzero : smoothBumpOneThree x = 0 := smoothBumpOneThree_eq_zero_of_notMem_Ioo hx
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs <;> simp [hzero]
  rw [hint_eq s, hint_eq c, structureSpaceEnergy_def,
    ← MeasureTheory.integral_sub (integrableOn_structureSpaceEnergy_term (s - 1))
      (integrableOn_structureSpaceEnergy_term (c - 1))]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  ring

/-- Erratum witness for Theorem `\label{omegaiscontinuous}`: at `s = 1`, `c = 0`, and
`f = smoothBumpOneThree`, `m_1(f) - m_0(f) = E_{-1}(0) < E_0(1)` because `1 - x⁻¹ < x - 1` on
`(1, 3)`. -/
theorem mellinCharacter_sub_smoothBumpOneThree_ne_energy :
    mellinCharacter 1 smoothBumpOneThree - mellinCharacter 0 smoothBumpOneThree ≠
      structureSpaceEnergy 0 1 := by
  rw [mellinCharacter_sub_smoothBumpOneThree, structureSpaceEnergy_def, structureSpaceEnergy_def]
  have hlt :
      (∫ x : ℝ in Set.Ioc 1 3, (x ^ ((1 : ℝ) - 1) - x ^ ((0 : ℝ) - 1)) * smoothBumpOneThree x) <
        ∫ x : ℝ in Set.Ioc 1 3, (x ^ (1 : ℝ) - x ^ (0 : ℝ)) * smoothBumpOneThree x := by
    have hdiff : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ ((x ^ (1 : ℝ) - x ^ (0 : ℝ)) -
          (x ^ ((1 : ℝ) - 1) - x ^ ((0 : ℝ) - 1))) * smoothBumpOneThree x) (Set.Ioc 1 3) := by
      have hA := (integrableOn_structureSpaceEnergy_term 1).sub
        (integrableOn_structureSpaceEnergy_term 0)
      have hB := (integrableOn_structureSpaceEnergy_term ((1 : ℝ) - 1)).sub
        (integrableOn_structureSpaceEnergy_term ((0 : ℝ) - 1))
      exact (hA.sub hB).congr_fun (fun x _ ↦ by dsimp; ring) measurableSet_Ioc
    have h1 := ((integrableOn_structureSpaceEnergy_term (1 - 1)).sub
      (integrableOn_structureSpaceEnergy_term (0 - 1))).congr_fun
      (fun x _ ↦ (sub_mul _ _ _).symm) measurableSet_Ioc
    have h2 := ((integrableOn_structureSpaceEnergy_term 1).sub
      (integrableOn_structureSpaceEnergy_term 0)).congr_fun
      (fun x _ ↦ (sub_mul _ _ _).symm) measurableSet_Ioc
    rw [← sub_pos, ← MeasureTheory.integral_sub h2 h1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr :
        (∫ x : ℝ in Set.Ioo 1 3,
          (x ^ (1 : ℝ) - x ^ (0 : ℝ)) * smoothBumpOneThree x -
            (x ^ ((1 : ℝ) - 1) - x ^ ((0 : ℝ) - 1)) * smoothBumpOneThree x) =
          ∫ x : ℝ in Set.Ioo 1 3,
            ((x ^ (1 : ℝ) - x ^ (0 : ℝ)) - (x ^ ((1 : ℝ) - 1) - x ^ ((0 : ℝ) - 1))) *
              smoothBumpOneThree x :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
    rw [hcongr]
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_
      (hdiff.mono_set Set.Ioo_subset_Ioc_self)).mpr ?_
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
      have hx1 : (1 : ℝ) < x := hx.1
      have hx0 : 0 < x := zero_lt_one.trans hx1
      have hpow : x ^ ((1 : ℝ) - 1) - x ^ ((0 : ℝ) - 1) ≤ x ^ (1 : ℝ) - x ^ (0 : ℝ) := by
        norm_num
        rw [Real.rpow_neg_one]
        have hlt_inv : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx1
        have hmul : (x - 1) * x⁻¹ < (x - 1) * 1 := mul_lt_mul_of_pos_left hlt_inv (by linarith)
        have hid : (x - 1) * x⁻¹ = 1 - x⁻¹ := by field_simp [hx0.ne']
        linarith
      exact mul_nonneg (sub_nonneg.mpr hpow) (smoothBumpOneThree_nonneg x)
    · have hsub_supp : Set.Ioo (1 : ℝ) 3 ⊆
          Function.support (fun x : ℝ ↦ ((x ^ (1 : ℝ) - x ^ (0 : ℝ)) -
            (x ^ ((1 : ℝ) - 1) - x ^ ((0 : ℝ) - 1))) * smoothBumpOneThree x) := by
        intro x hx
        have hx1 : (1 : ℝ) < x := hx.1
        have hx0 : 0 < x := zero_lt_one.trans hx1
        rw [Function.mem_support]
        have hpow : x ^ ((1 : ℝ) - 1) - x ^ ((0 : ℝ) - 1) < x ^ (1 : ℝ) - x ^ (0 : ℝ) := by
          norm_num
          rw [Real.rpow_neg_one]
          have hlt_inv : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx1
          have hmul : (x - 1) * x⁻¹ < (x - 1) * 1 := mul_lt_mul_of_pos_left hlt_inv (by linarith)
          have hid : (x - 1) * x⁻¹ = 1 - x⁻¹ := by field_simp [hx0.ne']
          linarith
        exact ne_of_gt (mul_pos (sub_pos.mpr hpow) (smoothBumpOneThree_pos hx))
      have hvol : MeasureTheory.volume (Set.Ioo (1 : ℝ) 3) = ENNReal.ofReal 2 := by
        rw [Real.volume_Ioo]
        norm_num
      exact lt_of_lt_of_le (by rw [hvol]; simp)
        (MeasureTheory.measure_mono (Set.subset_inter hsub_supp subset_rfl))
  exact ne_of_lt hlt

private lemma abs_lt_of_strictMono_abs_lt {E : ℝ → ℝ} (hmono : StrictMono E) {c : ℝ}
    (hc : E c = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ s : ℝ, |E s| < ρ → |s - c| < ε := by
  let ρ : ℝ := min (-E (c - ε)) (E (c + ε))
  have h1 : 0 < -E (c - ε) := by
    have hlt : E (c - ε) < E c := hmono (by linarith)
    linarith
  have h2 : 0 < E (c + ε) := by
    have hlt : E c < E (c + ε) := hmono (by linarith)
    linarith
  refine ⟨ρ, lt_min h1 h2, fun s hs ↦ ?_⟩
  rw [abs_lt] at hs ⊢
  have hlo : c - ε < s := by
    by_contra hle
    push Not at hle
    have hle' : E s ≤ E (c - ε) := hmono.monotone hle
    have hρ : ρ ≤ -E (c - ε) := min_le_left _ _
    linarith [hs.1]
  have hhi : s < c + ε := by
    by_contra hle
    push Not at hle
    have hle' : E (c + ε) ≤ E s := hmono.monotone hle
    have hρ : ρ ≤ E (c + ε) := min_le_right _ _
    linarith [hs.2]
  exact ⟨by linarith, by linarith⟩

/-- Theorem `\label{omegaiscontinuous}`: the inverse bijection
`structureSpaceToReal : WeakDual.characterSpace ℝ SchwartzPos → ℝ` is continuous with respect to
the weak* topology. -/
theorem continuous_structureSpaceToReal : Continuous structureSpaceToReal := by
  rw [continuous_iff_continuousAt]
  intro m₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  let s₀ : ℝ := structureSpaceToReal m₀
  obtain ⟨ρ, hρ, hE⟩ :=
    abs_lt_of_strictMono_abs_lt (strictMono_structureSpaceEnergy (s₀ - 1))
      (structureSpaceEnergy_self (s₀ - 1)) hε
  have heval_cont : Continuous (fun m : WeakDual.characterSpace ℝ SchwartzPos ↦
      m smoothBumpOneThree) :=
    (WeakDual.eval_continuous smoothBumpOneThree).comp continuous_subtype_val
  let W : Set (WeakDual.characterSpace ℝ SchwartzPos) :=
    {m | |m smoothBumpOneThree - m₀ smoothBumpOneThree| < ρ}
  have hW_open : IsOpen W :=
    isOpen_lt ((heval_cont.sub continuous_const).abs) continuous_const
  have hm₀_mem : m₀ ∈ W := by
    change |m₀ smoothBumpOneThree - m₀ smoothBumpOneThree| < ρ
    simpa only [sub_self, abs_zero] using hρ
  filter_upwards [hW_open.mem_nhds hm₀_mem] with m hm
  rw [Real.dist_eq]
  have hm_eq : m smoothBumpOneThree = mellinCharacter (structureSpaceToReal m) smoothBumpOneThree :=
    congrArg (fun φ : WeakDual.characterSpace ℝ SchwartzPos ↦ φ smoothBumpOneThree)
      (eq_mellinCharacter_structureSpaceToReal m)
  have hm₀_eq : m₀ smoothBumpOneThree = mellinCharacter s₀ smoothBumpOneThree :=
    congrArg (fun φ : WeakDual.characterSpace ℝ SchwartzPos ↦ φ smoothBumpOneThree)
      (eq_mellinCharacter_structureSpaceToReal m₀)
  have henergy : |structureSpaceEnergy (s₀ - 1) (structureSpaceToReal m - 1)| < ρ := by
    rw [← mellinCharacter_sub_smoothBumpOneThree, ← hm_eq, ← hm₀_eq]
    exact hm
  have hdiff := hE (structureSpaceToReal m - 1) henergy
  simpa only [sub_sub_sub_cancel_right] using hdiff

/-! ### Uniform tail integral estimate and openness of $\omega$ -/

private theorem integrableOn_and_integral_sdiff_Icc_lt (f : SchwartzPos) (s₀ s : ℝ)
    (hs : s ∈ Set.Ioo (s₀ - 1) (s₀ + 1)) {a b ε : ℝ} (ha_pos : 0 < a) (ha_lt_one : a < 1)
    (hb_gt_one : 1 < b) (hb_pos : 0 < b) {M₁ M₂ : ℝ}
    (hsem₁ : seminorm ⌊s₀ - 2⌋ 0 f ≤ (M₁ - 1) / 2)
    (hsem₂ : seminorm ⌈s₀ + 3⌉ 0 f ≤ (M₂ - 1) / 2)
    (ha_sq_lt : M₁ * a ^ 2 / 2 < ε / 2) (hb_inv_lt : M₂ / b < ε / 2) :
    MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ |f x| * |x ^ s - x ^ s₀|) (Set.Ioi 0 \ Set.Icc a b) ∧
      (∫ x : ℝ in Set.Ioi 0 \ Set.Icc a b, |f x| * |x ^ s - x ^ s₀|) < ε := by
  let α₁ : ℤ := ⌊s₀ - 2⌋
  let α₂ : ℤ := ⌈s₀ + 3⌉
  let C₁ : ℝ := (M₁ - 1) / 2
  let C₂ : ℝ := (M₂ - 1) / 2
  have hC₁_nonneg : 0 ≤ C₁ := (seminorm_nonneg α₁ 0 f).trans hsem₁
  have hC₂_nonneg : 0 ≤ C₂ := (seminorm_nonneg α₂ 0 f).trans hsem₂
  let g : ℝ → ℝ := fun x ↦ |f x| * |x ^ s - x ^ s₀|
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    f.continuousOn.abs.mul
      ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').sub
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne')).abs
  have hg_left_le : ∀ x ∈ Set.Ioc (0 : ℝ) a, g x ≤ M₁ * x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2.trans ha_lt_one.le
    have habs_pow : |x ^ s - x ^ s₀| ≤ 2 * x ^ (s₀ - 1) := by
      have htri : |x ^ s - x ^ s₀| ≤ |x ^ s| + |x ^ s₀| := abs_sub _ _
      rw [abs_of_nonneg (Real.rpow_nonneg hx0.le s),
        abs_of_nonneg (Real.rpow_nonneg hx0.le s₀)] at htri
      have h1 := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hs.1.le
      have h2 := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith : s₀ - 1 ≤ s₀)
      linarith
    have hsem : |f x| ≤ C₁ * x ^ (-α₁) := by
      have h1 := (le_seminorm α₁ 0 f hx0).trans hsem₁
      rw [iteratedDeriv_zero, abs_mul, abs_of_pos (zpow_pos hx0 α₁)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (zpow_nonneg hx0.le (-α₁))
      rw [← mul_assoc, ← zpow_add₀ hx0.ne', neg_add_cancel, zpow_zero, one_mul, mul_comm] at h2
      exact h2
    have hpow_comb : x ^ (-α₁) * x ^ (s₀ - 1) ≤ x := by
      rw [← Real.rpow_intCast x (-α₁), ← Real.rpow_add hx0]
      have hexp : (1 : ℝ) ≤ ((-α₁ : ℤ) : ℝ) + (s₀ - 1) := by
        have hfl : (α₁ : ℝ) ≤ s₀ - 2 := Int.floor_le (s₀ - 2)
        push_cast
        linarith
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hexp
    calc
      g x = |f x| * |x ^ s - x ^ s₀| := rfl
      _ ≤ (C₁ * x ^ (-α₁)) * (2 * x ^ (s₀ - 1)) :=
        mul_le_mul hsem habs_pow (abs_nonneg _) (mul_nonneg hC₁_nonneg (zpow_nonneg hx0.le _))
      _ = 2 * C₁ * (x ^ (-α₁) * x ^ (s₀ - 1)) := by ring
      _ ≤ 2 * C₁ * x := mul_le_mul_of_nonneg_left hpow_comb (by linarith)
      _ ≤ M₁ * x := mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith) hx0.le
  have hg_right_le : ∀ x ∈ Set.Ioi b, g x ≤ M₂ * x ^ (-2 : ℝ) := by
    intro x hx
    have hx1 : 1 ≤ x := hb_gt_one.le.trans hx.le
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have habs_pow : |x ^ s - x ^ s₀| ≤ 2 * x ^ (s₀ + 1) := by
      have htri : |x ^ s - x ^ s₀| ≤ |x ^ s| + |x ^ s₀| := abs_sub _ _
      rw [abs_of_nonneg (Real.rpow_nonneg hx0.le s),
        abs_of_nonneg (Real.rpow_nonneg hx0.le s₀)] at htri
      have h1 := Real.rpow_le_rpow_of_exponent_le hx1 hs.2.le
      have h2 := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : s₀ ≤ s₀ + 1)
      linarith
    have hsem : |f x| ≤ C₂ * x ^ (-α₂) := by
      have h1 := (le_seminorm α₂ 0 f hx0).trans hsem₂
      rw [iteratedDeriv_zero, abs_mul, abs_of_pos (zpow_pos hx0 α₂)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (zpow_nonneg hx0.le (-α₂))
      rw [← mul_assoc, ← zpow_add₀ hx0.ne', neg_add_cancel, zpow_zero, one_mul, mul_comm] at h2
      exact h2
    have hpow_comb : x ^ (-α₂) * x ^ (s₀ + 1) ≤ x ^ (-2 : ℝ) := by
      rw [← Real.rpow_intCast x (-α₂), ← Real.rpow_add hx0]
      have hexp : ((-α₂ : ℤ) : ℝ) + (s₀ + 1) ≤ (-2 : ℝ) := by
        have hcl : s₀ + 3 ≤ (α₂ : ℝ) := Int.le_ceil (s₀ + 3)
        push_cast
        linarith
      exact Real.rpow_le_rpow_of_exponent_le hx1 hexp
    calc
      g x = |f x| * |x ^ s - x ^ s₀| := rfl
      _ ≤ (C₂ * x ^ (-α₂)) * (2 * x ^ (s₀ + 1)) :=
        mul_le_mul hsem habs_pow (abs_nonneg _) (mul_nonneg hC₂_nonneg (zpow_nonneg hx0.le _))
      _ = 2 * C₂ * (x ^ (-α₂) * x ^ (s₀ + 1)) := by ring
      _ ≤ 2 * C₂ * x ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hpow_comb (by linarith)
      _ ≤ M₂ * x ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C₂]; linarith) (Real.rpow_nonneg hx0.le _)
  have hint_left_dom : MeasureTheory.IntegrableOn (fun x : ℝ ↦ M₁ * x) (Set.Ioc 0 a) :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hg_left : MeasureTheory.IntegrableOn g (Set.Ioc 0 a) := by
    refine hint_left_dom.mono'
      ((hg_cont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact hg_left_le x hx
  have hint_right_dom : MeasureTheory.IntegrableOn (fun x : ℝ ↦ M₂ * x ^ (-2 : ℝ)) (Set.Ioi b) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hb_pos).const_mul M₂
  have hg_right : MeasureTheory.IntegrableOn g (Set.Ioi b) := by
    refine hint_right_dom.mono'
      ((hg_cont.mono (fun _ hx ↦ lt_trans hb_pos hx)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact hg_right_le x hx
  have hset_eq : Set.Ioi (0 : ℝ) \ Set.Icc a b = Set.Ioo 0 a ∪ Set.Ioi b := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Icc, not_and_or, not_le, Set.mem_union,
      Set.mem_Ioo]
    exact ⟨fun ⟨hx0, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨hx0, h1⟩) Or.inr,
      fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, Or.inl h1.2⟩) (fun h2 ↦ ⟨lt_trans hb_pos h2, Or.inr h2⟩)⟩
  have hg_union : MeasureTheory.IntegrableOn g (Set.Ioi 0 \ Set.Icc a b) := by
    rw [hset_eq]
    exact (hg_left.mono_set Set.Ioo_subset_Ioc_self).union hg_right
  refine ⟨hg_union, ?_⟩
  have hint_split : (∫ x : ℝ in Set.Ioi 0 \ Set.Icc a b, g x) =
      (∫ x : ℝ in Set.Ioc 0 a, g x) + ∫ x : ℝ in Set.Ioi b, g x := by
    rw [hset_eq, MeasureTheory.setIntegral_union
      (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, show b < x from hx2])
      measurableSet_Ioi (hg_left.mono_set Set.Ioo_subset_Ioc_self) hg_right,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hint_left_val : (∫ x : ℝ in Set.Ioc 0 a, M₁ * x) = M₁ * a ^ 2 / 2 := by
    rw [← intervalIntegral.integral_of_le ha_pos.le, intervalIntegral.integral_const_mul,
      integral_id]
    ring
  have hint_right_val : (∫ x : ℝ in Set.Ioi b, M₂ * x ^ (-2 : ℝ)) = M₂ / b := by
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hb_pos,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring
  have hle_left : (∫ x : ℝ in Set.Ioc 0 a, g x) ≤ M₁ * a ^ 2 / 2 :=
    (MeasureTheory.setIntegral_mono_on hg_left hint_left_dom measurableSet_Ioc hg_left_le).trans_eq
      hint_left_val
  have hle_right : (∫ x : ℝ in Set.Ioi b, g x) ≤ M₂ / b :=
    (MeasureTheory.setIntegral_mono_on hg_right hint_right_dom measurableSet_Ioi
      hg_right_le).trans_eq hint_right_val
  linarith [hint_split, hle_left, hle_right, ha_sq_lt, hb_inv_lt]

/-- Uniform tail estimate for Theorem `\label{omegaisopen}`: for a finite family
`f : ι → SchwartzPos`, a base point `s₀ : ℝ`, and `ε > 0`, there exist an open neighborhood `W` of
`s₀` and constants `0 < a < 1 < b` such that for all `s ∈ W` and all `k`, the integral of
`|f k x| * |x ^ s - x ^ s₀|` outside `[a, b]` is strictly less than `ε`. -/
theorem exists_nhds_and_Icc_integral_lt {ι : Type*} [Finite ι] (f : ι → SchwartzPos)
    (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Set ℝ) (a b : ℝ), IsOpen W ∧ s₀ ∈ W ∧ 0 < a ∧ a < 1 ∧ 1 < b ∧
      ∀ s ∈ W, ∀ k : ι,
        MeasureTheory.IntegrableOn
          (fun x : ℝ ↦ |f k x| * |x ^ s - x ^ s₀|) (Set.Ioi 0 \ Set.Icc a b) ∧
        (∫ x : ℝ in Set.Ioi 0 \ Set.Icc a b, |f k x| * |x ^ s - x ^ s₀|) < ε := by
  let W : Set ℝ := Set.Ioo (s₀ - 1) (s₀ + 1)
  let α₁ : ℤ := ⌊s₀ - 2⌋
  let α₂ : ℤ := ⌈s₀ + 3⌉
  let C₁ : ℝ := ∑ k ∈ (Finite.toFinset (Set.finite_univ : (Set.univ : Set ι).Finite)),
    seminorm α₁ 0 (f k)
  let C₂ : ℝ := ∑ k ∈ (Finite.toFinset (Set.finite_univ : (Set.univ : Set ι).Finite)),
    seminorm α₂ 0 (f k)
  let M₁ : ℝ := 2 * C₁ + 1
  let M₂ : ℝ := 2 * C₂ + 1
  have hC₁_nonneg : 0 ≤ C₁ := Finset.sum_nonneg fun k _ ↦ seminorm_nonneg α₁ 0 (f k)
  have hC₂_nonneg : 0 ≤ C₂ := Finset.sum_nonneg fun k _ ↦ seminorm_nonneg α₂ 0 (f k)
  have hM₁_pos : 0 < M₁ := by linarith
  have hM₂_pos : 0 < M₂ := by linarith
  let a : ℝ := min (1 / 2) (Real.sqrt (ε / (2 * M₁)))
  let b : ℝ := max 2 (2 * M₂ / ε + 1)
  have ha_pos : 0 < a := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hε (by linarith)))
  have ha_lt_one : a < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hb_gt_one : 1 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb_pos : 0 < b := lt_trans zero_lt_one hb_gt_one
  have ha_sq_lt : M₁ * a ^ 2 / 2 < ε / 2 := by
    have ha_le : a ≤ Real.sqrt (ε / (2 * M₁)) := min_le_right _ _
    have hsq : a ^ 2 ≤ ε / (2 * M₁) := by
      nlinarith [Real.sq_sqrt (div_pos hε (by linarith : 0 < 2 * M₁)).le]
    have hmul : 2 * M₁ * a ^ 2 ≤ ε := (le_div_iff₀' (by linarith : 0 < 2 * M₁)).mp hsq
    linarith [mul_pos hM₁_pos (sq_pos_of_pos ha_pos)]
  have hb_inv_lt : M₂ / b < ε / 2 := by
    have hb_gt : 2 * M₂ / ε < b := by
      have hle : 2 * M₂ / ε + 1 ≤ b := le_max_right _ _
      linarith
    rw [div_lt_iff₀ hb_pos]
    have hmul := (div_lt_iff₀ hε).mp hb_gt
    linarith
  refine ⟨W, a, b, isOpen_Ioo, ⟨by linarith, by linarith⟩, ha_pos, ha_lt_one, hb_gt_one, ?_⟩
  intro s hs k
  have hk_le_C₁ : seminorm α₁ 0 (f k) ≤ (M₁ - 1) / 2 := by
    have h1 : seminorm α₁ 0 (f k) ≤ C₁ :=
      Finset.single_le_sum (fun i _ ↦ seminorm_nonneg α₁ 0 (f i))
        ((Set.Finite.mem_toFinset _).mpr (Set.mem_univ k))
    dsimp only [M₁]; linarith
  have hk_le_C₂ : seminorm α₂ 0 (f k) ≤ (M₂ - 1) / 2 := by
    have h1 : seminorm α₂ 0 (f k) ≤ C₂ :=
      Finset.single_le_sum (fun i _ ↦ seminorm_nonneg α₂ 0 (f i))
        ((Set.Finite.mem_toFinset _).mpr (Set.mem_univ k))
    dsimp only [M₂]; linarith
  exact integrableOn_and_integral_sdiff_Icc_lt (f k) s₀ s hs ha_pos ha_lt_one hb_gt_one hb_pos
    hk_le_C₁ hk_le_C₂ ha_sq_lt hb_inv_lt

private theorem dist_mellinCharacter_lt_of_nhds_Icc
    (m₀ : WeakDual.characterSpace ℝ SchwartzPos) (f : SchwartzPos) {s a b ε₀ M : ℝ}
    (ha_pos : 0 < a) (hε₀_pos : 0 < ε₀) (hM_pos : 0 < M)
    (hf_le_M : (∫ x : ℝ in Set.Ioi 0, |f x|) ≤ M)
    (hs_Icc : ∀ x ∈ Set.Icc a b,
      |x ^ (s - 1) - x ^ (structureSpaceToReal m₀ - 1)| < ε₀ / (2 * M))
    (htail_int : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ |f x| * |x ^ (s - 1) - x ^ (structureSpaceToReal m₀ - 1)|)
      (Set.Ioi 0 \ Set.Icc a b))
    (htail_lt : (∫ x : ℝ in Set.Ioi 0 \ Set.Icc a b,
      |f x| * |x ^ (s - 1) - x ^ (structureSpaceToReal m₀ - 1)|) < ε₀ / 4) :
    |(mellinCharacter s : WeakDual ℝ SchwartzPos) f -
      (m₀ : WeakDual ℝ SchwartzPos) f| < ε₀ := by
  let s₀' : ℝ := structureSpaceToReal m₀
  have hm₀_eq : (m₀ : WeakDual ℝ SchwartzPos) f = mellinCharacterFun (s₀' - 1 + 1) f := by
    have h1 := congrArg
      (fun φ : WeakDual.characterSpace ℝ SchwartzPos ↦ (φ : WeakDual ℝ SchwartzPos) f)
      (eq_mellinCharacter_structureSpaceToReal m₀)
    change (m₀ : WeakDual ℝ SchwartzPos) f =
      (mellinCharacter s₀' : WeakDual ℝ SchwartzPos) f at h1
    rw [h1, sub_add_cancel]
    exact mellinCharacter_apply s₀' f
  have hdiff_eq : (mellinCharacter s : WeakDual ℝ SchwartzPos) f -
      (m₀ : WeakDual ℝ SchwartzPos) f =
      ∫ x : ℝ in Set.Ioi 0, (x ^ (s - 1) - x ^ (s₀' - 1)) * f x := by
    rw [hm₀_eq]
    change (mellinCharacter s) f - mellinCharacterFun (s₀' - 1 + 1) f = _
    rw [mellinCharacter_apply, sub_add_cancel, mellinCharacterFun_def, mellinCharacterFun_def]
    have h1 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * f x) (Set.Ioi 0) := by
      simpa [iteratedDeriv_zero] using f.integrableOn_rpow_mul_iteratedDeriv (s - 1) 0
    have h2 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (s₀' - 1) * f x) (Set.Ioi 0) := by
      simpa [iteratedDeriv_zero] using f.integrableOn_rpow_mul_iteratedDeriv (s₀' - 1) 0
    rw [← MeasureTheory.integral_sub h1 h2]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    ring
  have hab_sub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1
  have hfull_int : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ |f x| * |x ^ (s - 1) - x ^ (s₀' - 1)|) (Set.Ioi 0) := by
    have h1 : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ (x ^ (s - 1) - x ^ (s₀' - 1)) * f x) (Set.Ioi 0) := by
      have ha1 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * f x) (Set.Ioi 0) := by
        simpa [iteratedDeriv_zero] using f.integrableOn_rpow_mul_iteratedDeriv (s - 1) 0
      have ha2 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (s₀' - 1) * f x) (Set.Ioi 0) := by
        simpa [iteratedDeriv_zero] using f.integrableOn_rpow_mul_iteratedDeriv (s₀' - 1) 0
      exact (ha1.sub ha2).congr_fun (fun x _ ↦ (sub_mul _ _ _).symm) measurableSet_Ioi
    refine h1.norm.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
  have hsplit_abs :
      (∫ x : ℝ in Set.Ioi 0, |f x| * |x ^ (s - 1) - x ^ (s₀' - 1)|) =
        (∫ x : ℝ in Set.Icc a b, |f x| * |x ^ (s - 1) - x ^ (s₀' - 1)|) +
          ∫ x : ℝ in Set.Ioi 0 \ Set.Icc a b, |f x| * |x ^ (s - 1) - x ^ (s₀' - 1)| := by
    rw [← MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (measurableSet_Ioi.diff measurableSet_Icc)
      (hfull_int.mono_set hab_sub) htail_int, Set.union_sdiff_cancel hab_sub]
  have hf_abs_int : MeasureTheory.IntegrableOn (fun x : ℝ ↦ |f x|) (Set.Ioi 0) := by
    have h0 : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ (1 : ℝ) * iteratedDeriv 0 f x) (Set.Ioi 0) := by
      simpa [zpow_zero] using f.integrableOn_zpow_mul_iteratedDeriv 0 0
    refine h0.norm.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x _
    simp [Real.norm_eq_abs, iteratedDeriv_zero]
  have hIcc_bound :
      (∫ x : ℝ in Set.Icc a b, |f x| * |x ^ (s - 1) - x ^ (s₀' - 1)|) ≤
        (ε₀ / (2 * M)) * ∫ x : ℝ in Set.Ioi 0, |f x| := by
    have h1 : (∫ x : ℝ in Set.Icc a b, |f x| * |x ^ (s - 1) - x ^ (s₀' - 1)|) ≤
        ∫ x : ℝ in Set.Icc a b, |f x| * (ε₀ / (2 * M)) := by
      refine MeasureTheory.setIntegral_mono_on (hfull_int.mono_set hab_sub)
        ((hf_abs_int.mono_set hab_sub).mul_const _) measurableSet_Icc fun x hx ↦ ?_
      exact mul_le_mul_of_nonneg_left (hs_Icc x hx).le (abs_nonneg _)
    have h2 : (∫ x : ℝ in Set.Icc a b, |f x|) ≤ ∫ x : ℝ in Set.Ioi 0, |f x| :=
      MeasureTheory.setIntegral_mono_set hf_abs_int
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hab_sub.eventuallySubset
    rw [MeasureTheory.integral_mul_const, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg hε₀_pos.le (by linarith)))
  have hM_bound : (ε₀ / (2 * M)) * (∫ x : ℝ in Set.Ioi 0, |f x|) ≤ ε₀ / 2 :=
    (mul_le_mul_of_nonneg_left hf_le_M (div_nonneg hε₀_pos.le (by linarith))).trans_eq
      (by field_simp [hM_pos.ne'])
  have habs_int :
      |∫ x : ℝ in Set.Ioi 0, (x ^ (s - 1) - x ^ (s₀' - 1)) * f x| ≤
        ∫ x : ℝ in Set.Ioi 0, |f x| * |x ^ (s - 1) - x ^ (s₀' - 1)| := by
    change ‖∫ x : ℝ in Set.Ioi 0, (x ^ (s - 1) - x ^ (s₀' - 1)) * f x‖ ≤ _
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
  rw [hdiff_eq]
  linarith [habs_int, hsplit_abs, hIcc_bound, hM_bound, htail_lt]

/-- Theorem `\label{omegaisopen}`: the inverse bijection
`structureSpaceToReal : WeakDual.characterSpace ℝ SchwartzPos → ℝ` is an open map with respect to
the weak* topology. -/
theorem isOpenMap_structureSpaceToReal : IsOpenMap structureSpaceToReal := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro s₀ ⟨m₀, hm₀U, rfl⟩
  let s₀' : ℝ := structureSpaceToReal m₀
  have hnhds : U ∈ 𝓝 m₀ := hU.mem_nhds hm₀U
  rw [nhds_induced, Filter.mem_comap] at hnhds
  obtain ⟨V_weak, hV_weak, hV_sub⟩ := hnhds
  have hEmb : Topology.IsEmbedding (fun (m : WeakDual ℝ SchwartzPos) f ↦ m f) :=
    WeakBilin.isEmbedding ContinuousLinearMap.coe_injective
  have hV_comap : V_weak ∈ Filter.comap (fun (m : WeakDual ℝ SchwartzPos) f ↦ m f)
      (𝓝 fun f ↦ (m₀ : WeakDual ℝ SchwartzPos) f) := by
    rwa [← hEmb.isInducing.nhds_eq_comap]
  obtain ⟨W_pi, hW_pi, hW_sub⟩ := Filter.mem_comap.mp hV_comap
  rw [nhds_pi, Filter.mem_pi] at hW_pi
  obtain ⟨I, hI_fin, t_sets, ht_nhds, ht_sub⟩ := hW_pi
  choose δ hδ_pos hδ_sub using fun i : I ↦ Metric.mem_nhds_iff.mp (ht_nhds i)
  let S : Finset SchwartzPos := hI_fin.toFinset
  by_cases hS : S.Nonempty
  · let ε₀ : ℝ := S.attach.inf' (by
      obtain ⟨f, hf⟩ := hS
      exact ⟨⟨f, hf⟩, Finset.mem_attach _ _⟩)
      fun x ↦ δ ⟨x.1, hI_fin.mem_toFinset.mp x.2⟩
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun x _ ↦ hδ_pos _
    obtain ⟨W₀, a, b, hW₀_open, hs₀_W₀, ha_pos, _, _, hW₀_bound⟩ :=
      exists_nhds_and_Icc_integral_lt (fun x : S ↦ x.1) (s₀' - 1) (by linarith : 0 < ε₀ / 4)
    let M : ℝ := 1 + ∑ x ∈ S, ∫ t : ℝ in Set.Ioi 0, |x.1 t|
    have hM_pos : 0 < M := by
      have hsum_nn : 0 ≤ ∑ x ∈ S, ∫ t : ℝ in Set.Ioi 0, |x.1 t| :=
        Finset.sum_nonneg fun f _ ↦ MeasureTheory.setIntegral_nonneg measurableSet_Ioi
          fun _ _ ↦ abs_nonneg _
      linarith
    have hV_Icc_nhds : {s : ℝ | ∀ x ∈ Set.Icc a b,
        |x ^ (s - 1) - x ^ (s₀' - 1)| < ε₀ / (2 * M)} ∈ 𝓝 s₀' := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx ↦ ?_
      have hcont_at : ContinuousAt
          (fun p : ℝ × ℝ ↦ |p.2 ^ (p.1 - 1) - p.2 ^ (s₀' - 1)|) (s₀', x) := by
        have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 ^ (p.1 - 1)) (s₀', x) :=
          continuousAt_snd.rpow (continuousAt_fst.sub continuousAt_const)
            (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')
        have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 ^ (s₀' - 1)) (s₀', x) :=
          continuousAt_snd.rpow continuousAt_const (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')
        exact (h1.sub h2).abs
      have hval0 : |(x : ℝ) ^ (s₀' - 1) - x ^ (s₀' - 1)| < ε₀ / (2 * M) := by
        simpa only [sub_self, abs_zero] using div_pos hε₀_pos (by linarith)
      exact hcont_at.eventually (isOpen_Iio.mem_nhds hval0)
    let V : Set ℝ := {s : ℝ | s - 1 ∈ W₀} ∩
      {s : ℝ | ∀ x ∈ Set.Icc a b, |x ^ (s - 1) - x ^ (s₀' - 1)| < ε₀ / (2 * M)}
    have hV_nhds : V ∈ 𝓝 s₀' :=
      Filter.inter_mem
        ((hW₀_open.preimage (continuous_id.sub continuous_const)).mem_nhds hs₀_W₀) hV_Icc_nhds
    refine Filter.mem_of_superset hV_nhds ?_
    rintro s ⟨hs_W₀, hs_Icc⟩
    refine ⟨mellinCharacter s, ?_, structureSpaceToReal_mellinCharacter s⟩
    refine hV_sub (hW_sub (ht_sub fun f hfI ↦ ?_))
    refine hδ_sub ⟨f, hfI⟩ ?_
    change dist ((mellinCharacter s : WeakDual ℝ SchwartzPos) f)
        ((m₀ : WeakDual ℝ SchwartzPos) f) < δ ⟨f, hfI⟩
    rw [Real.dist_eq]
    have hfS : f ∈ S := hI_fin.mem_toFinset.mpr hfI
    have hε₀_le : ε₀ ≤ δ ⟨f, hfI⟩ :=
      Finset.inf'_le (fun x : S ↦ δ ⟨x.1, hI_fin.mem_toFinset.mp x.2⟩)
        (Finset.mem_attach S ⟨f, hfS⟩)
    have hf_le_M : (∫ x : ℝ in Set.Ioi 0, |f x|) ≤ M := by
      have hmem_le : (∫ x : ℝ in Set.Ioi 0, |f x|) ≤
          ∑ x ∈ S, ∫ t : ℝ in Set.Ioi 0, |x t| :=
        Finset.single_le_sum (fun g _ ↦ MeasureTheory.setIntegral_nonneg measurableSet_Ioi
          fun _ _ ↦ abs_nonneg _) hfS
      dsimp only [M]
      have heq_sum : (∑ x ∈ S, ∫ t : ℝ in Set.Ioi 0, |x.1 t|) =
          ∑ x ∈ S, ∫ t : ℝ in Set.Ioi 0, |x t| := Finset.sum_congr rfl fun _ _ ↦ rfl
      linarith [heq_sum]
    have hW := hW₀_bound (s - 1) hs_W₀ ⟨f, hfS⟩
    exact (dist_mellinCharacter_lt_of_nhds_Icc m₀ f ha_pos hε₀_pos hM_pos hf_le_M
      hs_Icc hW.1 hW.2).trans_le hε₀_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine Filter.mem_of_superset Filter.univ_mem fun s _ ↦ ?_
    refine ⟨mellinCharacter s, hV_sub (hW_sub (ht_sub fun f hfI ↦ ?_)),
      structureSpaceToReal_mellinCharacter s⟩
    have hfS : f ∈ S := hI_fin.mem_toFinset.mpr hfI
    rw [hS] at hfS
    exact absurd hfS (Finset.notMem_empty f)

/-- Theorem:
the map $\omega : \Delta(\mathcal{S}(\mathbb{R}_+), \star) \to \mathbb{R}$ is a homeomorphism
between the structure space with the weak* topology and `ℝ`. -/
noncomputable def structureSpaceHomeo : WeakDual.characterSpace ℝ SchwartzPos ≃ₜ ℝ :=
  structureSpaceEquiv.toHomeomorphOfContinuousOpen
    (by
      have heq : (⇑structureSpaceEquiv) = structureSpaceToReal :=
        funext fun m ↦ structureSpaceEquiv_apply m
      rw [heq]
      exact continuous_structureSpaceToReal)
    (by
      have heq : (⇑structureSpaceEquiv) = structureSpaceToReal :=
        funext fun m ↦ structureSpaceEquiv_apply m
      rw [heq]
      exact isOpenMap_structureSpaceToReal)

/-- Evaluation of `Papers.arxiv_2207_10706.structureSpaceHomeo` agrees with
`structureSpaceToReal`. -/
@[simp]
theorem structureSpaceHomeo_apply (m : WeakDual.characterSpace ℝ SchwartzPos) :
    structureSpaceHomeo m = structureSpaceToReal m := by
  exact structureSpaceEquiv_apply m

/-- Evaluation of `Papers.arxiv_2207_10706.structureSpaceHomeo.symm` agrees with
`mellinCharacter`. -/
@[simp]
theorem structureSpaceHomeo_symm_apply (s : ℝ) :
    structureSpaceHomeo.symm s = mellinCharacter s := by
  exact structureSpaceEquiv_symm_apply s

/-- Section 5 (lines 1111–1113): the Mellin transform $\mathfrak{M}_f(s)$ coincides with the
non-unital Gelfand transform $\gamma(f)$ evaluated at $\omega^{-1}(s) = m_s$. -/
theorem mellinTransform_eq_nonUnitalGelfandTransform (f : SchwartzPos) (s : ℝ) :
    mellinTransform f s = nonUnitalGelfandTransform f (structureSpaceHomeo.symm s) := by
  rw [structureSpaceHomeo_symm_apply, nonUnitalGelfandTransform_apply, mellinCharacter_apply,
    mellinTransform_apply, mellinCharacterFun_def, mellinTransformFun_def]

end Papers.arxiv_2207_10706
