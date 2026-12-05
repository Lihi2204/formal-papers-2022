module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.BranchingDef

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Generation Expectations, Integrability, and Almost-Sure Finiteness

Formalizes the expectation calculations, $L^1$ bounds, and almost-sure finiteness results for the
branching representation of Hillairet and Réveillac, *On the chaotic expansion for counting
processes* (`arXiv:2209.01972`) under standard Lean axioms:

- Multivariate reduced Slivnyak–Mecke evaluation of `branchingChainKernel` integrals against
  `nestedSliceENN` (`lintegral_pi_branchingChainKernel`,
  `lintegral_distinctTuples_branchingChainKernel`).
- Exact generation expectations (`integral_branchingGen_one`, `integral_branchingGen_of_two_le`,
  `integral_branchingGen_eq_iterConv`), geometric $L^1$ bounds (`lintegral_branchingGenENN_le`,
  `lintegral_branchingStieltjesGenENN_le`, `integral_branchingGen_le`), and integrability
  (`integrable_branchingGen`, `integrable_branchingStieltjesGen`).
- Finite total population expectation (`lintegral_branchingSumENN_lt_top`), pathwise almost-sure
  finiteness (`ae_branchingSumENN_lt_top`, `ae_forall_branchingSumENN_lt_top`), and integrability
  (`integrable_branchingSum`).

## Main declarations

- `Papers.«arxiv-2209.01972».nestedSliceENN`,
  `Papers.«arxiv-2209.01972».lintegral_pi_branchingChainKernel`,
  `Papers.«arxiv-2209.01972».lintegral_distinctTuples_branchingChainKernel`.
- `Papers.«arxiv-2209.01972».lintegral_branchingGenENN_one`,
  `Papers.«arxiv-2209.01972».lintegral_branchingGenENN_le`,
  `Papers.«arxiv-2209.01972».lintegral_branchingStieltjesGenENN_le`,
  `Papers.«arxiv-2209.01972».integrable_branchingGen`,
  `Papers.«arxiv-2209.01972».integrable_branchingStieltjesGen`.
- `Papers.«arxiv-2209.01972».integral_branchingGen_one`,
  `Papers.«arxiv-2209.01972».integral_branchingGen_of_two_le`,
  `Papers.«arxiv-2209.01972».integral_branchingGen_eq_iterConv`,
  `Papers.«arxiv-2209.01972».integral_branchingGen_le`.
- `Papers.«arxiv-2209.01972».lintegral_branchingSumENN_lt_top`,
  `Papers.«arxiv-2209.01972».ae_branchingSumENN_lt_top`,
  `Papers.«arxiv-2209.01972».ae_forall_branchingSumENN_lt_top`,
  `Papers.«arxiv-2209.01972».integrable_branchingSum`.

## Source correspondence

- `main.tex`:
  - `\label{defintion:definitinHawkes}`, `\label{section:technicallemmata}`, `\label{lemma:magic}`:
    `integral_branchingGen_eq_iterConv`, `integral_branchingGen_le`,
    `lintegral_branchingSumENN_lt_top`, `ae_forall_branchingSumENN_lt_top`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Product Lebesgue Disintegration and Nested ENNReal Slices -/

/-- Disintegration of `Measure.pi (fun _ : Fin (m + 1) ↦ lebesgueX)` along the last coordinate
via `Fin.snoc`. -/
theorem lintegral_pi_fin_snoc (m : ℕ) {h : (Fin (m + 1) → SpaceX) → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ w : Fin (m + 1) → SpaceX, h w ∂Measure.pi (fun _ ↦ lebesgueX) =
      ∫⁻ y : SpaceX, ∫⁻ x : Fin m → SpaceX, h (Fin.snoc x y)
        ∂Measure.pi (fun _ ↦ lebesgueX) ∂lebesgueX := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ SpaceX) (Fin.last m)).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ lebesgueX)
    (Fin.last m)).symm
  rw [← hmp.lintegral_comp hh, lintegral_prod (fun p ↦ h (e p)) (hh.comp e.measurable).aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_; congr 1; funext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;>
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- Lebesgue integral of `if (θ : ℝ) ≤ c then 1 else 0` against `nnvolume` equals
`ENNReal.ofReal c`. -/
theorem lintegral_nnvolume_le_eq_ofReal (c : ℝ) :
    ∫⁻ θ : ℝ≥0, (if (θ : ℝ) ≤ c then (1 : ℝ≥0∞) else 0) ∂nnvolume = ENNReal.ofReal c := by
  by_cases hc : 0 ≤ c
  · have heq : (fun θ : ℝ≥0 ↦ if (θ : ℝ) ≤ c then (1 : ℝ≥0∞) else 0) =
        (Iic c.toNNReal).indicator 1 := funext fun θ ↦ by
      by_cases h : θ ≤ c.toNNReal
      · rw [indicator_of_mem h, Pi.one_apply,
          ite_eq_left_iff.mpr fun hn ↦ absurd ((Real.le_toNNReal_iff_coe_le hc).mp h) hn]
      · rw [indicator_of_notMem h,
          ite_eq_right_iff.mpr fun hy ↦ absurd ((Real.le_toNNReal_iff_coe_le hc).mpr hy) h]
    rw [heq, lintegral_indicator_one measurableSet_Iic, nnvolume_Iic,
      ENNReal.ofReal_eq_coe_nnreal hc]
    congr 1; ext; exact Real.coe_toNNReal c hc
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hc)]
    convert lintegral_zero (μ := nnvolume) with θ
    exact ite_eq_right_iff.mpr fun h ↦ absurd (θ.coe_nonneg.trans h) hc

/-- Extended-nonnegative recursive nested integral slice along $(s, v]$. -/
def nestedSliceENN (Φ F : ℝ → ℝ≥0∞) : ℕ → ℝ → ℝ → ℝ≥0∞
  | 0, _, _ => 0
  | 1, _, v => F v
  | k + 2, s, v => ∫⁻ w in Ioc s v, Φ (v - w) * nestedSliceENN Φ F (k + 1) s w

/-- Measurability of `nestedSliceENN Φ F n s` for measurable `Φ` and `F`. -/
theorem measurable_nestedSliceENN {Φ F : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) (hF : Measurable F) :
    ∀ (n : ℕ) (s : ℝ), Measurable (nestedSliceENN Φ F n s)
  | 0, _ => measurable_const
  | 1, _ => hF
  | k + 2, s => by
      let K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | s < p.2 ∧ p.2 ≤ p.1}.indicator fun p ↦
        Φ (p.1 - p.2) * nestedSliceENN Φ F (k + 1) s p.2
      have hK : Measurable K := ((hΦ.comp (measurable_fst.sub measurable_snd)).mul
        ((measurable_nestedSliceENN hΦ hF (k + 1) s).comp measurable_snd)).indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst))
      rw [show nestedSliceENN Φ F (k + 2) s = fun v ↦ ∫⁻ w, K (v, w) from funext fun v ↦ by
        rw [nestedSliceENN, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun w ↦ ?_; by_cases hw : s < w ∧ w ≤ v <;> simp [K, hw]]
      exact hK.lintegral_prod_right'

private lemma lintegral_Ioc_sub_le_Ici (Φ : ℝ → ℝ≥0∞) (s v : ℝ) :
    ∫⁻ w in Ioc s v, Φ (v - w) ≤ ∫⁻ y in Ici (0 : ℝ), Φ y := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ici,
    ← lintegral_sub_left_eq_self _ v]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : v - y ∈ Ioc s v
  · rw [indicator_of_mem hy, sub_sub_cancel,
      indicator_of_mem (mem_Ici.mpr (by linarith [hy.2]))]
  · simp [hy]

/-- Geometric upper bound on `nestedSliceENN Φ F (k + 1) s v` when `F` is uniformly bounded by
`M`. -/
theorem nestedSliceENN_le_pow {Φ F : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) {M : ℝ≥0∞}
    (hF : ∀ x, F x ≤ M) (s : ℝ) :
    ∀ (k : ℕ) (v : ℝ),
      nestedSliceENN Φ F (k + 1) s v ≤ M * (∫⁻ y in Ici (0 : ℝ), Φ y) ^ k
  | 0, v => by simp [nestedSliceENN, hF v]
  | k + 1, v => by
      rw [nestedSliceENN]
      calc ∫⁻ w in Ioc s v, Φ (v - w) * nestedSliceENN Φ F (k + 1) s w
        _ ≤ ∫⁻ w in Ioc s v, Φ (v - w) * (M * (∫⁻ y in Ici (0 : ℝ), Φ y) ^ k) :=
            setLIntegral_mono' measurableSet_Ioc fun w _ ↦ by
              gcongr; exact nestedSliceENN_le_pow hΦ hF s k w
        _ = (∫⁻ w in Ioc s v, Φ (v - w)) * (M * (∫⁻ y in Ici (0 : ℝ), Φ y) ^ k) :=
            lintegral_mul_const _ (hΦ.comp (measurable_const.sub measurable_id))
        _ ≤ (∫⁻ y in Ici (0 : ℝ), Φ y) * (M * (∫⁻ y in Ici (0 : ℝ), Φ y) ^ k) :=
            mul_le_mul_of_nonneg_right (lintegral_Ioc_sub_le_Ici Φ s v) zero_le
        _ = M * (∫⁻ y in Ici (0 : ℝ), Φ y) ^ (k + 1) := by rw [pow_succ]; ring

/-- Local congruence of `nestedSliceENN` when `F₁` and `F₂` agree on `(s, U]`. -/
theorem nestedSliceENN_congr_Ioc (Φ : ℝ → ℝ≥0∞) {F₁ F₂ : ℝ → ℝ≥0∞} {s U : ℝ}
    (hF : ∀ r ∈ Ioc s U, F₁ r = F₂ r) :
    ∀ {n : ℕ}, (2 ≤ n → ∀ v ≤ U, nestedSliceENN Φ F₁ n s v = nestedSliceENN Φ F₂ n s v) ∧
      (∀ v ∈ Ioc s U, nestedSliceENN Φ F₁ n s v = nestedSliceENN Φ F₂ n s v)
  | 0 => ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | 1 => ⟨fun h ↦ absurd h (by omega), fun v hv ↦ hF v hv⟩
  | k + 2 => by
      have ih := (nestedSliceENN_congr_Ioc Φ hF (n := k + 1)).2
      have hmain : ∀ v ≤ U,
          nestedSliceENN Φ F₁ (k + 2) s v = nestedSliceENN Φ F₂ (k + 2) s v :=
        fun v hv ↦ setLIntegral_congr_fun measurableSet_Ioc fun w hw ↦
          congrArg (Φ (v - w) * ·) (ih w ⟨hw.1, hw.2.trans hv⟩)
      exact ⟨fun _ ↦ hmain, fun v hv ↦ hmain v hv.2⟩

/-- Almost-everywhere identification of `ENNReal.ofReal (nestedSlice Φ f n s v)` with
`nestedSliceENN` on `[s, ∞)`. -/
theorem ae_ofReal_nestedSlice_eq {Φ f : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) (hfm : Measurable f)
    (hf₀ : ∀ t ≥ 0, 0 ≤ f t) (hfi : IntegrableOn f (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    ∀ n : ℕ, 1 ≤ n → ∀ᵐ v ∂(volume.restrict (Ici s)),
      ENNReal.ofReal (nestedSlice Φ f n s v) =
        nestedSliceENN (fun x ↦ ENNReal.ofReal (Φ x)) (fun x ↦ ENNReal.ofReal (f x)) n s v
  | 0, hn => absurd hn (by omega)
  | 1, _ => Filter.Eventually.of_forall fun v ↦ by simp [nestedSlice_one, nestedSliceENN]
  | k + 2, _ => by
      have ih := ae_ofReal_nestedSlice_eq hΦ hfm hf₀ hfi hs (k + 1) (by omega)
      let G : ℝ → ℝ := (Ici s).indicator (nestedSlice Φ f (k + 1) s)
      have hGm : Measurable G :=
        (measurable_nestedSlice hΦ.measurable hfm (k + 1) s).indicator measurableSet_Ici
      have hG₀ : ∀ t ≥ 0, 0 ≤ G t := fun t _ ↦
        indicator_nonneg (fun w hw ↦ nestedSlice_nonneg hΦ.nonneg hf₀ hs (k + 1) w hw) t
      have hGi : IntegrableOn G (Ici 0) := ((integrable_indicator_iff measurableSet_Ici).mpr
        (integrableOn_nestedSlice hΦ.measurable hΦ.nonneg hΦ.integrableOn hfm hfi hs
          (n := k + 1) (by omega))).integrableOn
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hs)
        (ae_integrableOn_Icc_mul_sub hΦ.measurable hGm hΦ.nonneg hG₀ hΦ.integrableOn hGi)]
        with v hvIcc
      have hint : IntegrableOn (fun w ↦ Φ (v - w) * nestedSlice Φ f (k + 1) s w) (Ioc s v) := by
        refine ⟨((hΦ.measurable.comp (measurable_const.sub measurable_id)).mul
          (measurable_nestedSlice hΦ.measurable hfm (k + 1) s)).aestronglyMeasurable,
          lt_of_le_of_lt ?_ hvIcc.2⟩
        dsimp only [HasFiniteIntegral]
        rw [← lintegral_indicator measurableSet_Ioc,
          ← lintegral_indicator measurableSet_Icc, ← lintegral_sub_left_eq_self _ v]
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : v - y ∈ Ioc s v
        · have hyIcc : y ∈ Icc 0 v := ⟨by linarith [hy.2], by linarith [hs, hy.1]⟩
          have hwIci : v - y ∈ Ici s := hy.1.le
          rw [indicator_of_mem hy, indicator_of_mem hyIcc, sub_sub_cancel]
          simp only [G, indicator_of_mem hwIci, mul_comm (Φ y)]
          exact le_rfl
        · simp [hy]
      have hnn : ∀ w ∈ Ioc s v, 0 ≤ Φ (v - w) * nestedSlice Φ f (k + 1) s w := fun w hw ↦
        mul_nonneg (hΦ.nonneg (v - w) (sub_nonneg.mpr hw.2))
          (nestedSlice_nonneg hΦ.nonneg hf₀ hs (k + 1) w hw.1.le)
      rw [nestedSlice_succ Φ f (by omega) s v, ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc hnn), nestedSliceENN]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Ioc s v ⊆ Ici s from fun _ h ↦ h.1.le) ih, ae_restrict_mem measurableSet_Ioc]
        with w hw_eq hw
      rw [ENNReal.ofReal_mul (hΦ.nonneg (v - w) (sub_nonneg.mpr hw.2)), hw_eq]

/-! ### 2. Branching Chain Expectations, $L^1$ Bounds, and Finiteness -/

/-- Product Lebesgue integral of `ψ (x (Fin.last m)).1 * branchingChainKernel μ Φ (m + 1) x`. -/
theorem lintegral_pi_branchingChainKernel (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    ∀ (m : ℕ) {ψ : ℝ≥0 → ℝ≥0∞}, Measurable ψ →
      ∫⁻ x : Fin (m + 1) → SpaceX,
        ψ (x (Fin.last m)).1 * branchingChainKernel μ Φ (m + 1) x
          ∂Measure.pi (fun _ ↦ lebesgueX) =
      ENNReal.ofReal μ * ∫⁻ u in Ioi (0 : ℝ), ψ u.toNNReal *
        nestedSliceENN (fun r ↦ ENNReal.ofReal (Φ r))
          ((Ioi (0 : ℝ)).indicator 1) (m + 1) 0 u
  | 0, ψ, hψ => by
    have hh : Measurable fun x : Fin 1 → SpaceX ↦
        ψ (x (Fin.last 0)).1 * branchingChainKernel μ Φ 1 x :=
      (hψ.comp (measurable_fst.comp (measurable_pi_apply (Fin.last 0)))).mul
        (measurable_branchingChainKernel μ hΦ 1)
    rw [lintegral_pi_fin_snoc 0 hh]
    have hpi0 (y : SpaceX) :
        ∫⁻ z : Fin 0 → SpaceX, ψ ((Fin.snoc z y : Fin 1 → SpaceX) (Fin.last 0)).1 *
          branchingChainKernel μ Φ 1 (Fin.snoc z y) ∂Measure.pi (fun _ ↦ lebesgueX) =
        ψ y.1 * branchingChainKernel μ Φ 1 (fun _ ↦ y) := by
      have hconst : (fun z : Fin 0 → SpaceX ↦
          ψ ((Fin.snoc z y : Fin 1 → SpaceX) (Fin.last 0)).1 *
            branchingChainKernel μ Φ 1 (Fin.snoc z y)) =
          fun _ ↦ ψ y.1 * branchingChainKernel μ Φ 1 (fun _ ↦ y) := funext fun z ↦ by
        rw [Fin.snoc_last, show Fin.snoc (α := fun _ ↦ SpaceX) z y = fun _ ↦ y from
          funext fun i ↦ by
            rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
            · exact j.elim0
            · rw [Fin.snoc_last]]
      rw [hconst, lintegral_const, Measure.pi_univ, Fintype.prod_empty, mul_one]
    simp_rw [hpi0, branchingChainKernel_one, lebesgueX_def]
    have hy_m : Measurable fun y : SpaceX ↦
        ψ y.1 * (by classical exact if 0 < y.1 ∧ (y.2 : ℝ) ≤ μ then (1 : ℝ≥0∞) else 0) := by
      convert (hψ.comp measurable_fst).mul ((measurable_branchingChainKernel μ hΦ 1).comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_id)) using 1
      funext y; simp [branchingChainKernel_one]
    rw [lintegral_prod _ hy_m.aemeasurable]
    have h_inner (v : ℝ≥0) : ∫⁻ θ : ℝ≥0,
        ψ v * (by classical exact if 0 < v ∧ (θ : ℝ) ≤ μ then (1 : ℝ≥0∞) else 0) ∂nnvolume =
        ENNReal.ofReal μ * if 0 < v then ψ v else 0 := by
      by_cases hv : 0 < v
      · have heq : (fun θ : ℝ≥0 ↦
            ψ v * (by classical exact if 0 < v ∧ (θ : ℝ) ≤ μ then (1 : ℝ≥0∞) else 0)) =
            fun θ : ℝ≥0 ↦ ψ v * (if (θ : ℝ) ≤ μ then 1 else 0) := funext fun θ ↦ by simp [hv]
        have hm_ind : Measurable fun θ : ℝ≥0 ↦ if (θ : ℝ) ≤ μ then (1 : ℝ≥0∞) else 0 :=
          Measurable.ite (measurableSet_le NNReal.continuous_coe.measurable measurable_const)
            measurable_const measurable_const
        rw [heq, lintegral_const_mul _ hm_ind, lintegral_nnvolume_le_eq_ofReal μ,
          ite_eq_left_iff.mpr fun h ↦ absurd hv h, mul_comm]
      · simp [hv]
    simp_rw [h_inner]
    have hm_if : Measurable fun v : ℝ≥0 ↦ if 0 < v then ψ v else 0 :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) hψ measurable_const
    rw [lintegral_const_mul _ hm_if, lintegral_nnvolume_eq_lintegral_Ioi hψ]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    simp [nestedSliceENN, indicator_of_mem hu]
  | k + 1, ψ, hψ => by
    let Φₑ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Φ r)
    let F₀ : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator 1
    have hΦₑ : Measurable Φₑ := ENNReal.measurable_ofReal.comp hΦ
    have hh : Measurable fun x : Fin (k + 2) → SpaceX ↦
        ψ (x (Fin.last (k + 1))).1 * branchingChainKernel μ Φ (k + 2) x :=
      (hψ.comp (measurable_fst.comp (measurable_pi_apply (Fin.last (k + 1))))).mul
        (measurable_branchingChainKernel μ hΦ (k + 2))
    rw [lintegral_pi_fin_snoc (k + 1) hh]; nth_rw 1 [lebesgueX_def]
    have hprod_m : Measurable fun y : SpaceX ↦
        ∫⁻ z : Fin (k + 1) → SpaceX,
          ψ ((Fin.snoc z y : Fin (k + 2) → SpaceX) (Fin.last (k + 1))).1 *
            branchingChainKernel μ Φ (k + 2) (Fin.snoc z y)
          ∂Measure.pi (fun _ ↦ lebesgueX) :=
      (hh.comp (measurable_snoc_fn measurable_snd measurable_fst)).lintegral_prod_right'
    rw [lintegral_prod _ hprod_m.aemeasurable]
    have hv_step (v : ℝ≥0) : ∫⁻ θ : ℝ≥0, ∫⁻ z : Fin (k + 1) → SpaceX,
        ψ ((Fin.snoc z (v, θ) : Fin (k + 2) → SpaceX) (Fin.last (k + 1))).1 *
          branchingChainKernel μ Φ (k + 2) (Fin.snoc z (v, θ))
        ∂Measure.pi (fun _ ↦ lebesgueX) ∂nnvolume =
        ENNReal.ofReal μ * if 0 < v then
          ψ v * nestedSliceENN Φₑ F₀ (k + 2) 0 (v : ℝ) else 0 := by
      have hswap_m : Measurable fun q : ℝ≥0 × (Fin (k + 1) → SpaceX) ↦
          ψ ((Fin.snoc q.2 (v, q.1) : Fin (k + 2) → SpaceX) (Fin.last (k + 1))).1 *
            branchingChainKernel μ Φ (k + 2) (Fin.snoc q.2 (v, q.1)) :=
        hh.comp (measurable_snoc_fn measurable_snd (measurable_const.prodMk measurable_fst))
      rw [lintegral_lintegral_swap hswap_m.aemeasurable]
      let ψv : ℝ≥0 → ℝ≥0∞ := fun w ↦ if w ≤ v then Φₑ ((v : ℝ) - (w : ℝ)) else 0
      have hψv : Measurable ψv :=
        Measurable.ite (measurableSet_le measurable_id measurable_const)
          (hΦₑ.comp (measurable_const.sub NNReal.continuous_coe.measurable)) measurable_const
      have hz_eq (z : Fin (k + 1) → SpaceX) : ∫⁻ θ : ℝ≥0,
          ψ ((Fin.snoc z (v, θ) : Fin (k + 2) → SpaceX) (Fin.last (k + 1))).1 *
            branchingChainKernel μ Φ (k + 2) (Fin.snoc z (v, θ)) ∂nnvolume =
          ψ v * (ψv (z (Fin.last k)).1 * branchingChainKernel μ Φ (k + 1) z) := by
        have hθ_fn (θ : ℝ≥0) :
            ψ ((Fin.snoc z (v, θ) : Fin (k + 2) → SpaceX) (Fin.last (k + 1))).1 *
              branchingChainKernel μ Φ (k + 2) (Fin.snoc z (v, θ)) =
            (ψ v * branchingChainKernel μ Φ (k + 1) z) *
              by classical exact if (z (Fin.last k)).1 ≤ v ∧
                (θ : ℝ) ≤ Φ ((v : ℝ) - ((z (Fin.last k)).1 : ℝ)) then 1 else 0 := by
          rw [Fin.snoc_last, branchingChainKernel_snoc, mul_assoc]
        simp_rw [hθ_fn]
        by_cases hw : (z (Fin.last k)).1 ≤ v
        · have heq : (fun θ : ℝ≥0 ↦ (ψ v * branchingChainKernel μ Φ (k + 1) z) *
              by classical exact if (z (Fin.last k)).1 ≤ v ∧
                (θ : ℝ) ≤ Φ ((v : ℝ) - ((z (Fin.last k)).1 : ℝ)) then 1 else 0) =
              fun θ : ℝ≥0 ↦ (ψ v * branchingChainKernel μ Φ (k + 1) z) *
                (if (θ : ℝ) ≤ Φ ((v : ℝ) - ((z (Fin.last k)).1 : ℝ)) then 1 else 0) :=
            funext fun θ ↦ by simp [hw]
          have hm_ind : Measurable fun θ : ℝ≥0 ↦
              if (θ : ℝ) ≤ Φ ((v : ℝ) - ((z (Fin.last k)).1 : ℝ)) then (1 : ℝ≥0∞) else 0 :=
            Measurable.ite (measurableSet_le NNReal.continuous_coe.measurable measurable_const)
              measurable_const measurable_const
          rw [heq, lintegral_const_mul _ hm_ind, lintegral_nnvolume_le_eq_ofReal]
          dsimp only [ψv, Φₑ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]; ring
        · simp [ψv, hw]
      simp_rw [hz_eq]
      have hm_z : Measurable fun z : Fin (k + 1) → SpaceX ↦
          ψv (z (Fin.last k)).1 * branchingChainKernel μ Φ (k + 1) z :=
        (hψv.comp (measurable_fst.comp (measurable_pi_apply (Fin.last k)))).mul
          (measurable_branchingChainKernel μ hΦ (k + 1))
      rw [lintegral_const_mul (ψ v) hm_z, lintegral_pi_branchingChainKernel μ hΦ k hψv]
      by_cases hv : 0 < v
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, ← mul_assoc, mul_comm (ψ v), mul_assoc]
        congr 2
        rw [nestedSliceENN, ← lintegral_indicator measurableSet_Ioi,
          ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun w ↦ ?_
        by_cases hw0 : 0 < w
        · have hw_coe : (w.toNNReal : ℝ) = w := Real.coe_toNNReal w hw0.le
          have hw_le : w.toNNReal ≤ v ↔ w ≤ (v : ℝ) := by rw [← NNReal.coe_le_coe, hw_coe]
          by_cases hwv : w ≤ (v : ℝ)
          · simp [ψv, Φₑ, F₀, hw0, hwv, hw_le.mpr hwv, max_eq_left hw0.le]
          · simp [ψv, hw0, hwv, mt hw_le.mp hwv]
        · simp [hw0, show w ∉ Ioc 0 (v : ℝ) from fun h ↦ hw0 h.1]
      · have hv0 : v = 0 := le_antisymm (not_lt.mp hv) zero_le
        subst hv0; simp only [lt_irrefl, ↓reduceIte, mul_zero]
        have hzero : ∫⁻ u in Ioi (0 : ℝ),
            ψv u.toNNReal * nestedSliceENN Φₑ F₀ (k + 1) 0 u = 0 := by
          rw [setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ioi
            fun u (hu : 0 < u) ↦ by simp [ψv, not_le.mpr hu]]
          exact lintegral_zero
        rw [hzero, mul_zero, mul_zero]
    simp_rw [hv_step]
    have hm_in : Measurable fun v : ℝ≥0 ↦ ψ v * nestedSliceENN Φₑ F₀ (k + 2) 0 (v : ℝ) :=
      hψ.mul ((measurable_nestedSliceENN hΦₑ
        (measurable_const.indicator measurableSet_Ioi) (k + 2) 0).comp
        NNReal.continuous_coe.measurable)
    have hm_if : Measurable fun v : ℝ≥0 ↦
        if 0 < v then ψ v * nestedSliceENN Φₑ F₀ (k + 2) 0 (v : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) hm_in measurable_const
    rw [lintegral_const_mul _ hm_if, lintegral_nnvolume_eq_lintegral_Ioi hm_in]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [Real.coe_toNNReal u hu.le]

/-- Multivariate reduced Slivnyak–Mecke evaluation of `distinctTuples` branching-chain sums
under `poissonP`. -/
theorem lintegral_distinctTuples_branchingChainKernel (μ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : Measurable Φ) (m : ℕ) {ψ : ℝ≥0 → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ ω, (∑' x : distinctTuples (m + 1) ω.pts,
        ψ (x.1 (Fin.last m)).1 * branchingChainKernel μ Φ (m + 1) x.1) ∂poissonP =
      ENNReal.ofReal μ * ∫⁻ u in Ioi (0 : ℝ), ψ u.toNNReal *
        nestedSliceENN (fun r ↦ ENNReal.ofReal (Φ r))
          ((Ioi (0 : ℝ)).indicator 1) (m + 1) 0 u := by
  rw [poissonP_def]
  have hmF : Measurable fun p : (Fin (m + 1) → SpaceX) × ConfigX ↦
      ψ (p.1 (Fin.last m)).1 * branchingChainKernel μ Φ (m + 1) p.1 :=
    (hψ.comp (measurable_fst.comp ((measurable_pi_apply (Fin.last m)).comp
      measurable_fst))).mul ((measurable_branchingChainKernel μ hΦ (m + 1)).comp measurable_fst)
  rw [lintegral_tsum_distinctTuples_poissonConfigMeasure (z := 1) (ν := lebesgueX) (m + 1) hmF]
  simp only [ENNReal.coe_one, one_pow, one_mul, lintegral_const, measure_univ, mul_one]
  exact lintegral_pi_branchingChainKernel μ hΦ m hψ

/-- Extended-nonnegative $L^1([0, \infty))$ integral of `Φ` equals `ENNReal.ofReal (l1Norm Φ)`. -/
theorem lintegral_ofReal_hawkes {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    ∫⁻ y in Ici (0 : ℝ), ENNReal.ofReal (Φ y) = ENNReal.ofReal (l1Norm Φ) := by
  rw [l1Norm_apply, ofReal_integral_eq_lintegral_ofReal hΦ.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ici hΦ.nonneg)]

theorem lintegral_branchingGenENN_one (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (T : ℝ≥0) :
    ∫⁻ ω, branchingGenENN μ Φ 1 T ω ∂poissonP = ENNReal.ofReal μ * (T : ℝ≥0∞) := by
  let ψ : ℝ≥0 → ℝ≥0∞ := fun w ↦ if w ≤ T then 1 else 0
  have hψ : Measurable ψ :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const
  have heq : branchingGenENN μ Φ 1 T = fun ω ↦ ∑' x : distinctTuples 1 ω.pts,
      ψ (x.1 (Fin.last 0)).1 * branchingChainKernel μ Φ 1 x.1 := funext fun ω ↦ by
    rw [branchingGenENN_succ]; refine tsum_congr fun x ↦ ?_
    dsimp only [ψ]; split_ifs <;> simp
  rw [heq, lintegral_distinctTuples_branchingChainKernel μ hΦ 0 hψ]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioi,
    show ((Ioi (0 : ℝ)).indicator fun u ↦ ψ u.toNNReal *
      nestedSliceENN (fun r ↦ ENNReal.ofReal (Φ r)) ((Ioi (0 : ℝ)).indicator 1) 1 0 u) =
      (Ioc (0 : ℝ) (T : ℝ)).indicator 1 from funext fun u ↦ by
        by_cases hu0 : 0 < u
        · have hle : u.toNNReal ≤ T ↔ u ≤ (T : ℝ) := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu0.le]
          by_cases huT : u ≤ (T : ℝ) <;>
            simp [ψ, nestedSliceENN, hu0, huT, hle]
        · simp [hu0, show u ∉ Ioc 0 (T : ℝ) from fun h ↦ hu0 h.1],
    lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_coe_nnreal]

theorem lintegral_branchingGenENN_le (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) {n : ℕ}
    (hn : 1 ≤ n) (T : ℝ≥0) :
    ∫⁻ ω, branchingGenENN μ Φ n T ω ∂poissonP ≤
      ENNReal.ofReal μ * (T : ℝ≥0∞) *
        (∫⁻ y in Ici (0 : ℝ), ENNReal.ofReal (Φ y)) ^ (n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  let ψ : ℝ≥0 → ℝ≥0∞ := fun w ↦ if w ≤ T then 1 else 0
  have hψ : Measurable ψ :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const
  have heq : branchingGenENN μ Φ (m + 1) T = fun ω ↦ ∑' x : distinctTuples (m + 1) ω.pts,
      ψ (x.1 (Fin.last m)).1 * branchingChainKernel μ Φ (m + 1) x.1 := funext fun ω ↦ by
    rw [branchingGenENN_succ]; refine tsum_congr fun x ↦ ?_
    dsimp only [ψ]; split_ifs <;> simp
  rw [heq, lintegral_distinctTuples_branchingChainKernel μ hΦ m hψ, Nat.add_sub_cancel, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hΦₑ : Measurable fun r : ℝ ↦ ENNReal.ofReal (Φ r) := ENNReal.measurable_ofReal.comp hΦ
  let C : ℝ≥0∞ := (∫⁻ y in Ici (0 : ℝ), ENNReal.ofReal (Φ y)) ^ m
  calc ∫⁻ u in Ioi (0 : ℝ), ψ u.toNNReal *
        nestedSliceENN (fun r ↦ ENNReal.ofReal (Φ r)) ((Ioi (0 : ℝ)).indicator 1) (m + 1) 0 u
    _ ≤ ∫⁻ u in Ioi (0 : ℝ), (Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ ↦ C) u := by
        refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ?_
        have hle : u.toNNReal ≤ T ↔ u ≤ (T : ℝ) := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.le]
        by_cases huT : u ≤ (T : ℝ)
        · rw [indicator_of_mem (mem_Ioc.mpr ⟨hu, huT⟩)]
          simp only [ψ, hle.mpr huT, ↓reduceIte, one_mul]
          have hbound := nestedSliceENN_le_pow hΦₑ (M := 1)
            (F := (Ioi (0 : ℝ)).indicator 1)
            (fun x ↦ by by_cases hx : 0 < x <;> simp [hx]) 0 m u
          rwa [one_mul] at hbound
        · simp [ψ, mt hle.mp huT, show u ∉ Ioc 0 (T : ℝ) from fun h ↦ huT h.2]
    _ = (T : ℝ≥0∞) * C := by
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr Ioc_subset_Ioi_self, lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal, mul_comm]

theorem lintegral_branchingStieltjesGenENN_le (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    {m : ℕ} (hm : 1 ≤ m) (u : ℝ≥0) :
    ∫⁻ ω, branchingStieltjesGenENN μ Φ m u ω ∂poissonP ≤
      ENNReal.ofReal μ * (∫⁻ y in Ici (0 : ℝ), ENNReal.ofReal (Φ y)) ^ m := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  let Φₑ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Φ r)
  have hΦₑ : Measurable Φₑ := ENNReal.measurable_ofReal.comp hΦ
  let ψ : ℝ≥0 → ℝ≥0∞ := fun w ↦ if w ≤ u then Φₑ ((u : ℝ) - (w : ℝ)) else 0
  have hψ : Measurable ψ :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      (hΦₑ.comp (measurable_const.sub NNReal.continuous_coe.measurable)) measurable_const
  have heq : branchingStieltjesGenENN μ Φ (k + 1) u = fun ω ↦
      ∑' x : distinctTuples (k + 1) ω.pts,
        ψ (x.1 (Fin.last k)).1 * branchingChainKernel μ Φ (k + 1) x.1 := funext fun ω ↦ by
    rw [branchingStieltjesGenENN_succ]; refine tsum_congr fun x ↦ ?_
    split_ifs with h <;> simp [ψ, Φₑ, h]
  rw [heq, lintegral_distinctTuples_branchingChainKernel μ hΦ k hψ]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have h_sl : ∫⁻ w in Ioi (0 : ℝ), ψ w.toNNReal *
      nestedSliceENN Φₑ ((Ioi (0 : ℝ)).indicator 1) (k + 1) 0 w ≤
      nestedSliceENN Φₑ ((Ioi (0 : ℝ)).indicator 1) (k + 2) 0 (u : ℝ) := by
    rw [nestedSliceENN, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun w ↦ ?_
    by_cases hw0 : 0 < w
    · have hw_coe : (w.toNNReal : ℝ) = w := Real.coe_toNNReal w hw0.le
      have hw_le : w.toNNReal ≤ u ↔ w ≤ (u : ℝ) := by rw [← NNReal.coe_le_coe, hw_coe]
      by_cases hwu : w ≤ (u : ℝ)
      · simp [ψ, Φₑ, hw0, hwu, hw_le.mpr hwu, max_eq_left hw0.le]
      · simp [ψ, hw0, hwu, mt hw_le.mp hwu]
    · simp [hw0, show w ∉ Ioc 0 (u : ℝ) from fun h ↦ hw0 h.1]
  have hbound := nestedSliceENN_le_pow hΦₑ (M := 1)
    (F := (Ioi (0 : ℝ)).indicator 1)
    (fun x ↦ by by_cases hx : 0 < x <;> simp [hx]) 0 (k + 1) (u : ℝ)
  rw [one_mul] at hbound
  exact h_sl.trans hbound

/-- Every generation process `branchingGen μ Φ n T` is integrable under `poissonP`. -/
theorem integrable_branchingGen (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) (n : ℕ)
    (T : ℝ≥0) : Integrable (branchingGen μ Φ n T) poissonP := by
  rcases n with _ | m
  · exact (integrable_zero _ _ _).congr (Filter.Eventually.of_forall fun ω ↦ by simp)
  · refine ⟨(measurable_branchingGen μ hΦ.measurable (m + 1) T).aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_)
      (lt_of_le_of_lt (lintegral_branchingGenENN_le μ hΦ.measurable (n := m + 1)
        (Nat.succ_pos m) T) ?_)
    · rw [Real.eNorm_eq_ofReal (branchingGen_nonneg μ Φ (m + 1) T ω), branchingGen_def]
      exact ENNReal.ofReal_toReal_le
    · rw [lintegral_ofReal_hawkes hΦ]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

/-- Every generation Stieltjes convolution `branchingStieltjesGen μ Φ m u` is integrable under
`poissonP`. -/
theorem integrable_branchingStieltjesGen (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) (m : ℕ)
    (u : ℝ≥0) : Integrable (branchingStieltjesGen μ Φ m u) poissonP := by
  rcases m with _ | k
  · exact (integrable_zero _ _ _).congr (Filter.Eventually.of_forall fun ω ↦ by simp)
  · refine ⟨(measurable_branchingStieltjesGen μ hΦ.measurable (k + 1) u).aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_)
      (lt_of_le_of_lt (lintegral_branchingStieltjesGenENN_le μ hΦ.measurable (m := k + 1)
        (Nat.succ_pos k) u) ?_)
    · rw [Real.eNorm_eq_ofReal (branchingStieltjesGen_nonneg μ Φ (k + 1) u ω),
        branchingStieltjesGen_def]
      exact ENNReal.ofReal_toReal_le
    · rw [lintegral_ofReal_hawkes hΦ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

/-- Exact first-generation expectation $\mathbb{E}[X_T^{(1)}] = \mu T$. -/
theorem integral_branchingGen_one {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (T : ℝ≥0) : ∫ ω, branchingGen μ Φ 1 T ω ∂poissonP = μ * (T : ℝ) := by
  have hlt : ∫⁻ ω, branchingGenENN μ Φ 1 T ω ∂poissonP < ⊤ := by
    rw [lintegral_branchingGenENN_one μ hΦ T]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top
  rw [show (fun ω ↦ branchingGen μ Φ 1 T ω) = fun ω ↦ (branchingGenENN μ Φ 1 T ω).toReal from
      funext fun ω ↦ branchingGen_def μ Φ 1 T ω,
    integral_toReal (measurable_branchingGenENN μ hΦ 1 T).aemeasurable
      (ae_lt_top (measurable_branchingGenENN μ hΦ 1 T) hlt.ne),
    lintegral_branchingGenENN_one μ hΦ T, ENNReal.toReal_mul, ENNReal.toReal_ofReal hμ,
    ENNReal.coe_toReal]

/-- Exact $n$-th generation expectation ($n \ge 2$) in terms of `nestedSlice`. -/
theorem integral_branchingGen_of_two_le {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    {n : ℕ} (hn : 2 ≤ n) (T : ℝ≥0) :
    ∫ ω, branchingGen μ Φ n T ω ∂poissonP =
      μ * ∫ u in Ioc (0 : ℝ) (T : ℝ),
        nestedSlice Φ ((Ioc (0 : ℝ) (T : ℝ)).indicator 1) n 0 u := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  let fT : ℝ → ℝ := (Ioc (0 : ℝ) (T : ℝ)).indicator 1
  have hfTm : Measurable fT := measurable_const.indicator measurableSet_Ioc
  have hfT₀ : ∀ t ≥ 0, 0 ≤ fT t := fun t _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) t
  have hfTi : IntegrableOn fT (Ici 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).integrableOn
  let ψ : ℝ≥0 → ℝ≥0∞ := fun w ↦ if w ≤ T then 1 else 0
  have hψ : Measurable ψ :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const
  have heq : branchingGenENN μ Φ (k + 2) T = fun ω ↦ ∑' x : distinctTuples (k + 2) ω.pts,
      ψ (x.1 (Fin.last (k + 1))).1 * branchingChainKernel μ Φ (k + 2) x.1 := funext fun ω ↦ by
    rw [branchingGenENN_succ]; refine tsum_congr fun x ↦ ?_
    dsimp only [ψ]; split_ifs <;> simp
  have hlt : ∫⁻ ω, branchingGenENN μ Φ (k + 2) T ω ∂poissonP < ⊤ :=
    lt_of_le_of_lt (lintegral_branchingGenENN_le μ hΦ.measurable (by omega) T) (by
      rw [lintegral_ofReal_hawkes hΦ]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  have hint_sl : IntegrableOn (nestedSlice Φ fT (k + 2) 0) (Ioc 0 (T : ℝ)) :=
    (integrableOn_nestedSlice hΦ.measurable hΦ.nonneg hΦ.integrableOn hfTm hfTi le_rfl
      (n := k + 2) (by omega)).mono_set (fun _ h ↦ h.1.le)
  have h_lint_eq : ∫⁻ u in Ioi (0 : ℝ), ψ u.toNNReal *
      nestedSliceENN (fun r ↦ ENNReal.ofReal (Φ r)) ((Ioi (0 : ℝ)).indicator 1) (k + 2) 0 u =
      ENNReal.ofReal (∫ u in Ioc (0 : ℝ) (T : ℝ), nestedSlice Φ fT (k + 2) 0 u) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sl
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
        nestedSlice_nonneg hΦ.nonneg hfT₀ le_rfl (k + 2) u hu.1.le)]
    have h_ae := ae_restrict_of_ae_restrict_of_subset
      (show Ioc (0 : ℝ) (T : ℝ) ⊆ Ici 0 from fun _ h ↦ h.1.le)
      (ae_ofReal_nestedSlice_eq hΦ hfTm hfT₀ hfTi le_rfl (k + 2) (by omega))
    rw [lintegral_congr_ae h_ae, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu0 : 0 < u
    · have hle : u.toNNReal ≤ T ↔ u ≤ (T : ℝ) := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu0.le]
      by_cases huT : u ≤ (T : ℝ)
      · rw [indicator_of_mem hu0, indicator_of_mem (mem_Ioc.mpr ⟨hu0, huT⟩)]
        simp only [ψ, hle.mpr huT, ↓reduceIte, one_mul]
        exact (nestedSliceENN_congr_Ioc (fun r ↦ ENNReal.ofReal (Φ r))
          (F₁ := (Ioi (0 : ℝ)).indicator 1) (F₂ := fun x ↦ ENNReal.ofReal (fT x))
          (s := 0) (U := (T : ℝ)) (fun r hr ↦ by simp [fT, hr.1, hr.2])).1 (by omega) u huT
      · simp [ψ, hu0, mt hle.mp huT, show u ∉ Ioc 0 (T : ℝ) from fun h ↦ huT h.2]
    · simp [hu0, show u ∉ Ioc 0 (T : ℝ) from fun h ↦ hu0 h.1]
  rw [show (fun ω ↦ branchingGen μ Φ (k + 2) T ω) =
      fun ω ↦ (branchingGenENN μ Φ (k + 2) T ω).toReal from
      funext fun ω ↦ branchingGen_def μ Φ (k + 2) T ω,
    integral_toReal (measurable_branchingGenENN μ hΦ.measurable (k + 2) T).aemeasurable
      (ae_lt_top (measurable_branchingGenENN μ hΦ.measurable (k + 2) T) hlt.ne),
    heq, lintegral_distinctTuples_branchingChainKernel μ hΦ.measurable (k + 1) hψ, h_lint_eq,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hμ,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      nestedSlice_nonneg hΦ.nonneg hfT₀ le_rfl (k + 2) u hu.1.le)]

/-- Exact $n$-th generation expectation ($n \ge 2$) in terms of iterated convolution `iterConv`. -/
theorem integral_branchingGen_eq_iterConv {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    {n : ℕ} (hn : 2 ≤ n) (T : ℝ≥0) :
    ∫ ω, branchingGen μ Φ n T ω ∂poissonP =
      μ * ∫ u in Ioc (0 : ℝ) (T : ℝ), ∫ r in Ioc (0 : ℝ) u, iterConv Φ (n - 1) (u - r) := by
  let fT : ℝ → ℝ := (Ioc (0 : ℝ) (T : ℝ)).indicator 1
  have hfTm : Measurable fT := measurable_const.indicator measurableSet_Ioc
  have hfTi : IntegrableOn fT (Ici 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).integrableOn
  rw [integral_branchingGen_of_two_le hμ hΦ hn T]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (show Ioc (0 : ℝ) (T : ℝ) ⊆ Ici 0 from fun _ h ↦ h.1.le)
    (nestedSlice_eq_setIntegral_iterConv hΦ.measurable hΦ.nonneg hΦ.integrableOn hfTm hfTi
      le_rfl hn), ae_restrict_mem measurableSet_Ioc] with u hu_eq hu
  rw [hu_eq]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
    have hmem : r ∈ Ioc (0 : ℝ) (T : ℝ) := ⟨hr.1, hr.2.trans hu.2⟩
    simp [fT, indicator_of_mem hmem]

/-- Geometric $L^1$ bound $\mathbb{E}[X_T^{(n)}] \le \mu T \|\Phi\|_1^{n-1}$ for $n \ge 1$. -/
theorem integral_branchingGen_le {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    {n : ℕ} (hn : 1 ≤ n) (T : ℝ≥0) :
    ∫ ω, branchingGen μ Φ n T ω ∂poissonP ≤ μ * (T : ℝ) * (l1Norm Φ) ^ (n - 1) := by
  have hlt : ∫⁻ ω, branchingGenENN μ Φ n T ω ∂poissonP < ⊤ :=
    lt_of_le_of_lt (lintegral_branchingGenENN_le μ hΦ.measurable hn T) (by
      rw [lintegral_ofReal_hawkes hΦ]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  rw [show (fun ω ↦ branchingGen μ Φ n T ω) = fun ω ↦ (branchingGenENN μ Φ n T ω).toReal from
      funext fun ω ↦ branchingGen_def μ Φ n T ω,
    integral_toReal (measurable_branchingGenENN μ hΦ.measurable n T).aemeasurable
      (ae_lt_top (measurable_branchingGenENN μ hΦ.measurable n T) hlt.ne)]
  have hbound := lintegral_branchingGenENN_le μ hΦ.measurable hn T
  rw [lintegral_ofReal_hawkes hΦ, ← ENNReal.ofReal_pow hΦ.l1Norm_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hμ,
    ← ENNReal.ofReal_mul (mul_nonneg hμ T.coe_nonneg)] at hbound
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hμ T.coe_nonneg)
      (pow_nonneg hΦ.l1Norm_nonneg _)))

/-- Finiteness of $\int^- X_T\,d\mathbb{P}$ for every finite horizon `T`. -/
theorem lintegral_branchingSumENN_lt_top (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) (T : ℝ≥0) :
    ∫⁻ ω, branchingSumENN μ Φ T ω ∂poissonP < ⊤ := by
  rw [show branchingSumENN μ Φ T = fun ω ↦ ∑' m : ℕ, branchingGenENN μ Φ (m + 1) T ω from
      funext fun ω ↦ branchingSumENN_def μ Φ T ω,
    lintegral_tsum fun m ↦ (measurable_branchingGenENN μ hΦ.measurable (m + 1) T).aemeasurable]
  refine lt_of_le_of_lt (tsum_le_tsum fun m ↦
    lintegral_branchingGenENN_le μ hΦ.measurable (by omega) T) ?_
  simp_rw [Nat.add_sub_cancel, lintegral_ofReal_hawkes hΦ, ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top) ?_
  rw [ENNReal.inv_lt_top, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hΦ.l1Norm_nonneg]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hΦ.l1Norm_lt_one)

/-- Almost-sure finiteness of `branchingSumENN μ Φ T` at each horizon `T`. -/
theorem ae_branchingSumENN_lt_top (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) (T : ℝ≥0) :
    ∀ᵐ ω ∂poissonP, branchingSumENN μ Φ T ω < ⊤ :=
  ae_lt_top (measurable_branchingSumENN μ hΦ.measurable T)
    (lintegral_branchingSumENN_lt_top μ hΦ T).ne

/-- Simultaneous almost-sure finiteness of `branchingSumENN μ Φ t` for all $t \ge 0$. -/
theorem ae_forall_branchingSumENN_lt_top (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    ∀ᵐ ω ∂poissonP, ∀ t : ℝ≥0, branchingSumENN μ Φ t ω < ⊤ := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ ae_branchingSumENN_lt_top μ hΦ (k : ℝ≥0)] with ω hω t
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact lt_of_le_of_lt (branchingSumENN_mono μ Φ ω hk) (hω k)

/-- `branchingSum μ Φ T` is integrable under `poissonP` for every `T : ℝ≥0`. -/
theorem integrable_branchingSum (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) (T : ℝ≥0) :
    Integrable (branchingSum μ Φ T) poissonP := by
  refine ⟨(measurable_branchingSum μ hΦ.measurable T).aestronglyMeasurable, ?_⟩
  dsimp only [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (lintegral_branchingSumENN_lt_top μ hΦ T)
  rw [Real.eNorm_eq_ofReal (branchingSum_nonneg μ Φ T ω), branchingSum_def]
  exact ENNReal.ofReal_toReal_le

end Papers.arxiv_2209_01972
