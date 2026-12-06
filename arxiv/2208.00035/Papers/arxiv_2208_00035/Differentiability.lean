module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00035.VanishingDerivative

import PaperLib.Probability.RandomWalk.Oscillation
import Mathlib.Data.Nat.Nth
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Differentiability Dichotomy for Statistically Self-Affine Functions

Building on `Papers.«arxiv-2208.00035».VanishingDerivative`, this module proves the complete
almost-sure differentiability dichotomy for statistically self-affine functions
$F_\theta = \mathrm{statSelfAffineFun}\, P\, Y\, \theta$ on $[0, 1]$ (`arXiv:2208.00035`):
* when $\varphi < 0$, almost surely $F_\theta'(x) = 0$ at Lebesgue-almost every $x \in [0, 1]$;
* when $\varphi \ge 0$ (both supercritical $\varphi > 0$ and critical $\varphi = 0$ via random-walk
  sign oscillation on $\Theta \times [0, 1]$), almost surely $F_\theta$ is non-differentiable at
  Lebesgue-almost every $x \in [0, 1]$.

## Main declarations

* `Papers.«arxiv-2208.00035».ae_hasDerivAt_zero_of_lyapunovExp_lt_zero`,
  `Papers.«arxiv-2208.00035».ae_deriv_eq_zero_of_lyapunovExp_lt_zero`,
  `Papers.«arxiv-2208.00035».ae_derivWithin_eq_zero_of_lyapunovExp_lt_zero`:
  almost-sure a.e. zero derivative when $\varphi < 0$.
* `Papers.«arxiv-2208.00035».ae_not_differentiableWithinAt_of_lyapunovExp_nonneg`,
  `Papers.«arxiv-2208.00035».ae_not_differentiableAt_of_lyapunovExp_nonneg`,
  `Papers.«arxiv-2208.00035».ae_differentiability_dichotomy`:
  almost-sure a.e. non-differentiability when $\varphi \ge 0$ and full dichotomy.

## Source correspondence

* `random-self-affine-functions.tex` (`arXiv:2208.00035`):
  - `\label{diff thm}` (lines 323--336) and Section 3 proof (lines 580--707):
    `ae_hasDerivAt_zero_of_lyapunovExp_lt_zero`,
    `ae_deriv_eq_zero_of_lyapunovExp_lt_zero`,
    `ae_derivWithin_eq_zero_of_lyapunovExp_lt_zero`,
    `ae_not_differentiableWithinAt_of_lyapunovExp_nonneg`,
    `ae_not_differentiableAt_of_lyapunovExp_nonneg`,
    `ae_differentiability_dichotomy`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2208_00035

open ProbabilityTheory

/-! ### Differentiability dichotomy: almost-everywhere zero derivative vs. non-differentiability -/

section DifferentiabilityDichotomy

variable {m : ℕ} {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
  {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}

private lemma coe_ereal_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, EReal.coe_add, ih]

private noncomputable def truncLogRatio (M : ℕ) (u : ℝ) : ℝ :=
  Real.log (max u (Real.exp (-(M : ℝ))))

private lemma measurable_truncLogRatio (M : ℕ) : Measurable (truncLogRatio M) :=
  (measurable_id.max measurable_const).log

private lemma truncLogRatio_le_zero {M : ℕ} {u : ℝ} (hu : u ≤ 1) : truncLogRatio M u ≤ 0 :=
  Real.log_nonpos (le_trans (Real.exp_pos _).le (le_max_right _ _))
    (max_le hu (Real.exp_le_one_iff.mpr (by simp)))

private lemma truncLogRatio_mem_Icc {M : ℕ} {u : ℝ} (hu : u ≤ 1) :
    truncLogRatio M u ∈ Icc (-(M : ℝ)) 0 :=
  ⟨(Real.log_exp (-(M : ℝ))).symm.trans_le (Real.log_le_log (Real.exp_pos _) (le_max_right _ _)),
    truncLogRatio_le_zero hu⟩

private lemma integrable_truncLogRatio_baseRatio [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (M : ℕ) (i : Fin m) :
    Integrable (fun θ ↦ truncLogRatio M (baseRatio Y i θ)) μ := by
  have hm : Measurable fun θ ↦ truncLogRatio M (baseRatio Y i θ) :=
    (measurable_truncLogRatio M).comp
      (measurable_baseRatio i (IsStatSelfAffineProcess.measurable (μ := μ) []))
  refine Integrable.of_bound hm.aestronglyMeasurable (M : ℝ) (ae_of_all μ fun θ ↦ ?_)
  have hmem := truncLogRatio_mem_Icc (M := M)
    (baseRatio_le_one Y i θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) [] θ))
  exact Real.norm_eq_abs _ ▸ abs_le.mpr ⟨hmem.1, hmem.2.trans (Nat.cast_nonneg M)⟩

private lemma tendsto_integral_truncLogRatio_baseRatio [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (i : Fin m) :
    Tendsto (fun M : ℕ ↦ ((∫ θ, truncLogRatio M (baseRatio Y i θ) ∂μ : ℝ) : EReal))
      atTop (𝓝 (expectedLogBaseRatio μ Y i)) := by
  let g : ℕ → Θ → ℝ≥0∞ := fun M θ ↦ ENNReal.ofReal (-truncLogRatio M (baseRatio Y i θ))
  let G : Θ → ℝ≥0∞ := fun θ ↦
    if baseRatio Y i θ ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (baseRatio Y i θ))
  have hg_meas : ∀ M, Measurable (g M) := fun M ↦
    ((measurable_truncLogRatio M).comp
      (measurable_baseRatio i (IsStatSelfAffineProcess.measurable (μ := μ) []))).neg.ennreal_ofReal
  have hg_mono : ∀ᵐ θ ∂μ, Monotone fun M ↦ g M θ := ae_of_all μ fun θ a b hab ↦
    ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log
      (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))
      (max_le_max_left _ (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hab))))))
  have hg_tendsto : ∀ᵐ θ ∂μ, Tendsto (fun M ↦ g M θ) atTop (𝓝 (G θ)) := by
    refine ae_of_all μ fun θ ↦ ?_
    by_cases h0 : baseRatio Y i θ ≤ 0
    · have hle0 : baseRatio Y i θ = 0 := le_antisymm h0 (baseRatio_nonneg Y i θ)
      simp only [G, h0, ↓reduceIte]
      exact (ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop).congr fun M ↦ by
        simp [g, truncLogRatio, hle0, max_eq_right (Real.exp_pos _).le]
    · have hpos : 0 < baseRatio Y i θ := lt_of_not_ge h0
      simp only [G, h0, ↓reduceIte]
      have hlim_exp : Tendsto (fun M : ℕ ↦ Real.exp (-(M : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim_exp.eventually (Iio_mem_nhds hpos)] with M hM
      simp [g, truncLogRatio, max_eq_left hM.le]
  have hlint_lim : Tendsto (fun M : ℕ ↦ ∫⁻ θ, g M θ ∂μ) atTop (𝓝 (∫⁻ θ, G θ ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun M ↦ (hg_meas M).aemeasurable) hg_mono hg_tendsto
  have hereal_lim : Tendsto (fun M : ℕ ↦ -((∫⁻ θ, g M θ ∂μ).toEReal)) atTop
      (𝓝 (-((∫⁻ θ, G θ ∂μ).toEReal))) :=
    EReal.negOrderIso.continuous.continuousAt.tendsto.comp
      (EReal.tendsto_coe_ennreal.mpr hlint_lim)
  refine hereal_lim.congr fun M ↦ ?_
  have hnn : 0 ≤ᵐ[μ] fun θ ↦ -truncLogRatio M (baseRatio Y i θ) := ae_of_all μ fun θ ↦
    neg_nonneg.mpr (truncLogRatio_le_zero
      (baseRatio_le_one Y i θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) [] θ)))
  have hlint_eq : ∫⁻ θ, g M θ ∂μ =
      ENNReal.ofReal (∫ θ, -truncLogRatio M (baseRatio Y i θ) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_truncLogRatio_baseRatio M i).neg hnn).symm
  have hnn_int : 0 ≤ -∫ θ, truncLogRatio M (baseRatio Y i θ) ∂μ :=
    integral_neg (fun θ ↦ truncLogRatio M (baseRatio Y i θ)) ▸ integral_nonneg_of_ae hnn
  change -((∫⁻ θ, g M θ ∂μ).toEReal) = _
  rw [hlint_eq, integral_neg, EReal.coe_ennreal_ofReal, max_eq_left hnn_int, EReal.coe_neg, neg_neg]

private lemma finset_sum_ereal_ne_top {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (ha : ∀ i ∈ s, a i ≠ ⊤) : ∑ i ∈ s, a i ≠ ⊤ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (EReal.add_lt_top (ha i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))).ne

private lemma tendsto_finsetSum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℕ → EReal)
    (a : ι → EReal) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i)))
    (ha : ∀ i ∈ s, a i ≠ ⊤) :
    Tendsto (fun M : ℕ ↦ ∑ i ∈ s, f i M) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := ha i (Finset.mem_insert_self i s)
    have h2 := finset_sum_ereal_ne_top s a fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hcont := EReal.continuousAt_add (p := (a i, ∑ j ∈ s, a j)) (Or.inl h1) (Or.inr h2)
    have hprod := (hf i (Finset.mem_insert_self i s)).prodMk_nhds
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)))
    have hadd : Tendsto (fun M : ℕ ↦ f i M + ∑ j ∈ s, f j M) atTop (𝓝 (a i + ∑ j ∈ s, a j)) :=
      hcont.tendsto.comp hprod
    rw [Finset.sum_insert hi]; exact hadd.congr fun M ↦ (Finset.sum_insert hi).symm

private lemma exists_truncLogRatio_sum_lt_zero (P : UnitPartition m) [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (hφ : lyapunovExp P μ Y < 0) :
    ∃ M : ℕ, ∑ i : Fin m, P.len i *
      ((∫ θ, truncLogRatio M (baseRatio Y i θ) ∂μ) - Real.log (P.len i)) < 0 := by
  let term : Fin m → ℕ → EReal := fun i M ↦ (P.len i : EReal) *
    (((∫ θ, truncLogRatio M (baseRatio Y i θ) ∂μ : ℝ) : EReal) - (Real.log (P.len i) : EReal))
  let lim : Fin m → EReal := fun i ↦
    (P.len i : EReal) * (expectedLogBaseRatio μ Y i - (Real.log (P.len i) : EReal))
  have hterm : ∀ i : Fin m, Tendsto (term i) atTop (𝓝 (lim i)) := fun i ↦ by
    have hcont := EReal.continuousAt_add
      (p := (expectedLogBaseRatio μ Y i, -(Real.log (P.len i) : EReal)))
      (Or.inl (expectedLogBaseRatio_ne_top μ Y i))
      (Or.inr (by rw [← EReal.coe_neg]; exact EReal.coe_ne_top _))
    have ht : Tendsto (fun M : ℕ ↦
        ((∫ θ, truncLogRatio M (baseRatio Y i θ) ∂μ : ℝ) : EReal) + -(Real.log (P.len i) : EReal))
        atTop (𝓝 (expectedLogBaseRatio μ Y i + -(Real.log (P.len i) : EReal))) :=
      hcont.tendsto.comp ((tendsto_integral_truncLogRatio_baseRatio (μ := μ) (Y := Y) i).prodMk_nhds
        tendsto_const_nhds)
    exact EReal.Tendsto.const_mul (by simpa only [sub_eq_add_neg] using ht)
      (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  have hlim_ne_top : ∀ i : Fin m, lim i ≠ ⊤ := fun i ↦ by
    have hle0 : lim i ≤ (P.len i : EReal) * (0 - (Real.log (P.len i) : EReal)) :=
      mul_le_mul_of_nonneg_left
        (EReal.sub_le_sub (expectedLogBaseRatio_nonpos (μ := μ) (Y := Y) i) le_rfl)
        (EReal.coe_nonneg.mpr (P.len_nonneg i))
    have hcoe : (P.len i : EReal) * (0 - (Real.log (P.len i) : EReal)) =
        ((P.len i * (-Real.log (P.len i)) : ℝ) : EReal) := by
      rw [zero_sub, ← EReal.coe_neg, ← EReal.coe_mul]
    exact ne_top_of_le_ne_top (hcoe ▸ EReal.coe_ne_top _) hle0
  have hsum_lim : Tendsto (fun M : ℕ ↦ ∑ i : Fin m, term i M) atTop (𝓝 (lyapunovExp P μ Y)) :=
    lyapunovExp_def P μ Y ▸
      tendsto_finsetSum_ereal Finset.univ term lim (fun i _ ↦ hterm i) (fun i _ ↦ hlim_ne_top i)
  obtain ⟨M, hM⟩ := (hsum_lim.eventually (Iio_mem_nhds hφ)).exists
  have hreal_eq : ((∑ i : Fin m, P.len i *
      ((∫ θ, truncLogRatio M (baseRatio Y i θ) ∂μ) - Real.log (P.len i)) : ℝ) : EReal) =
      ∑ i : Fin m, term i M := by
    rw [coe_ereal_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [term, EReal.coe_mul, EReal.coe_sub]
  exact ⟨M, EReal.coe_lt_coe_iff.mp (hreal_eq.symm ▸ hM)⟩

private lemma ae_tendsto_sum_digit_slln (P : UnitPartition m)
    [IsStatSelfAffineProcess μ Y] {x : ℝ} (hx : P.IsNormal x) (i : Fin m)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_int : Integrable (fun θ ↦ g (baseRatio Y i θ)) μ) :
    ∀ᵐ θ ∂μ, Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n,
        if P.digitCode x k = i then g (stepRatio Y (infPrefix (P.digitCode x) k) i θ) else 0) /
          (n : ℝ))
      atTop (𝓝 (P.len i * ∫ θ, g (baseRatio Y i θ) ∂μ)) := by
  classical
  let pred : ℕ → Prop := fun k ↦ P.digitCode x k = i
  have hinf : (Set.ofPred pred).Infinite :=
    Nat.frequently_atTop_iff_infinite.mp (P.frequently_digitCode_eq hx i)
  let τ : ℕ → ℕ := Nat.nth pred
  have hinj_pref : Function.Injective (fun r : ℕ ↦ infPrefix (P.digitCode x) (τ r)) :=
    fun a b hab ↦ (Nat.nth_strictMono hinf).injective
      (by simpa [length_infPrefix] using congrArg List.length hab)
  let Z : ℕ → Θ → ℝ := fun r θ ↦ g (stepRatio Y (infPrefix (P.digitCode x) (τ r)) i θ)
  have hindZ : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) Z) := fun a b hab ↦
    ((iIndepFun_stepRatio (Y := Y) (μ := μ)
      (fun r : ℕ ↦ infPrefix (P.digitCode x) (τ r)) hinj_pref (fun _ ↦ i)).comp
      (fun _ ↦ g) (fun _ ↦ hg_meas)).indepFun hab
  have hidentZ : ∀ r : ℕ, IdentDistrib (Z r) (Z 0) μ μ := fun r ↦
    ((identDistrib_stepRatio (infPrefix (P.digitCode x) (τ r)) i).comp hg_meas).trans
      ((identDistrib_stepRatio (infPrefix (P.digitCode x) (τ 0)) i).comp hg_meas).symm
  have hintZ0 : Integrable (Z 0) μ :=
    ((identDistrib_stepRatio (infPrefix (P.digitCode x) (τ 0)) i).comp hg_meas).symm.integrable_snd
      hg_int
  have hmeanZ0 : ∫ θ, Z 0 θ ∂μ = ∫ θ, g (baseRatio Y i θ) ∂μ :=
    ((identDistrib_stepRatio (infPrefix (P.digitCode x) (τ 0)) i).comp hg_meas).integral_eq
  have hsum_eq : ∀ (n : ℕ) (θ : Θ),
      (∑ k ∈ Finset.range n,
        if P.digitCode x k = i then g (stepRatio Y (infPrefix (P.digitCode x) k) i θ) else 0) =
      ∑ r ∈ Finset.range (P.digitCount x i n), Z r θ := fun n θ ↦ by
    rw [show P.digitCount x i n = Nat.count pred n by
      rw [Nat.count_eq_card_filter_range, P.digitCount_def]]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.count_succ]
      by_cases hni : pred n
      · have hτc : τ (Nat.count pred n) = n := Nat.nth_count hni
        have hpn : P.digitCode x n = i := hni
        simp only [hni, hpn, ↓reduceIte, Finset.sum_range_succ, Z, hτc]
      · have hpn : P.digitCode x n ≠ i := hni
        simp only [hni, hpn, ↓reduceIte, add_zero]
  filter_upwards [ProbabilityTheory.strong_law_ae_real Z hintZ0 hindZ hidentZ] with θ hθ
  rw [hmeanZ0] at hθ
  have hcomp := (hx.tendsto_digitCount_div i).mul (hθ.comp (P.tendsto_digitCount_atTop hx i))
  refine hcomp.congr' ?_
  filter_upwards [(P.tendsto_digitCount_atTop hx i).eventually_gt_atTop 0] with n hc_pos
  have hc_ne : (P.digitCount x i n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  dsimp only [Function.comp_apply]
  rw [hsum_eq n θ]; field_simp [hc_ne]

private lemma tendsto_sum_digit_sub_log (P : UnitPartition m) {x : ℝ} (hx : P.IsNormal x)
    (F : Fin m → ℕ → ℝ) (c : Fin m → ℝ)
    (hlim : ∀ i : Fin m, Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, if P.digitCode x k = i then F i k else 0) / (n : ℝ))
      atTop (𝓝 (P.len i * c i))) :
    Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, (F (P.digitCode x k) k - Real.log (P.len (P.digitCode x k)))) /
        (n : ℝ))
      atTop (𝓝 (∑ i : Fin m, P.len i * (c i - Real.log (P.len i)))) := by
  have hterm : ∀ i : Fin m, Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, if P.digitCode x k = i then F i k else 0) / (n : ℝ) -
      ((P.digitCount x i n : ℝ) / (n : ℝ)) * Real.log (P.len i))
      atTop (𝓝 (P.len i * (c i - Real.log (P.len i)))) := fun i ↦ by
    simpa [mul_sub] using (hlim i).sub ((hx.tendsto_digitCount_div i).mul_const _)
  refine (tendsto_finsetSum Finset.univ fun i _ ↦ hterm i).congr fun n ↦ ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  have hp1 : (∑ i : Fin m, ∑ k ∈ Finset.range n, if P.digitCode x k = i then F i k else 0) =
      ∑ k ∈ Finset.range n, F (P.digitCode x k) k := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hp2 : (∑ i : Fin m, ((P.digitCount x i n : ℝ) / (n : ℝ)) * Real.log (P.len i)) =
      (∑ k ∈ Finset.range n, Real.log (P.len (P.digitCode x k))) / (n : ℝ) := by
    rw [P.sum_range_digitCode x n (fun i ↦ Real.log (P.len i)), Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [nsmul_eq_mul, mul_div_right_comm]
  rw [hp1, hp2, ← sub_div, Finset.sum_sub_distrib]

private lemma hasDerivAt_zero_iff_forall_rat_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (x : ℝ) :
    HasDerivAt f 0 x ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (q : ℝ) ≠ 0 → |(q : ℝ)| < 1 / ((N : ℝ) + 1) →
        |f (x + (q : ℝ)) - f x| ≤ (1 / ((k : ℝ) + 1)) * |(q : ℝ)| := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [smul_zero, sub_zero]
  refine ⟨fun ho k ↦ ?_, fun hrat ↦ Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
      (ho.bound (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_pos
    exact ⟨N, fun q _ hq ↦ by
      simpa only [Real.norm_eq_abs] using hr (by rw [Real.dist_eq, sub_zero]; exact hq.trans hN)⟩
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hrat k
    refine Metric.eventually_nhds_iff.mpr ⟨1 / ((N : ℝ) + 1), by positivity, fun h hh ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases eq_or_ne h 0 with rfl | hh0
    · simp
    · suffices hle_k : |f (x + h) - f x| ≤ (1 / ((k : ℝ) + 1)) * |h| from
        hle_k.trans (mul_le_mul_of_nonneg_right hk.le (abs_nonneg h))
      by_contra! hgt
      let g : ℝ → ℝ := fun t ↦ |f (x + t) - f x| - (1 / ((k : ℝ) + 1)) * |t|
      have hg_cont : Continuous g :=
        ((hf.comp (continuous_const.add continuous_id)).sub continuous_const).abs.sub
          (continuous_const.mul continuous_abs)
      have hopen : IsOpen ({t : ℝ | 0 < g t} ∩ {t : ℝ | |t| < 1 / ((N : ℝ) + 1)} ∩ {0}ᶜ) :=
        ((isOpen_Ioi.preimage hg_cont).inter
          (isOpen_Iio.preimage continuous_abs)).inter isOpen_compl_singleton
      obtain ⟨δ, hδ_pos, hball⟩ :=
        Metric.isOpen_iff.mp hopen h ⟨⟨sub_pos.mpr hgt, hh⟩, hh0⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show h - δ < h + δ by linarith)
      have hq_ball : (q : ℝ) ∈ Metric.ball h δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      obtain ⟨⟨hq_g, hq_abs⟩, hq_ne⟩ := hball hq_ball
      have hq_le := hN q hq_ne hq_abs
      have hq_pos : 0 < |f (x + (q : ℝ)) - f x| - (1 / ((k : ℝ) + 1)) * |(q : ℝ)| := hq_g
      linarith

private lemma measurableSet_goodRealization (hY : ∀ w, Measurable (Y w)) :
    MeasurableSet {θ : Θ | GoodRealization m Y θ} := by
  have heq : {θ : Θ | GoodRealization m Y θ} =
      (⋂ (w : List (Fin m)) (i : Fin (m - 1)), (fun θ ↦ Y w θ i) ⁻¹' Icc 0 1) ∩
      ⋂ (k : ℕ), ⋃ (N : ℕ), ⋂ (n : ℕ) (_ : N ≤ n),
        ⋂ w ∈ wordsOfLength m n, {θ : Θ | wordHeight Y w θ < 1 / ((k : ℝ) + 1)} := by
    ext θ; simp only [goodRealization_iff, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage,
      mem_iUnion]
    refine and_congr_right fun _ ↦ ⟨fun h k ↦ h _ (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k; exact ⟨N, fun n hn w hw ↦ (hN n hn w hw).trans hk⟩
  rw [heq]
  exact (MeasurableSet.iInter fun w ↦ MeasurableSet.iInter fun i ↦
    ((measurable_pi_apply i).comp (hY w)) measurableSet_Icc).inter
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ Finset.measurableSet_biInter _ fun w _ ↦
        (measurable_wordHeight w hY) measurableSet_Iio)

private lemma measurableSet_good_and_hasDerivAt_zero (P : UnitPartition m)
    (hY : ∀ w, Measurable (Y w)) :
    MeasurableSet {p : Θ × ℝ | GoodRealization m Y p.1 ∧
      HasDerivAt (statSelfAffineFun P Y p.1) 0 p.2} := by
  let RatCond : Θ × ℝ → Prop := fun p ↦
    ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (q : ℝ) ≠ 0 → |(q : ℝ)| < 1 / ((N : ℝ) + 1) →
      |statSelfAffineFun P Y p.1 (p.2 + (q : ℝ)) - statSelfAffineFun P Y p.1 p.2| ≤
        (1 / ((k : ℝ) + 1)) * |(q : ℝ)|
  have heq : {p : Θ × ℝ | GoodRealization m Y p.1 ∧
      HasDerivAt (statSelfAffineFun P Y p.1) 0 p.2} =
      {p : Θ × ℝ | GoodRealization m Y p.1} ∩ {p : Θ × ℝ | RatCond p} := by
    ext ⟨θ, x⟩; simp only [mem_ofPred_eq, mem_inter_iff]
    exact and_congr_right fun hθ ↦ hasDerivAt_zero_iff_forall_rat_of_continuous
      (continuous_statSelfAffineFun_of_goodRealization P hθ) x
  rw [heq]; refine ((measurableSet_goodRealization hY).preimage measurable_fst).inter ?_
  have hrat_eq : {p : Θ × ℝ | RatCond p} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ q : ℚ,
        if (q : ℝ) ≠ 0 ∧ |(q : ℝ)| < 1 / ((N : ℝ) + 1) then
          {p : Θ × ℝ | |statSelfAffineFun P Y p.1 (p.2 + (q : ℝ)) -
            statSelfAffineFun P Y p.1 p.2| ≤ (1 / ((k : ℝ) + 1)) * |(q : ℝ)|}
        else univ := by
    ext p; simp only [RatCond, mem_ofPred_eq, mem_iInter, mem_iUnion]
    refine forall_congr' fun _ ↦ exists_congr fun N ↦ forall_congr' fun q ↦ ?_
    by_cases hq : (q : ℝ) ≠ 0 ∧ |(q : ℝ)| < 1 / ((N : ℝ) + 1)
    · simp [hq]
    · simp only [hq, ↓reduceIte, mem_univ, iff_true]; exact fun h1 h2 ↦ absurd ⟨h1, h2⟩ hq
  rw [hrat_eq]
  refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun q ↦ ?_
  split_ifs
  · have hm1 : Measurable fun p : Θ × ℝ ↦ statSelfAffineFun P Y p.1 (p.2 + (q : ℝ)) :=
      (measurable_uncurry_statSelfAffineFun P hY).comp
        (measurable_fst.prodMk (measurable_snd.add (measurable_const (a := (q : ℝ)))))
    exact (continuous_abs.measurable.comp
      (hm1.sub (measurable_uncurry_statSelfAffineFun P hY))) measurableSet_Iic
  · exact MeasurableSet.univ

private lemma ae_hasDerivAt_zero_at_normal_of_lyapunovExp_lt_zero (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y]
    (hφ : lyapunovExp P μ Y < 0) {x : ℝ} (hx : P.IsNormal x) :
    ∀ᵐ θ ∂μ, HasDerivAt (statSelfAffineFun P Y θ) 0 x := by
  obtain ⟨M, hM_neg⟩ := exists_truncLogRatio_sum_lt_zero (μ := μ) (Y := Y) P hφ
  let φM : ℝ := ∑ i : Fin m, P.len i *
    ((∫ θ, truncLogRatio M (baseRatio Y i θ) ∂μ) - Real.log (P.len i))
  have hae_slln : ∀ i : Fin m, ∀ᵐ θ ∂μ, Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n,
        if P.digitCode x k = i then
          truncLogRatio M (stepRatio Y (infPrefix (P.digitCode x) k) i θ) else 0) /
          (n : ℝ))
      atTop (𝓝 (P.len i * ∫ θ, truncLogRatio M (baseRatio Y i θ) ∂μ)) := fun i ↦
    ae_tendsto_sum_digit_slln P hx i (measurable_truncLogRatio M)
      (integrable_truncLogRatio_baseRatio M i)
  filter_upwards [ae_goodRealization (μ := μ) (Y := Y) P, ae_all_iff.mpr hae_slln] with θ hθ hlim
  have hsum_lim : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n,
        (truncLogRatio M (stepRatio Y (infPrefix (P.digitCode x) k) (P.digitCode x k) θ) -
          Real.log (P.len (P.digitCode x k)))) / (n : ℝ))
      atTop (𝓝 φM) :=
    tendsto_sum_digit_sub_log P hx
      (fun i k ↦ truncLogRatio M (stepRatio Y (infPrefix (P.digitCode x) k) i θ))
      (fun i ↦ ∫ θ', truncLogRatio M (baseRatio Y i θ') ∂μ) hlim
  have hxIoo := P.mem_Ioo_of_isNormal hx
  have hev_Icc : ∀ᶠ δ : ℝ in 𝓝[≠] 0, x + δ ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [nhdsWithin_le_nhds
      (Metric.ball_mem_nhds 0 (lt_min hxIoo.1 (sub_pos.mpr hxIoo.2)))] with δ hball
    have habs : |δ| < min x (1 - x) := by simpa [Real.dist_eq] using hball
    have h1 := abs_lt.mp (lt_of_lt_of_le habs (min_le_left _ _))
    have h2 := abs_lt.mp (lt_of_lt_of_le habs (min_le_right _ _))
    exact ⟨by linarith, by linarith⟩
  let avgSum : ℕ → ℝ := fun n ↦
    (∑ k ∈ Finset.range n,
      (truncLogRatio M (stepRatio Y (infPrefix (P.digitCode x) k) (P.digitCode x k) θ) -
        Real.log (P.len (P.digitCode x k)))) / (n : ℝ)
  let upper : ℝ → ℝ := fun δ ↦
    (P.commonIntervalDepth x δ : ℝ) *
      (avgSum (P.commonIntervalDepth x δ) +
        Real.log (P.wordLen (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ)) / |δ|) /
          (P.commonIntervalDepth x δ : ℝ))
  have hdepth := P.tendsto_commonIntervalDepth_atTop hx
  have hinner_lim : Tendsto (fun δ : ℝ ↦
      avgSum (P.commonIntervalDepth x δ) +
        Real.log (P.wordLen (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ)) / |δ|) /
          (P.commonIntervalDepth x δ : ℝ))
      (𝓝[≠] 0) (𝓝 φM) := by
    have h1 : Tendsto (fun δ : ℝ ↦ avgSum (P.commonIntervalDepth x δ)) (𝓝[≠] 0) (𝓝 φM) :=
      hsum_lim.comp hdepth
    simpa only [add_zero] using h1.add (P.tendsto_log_wordLen_div_abs_div hx)
  have hexp_zero : Tendsto (fun δ : ℝ ↦ Real.exp (upper δ)) (𝓝[≠] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.atTop_mul_neg hM_neg (tendsto_natCast_atTop_atTop.comp hdepth) hinner_lim)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [hev_Icc, self_mem_nhdsWithin, hdepth.eventually_ge_atTop 1] with δ hxδ hδ_ne hn1
  let n := P.commonIntervalDepth x δ
  let S_n := ∑ k ∈ Finset.range n,
    truncLogRatio M (stepRatio Y (infPrefix (P.digitCode x) k) (P.digitCode x k) θ)
  let L_n := P.wordLen (infPrefix (P.digitCode x) n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hF_x := statSelfAffineFun_mem_Icc_rect_of_mem_wordIcc P hθ
    (P.mem_wordIcc_commonIntervalDepth hx δ)
  have hF_xδ := statSelfAffineFun_mem_Icc_rect_of_mem_wordIcc P hθ
    (P.add_mem_wordIcc_commonIntervalDepth hx hδ_ne hxδ)
  have hosc : |statSelfAffineFun P Y θ (x + δ) - statSelfAffineFun P Y θ x| ≤
      wordHeight Y (infPrefix (P.digitCode x) n) θ := by
    rw [← rectTop_sub_rectBot, abs_le]
    exact ⟨by linarith [hF_xδ.1, hF_x.2], by linarith [hF_xδ.2, hF_x.1]⟩
  have hH_le : wordHeight Y (infPrefix (P.digitCode x) n) θ ≤ Real.exp S_n := by
    rw [wordHeight_infPrefix, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun k _ ↦ stepRatio_nonneg Y _ _ θ) fun k _ ↦ ?_
    rw [truncLogRatio, Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))]
    exact le_max_left _ _
  have hlen_exp : L_n = Real.exp (∑ k ∈ Finset.range n, Real.log (P.len (P.digitCode x k))) := by
    dsimp only [L_n]; rw [wordLen_infPrefix_eq_prod, Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ ↦ (Real.exp_log (P.len_pos _)).symm
  have hexp_eq : Real.exp (upper δ) = (Real.exp S_n / L_n) * (L_n / |δ|) := by
    have hupper_simp : upper δ =
        (S_n - ∑ k ∈ Finset.range n, Real.log (P.len (P.digitCode x k))) +
        Real.log (L_n / |δ|) := by
      dsimp only [upper, avgSum, n, S_n, L_n]
      rw [mul_add, mul_div_cancel₀ _ hn_pos.ne', mul_div_cancel₀ _ hn_pos.ne',
        Finset.sum_sub_distrib]
    rw [hupper_simp, Real.exp_add, Real.exp_sub, ← hlen_exp,
      Real.exp_log (div_pos (P.wordLen_pos _) (abs_pos.mpr hδ_ne))]
  have hLn_ne : L_n ≠ 0 := P.wordLen_ne_zero _
  rw [Real.norm_eq_abs, abs_mul, abs_inv, hexp_eq]
  calc |δ|⁻¹ * |statSelfAffineFun P Y θ (x + δ) - statSelfAffineFun P Y θ x|
      = |statSelfAffineFun P Y θ (x + δ) - statSelfAffineFun P Y θ x| / |δ| :=
          (div_eq_inv_mul _ _).symm
    _ ≤ Real.exp S_n / |δ| := div_le_div_of_nonneg_right (hosc.trans hH_le) (abs_nonneg δ)
    _ = (Real.exp S_n / L_n) * (L_n / |δ|) := by field_simp [hLn_ne, abs_ne_zero.mpr hδ_ne]

/-- When the Lyapunov exponent satisfies $\varphi < 0$, almost surely `statSelfAffineFun P Y θ` has
derivative $0$ at Lebesgue-almost every $x \in [0, 1]$. -/
theorem ae_hasDerivAt_zero_of_lyapunovExp_lt_zero (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y]
    (hφ : lyapunovExp P μ Y < 0) :
    ∀ᵐ θ ∂μ, ∀ᵐ x ∂unitLebesgue, HasDerivAt (statSelfAffineFun P Y θ) 0 x := by
  have hmset := measurableSet_good_and_hasDerivAt_zero (Y := Y) P
    (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))
  have hae_swap : ∀ᵐ x ∂unitLebesgue, ∀ᵐ θ ∂μ,
      GoodRealization m Y θ ∧ HasDerivAt (statSelfAffineFun P Y θ) 0 x := by
    filter_upwards [P.ae_isNormal] with x hx
    exact (ae_goodRealization (μ := μ) (Y := Y) P).and
      (ae_hasDerivAt_zero_at_normal_of_lyapunovExp_lt_zero P hφ hx)
  have hae_comm := (Measure.ae_ae_comm (μ := μ) (ν := unitLebesgue) hmset).mpr hae_swap
  filter_upwards [hae_comm] with θ hθ
  filter_upwards [hθ] with x hx using hx.2

/-- When $\varphi < 0$, almost surely `statSelfAffineFun P Y θ` is differentiable with derivative
$0$ at Lebesgue-almost every $x \in [0, 1]$. -/
theorem ae_deriv_eq_zero_of_lyapunovExp_lt_zero (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y]
    (hφ : lyapunovExp P μ Y < 0) :
    ∀ᵐ θ ∂μ, ∀ᵐ x ∂unitLebesgue,
      DifferentiableAt ℝ (statSelfAffineFun P Y θ) x ∧ deriv (statSelfAffineFun P Y θ) x = 0 := by
  filter_upwards [ae_hasDerivAt_zero_of_lyapunovExp_lt_zero P hφ] with θ hθ
  filter_upwards [hθ] with x hx using ⟨hx.differentiableAt, hx.deriv⟩

/-- When $\varphi < 0$, almost surely `statSelfAffineFun P Y θ` is differentiable within $[0, 1]$
with derivative $0$ at Lebesgue-almost every $x \in [0, 1]$. -/
theorem ae_derivWithin_eq_zero_of_lyapunovExp_lt_zero (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y]
    (hφ : lyapunovExp P μ Y < 0) :
    ∀ᵐ θ ∂μ, ∀ᵐ x ∂unitLebesgue,
      DifferentiableWithinAt ℝ (statSelfAffineFun P Y θ) (Icc 0 1) x ∧
        derivWithin (statSelfAffineFun P Y θ) (Icc 0 1) x = 0 := by
  filter_upwards [ae_hasDerivAt_zero_of_lyapunovExp_lt_zero P hφ] with θ hθ
  filter_upwards [hθ, ae_restrict_mem measurableSet_Icc] with x hx hx_mem
  have hwithin : HasDerivWithinAt (statSelfAffineFun P Y θ) 0 (Icc 0 1) x := hx.hasDerivWithinAt
  exact ⟨hwithin.differentiableWithinAt, hwithin.derivWithin (uniqueDiffOn_Icc_zero_one x hx_mem)⟩

/-! ### Part (2): non-differentiability when $\varphi \ge 0$ -/

private lemma measurable_stepSignedRatio_digitCode (P : UnitPartition m)
    (hY : ∀ w, Measurable (Y w)) (k : ℕ) (j : Fin m) :
    Measurable fun p : Θ × ℝ ↦ stepSignedRatio Y (infPrefix (P.digitCode p.2) k) j p.1 := by
  have heq : (fun p : Θ × ℝ ↦ stepSignedRatio Y (infPrefix (P.digitCode p.2) k) j p.1) =
      fun p ↦ ∑ w ∈ wordsOfLength m k,
        if infPrefix (P.digitCode p.2) k = w then stepSignedRatio Y w j p.1 else 0 := by
    ext ⟨θ, x⟩; rw [Finset.sum_ite_eq]; simp
  rw [heq]; refine Finset.measurable_fun_sum _ fun w _ ↦ ?_
  have hw_meas : MeasurableSet {x : ℝ | infPrefix (P.digitCode x) k = w} := by
    by_cases hlen : w.length = k
    · have hset : {x : ℝ | infPrefix (P.digitCode x) k = w} =
          ⋂ r : Fin k, (fun x ↦ P.digitCode x r.1) ⁻¹' {w[r.1]'(hlen ▸ r.2)} := by
        ext x; simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
        refine ⟨fun h r ↦ ?_, fun hr ↦ List.ext_getElem (by simp [hlen]) fun r hr1 _ ↦ ?_⟩
        · have hget := congrArg (fun l : List (Fin m) ↦ l[r.1]?) h
          simpa [hlen, r.2] using hget
        · rw [getElem_infPrefix]; exact hr ⟨r, by simpa using hr1⟩
      rw [hset]; exact MeasurableSet.iInter fun r ↦
        P.measurable_digitCode r.1 (measurableSet_singleton _)
    · rw [show {x : ℝ | infPrefix (P.digitCode x) k = w} = ∅ by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h ↦ hlen (h ▸ length_infPrefix _ k)]; exact MeasurableSet.empty
  exact Measurable.ite (hw_meas.preimage measurable_snd)
    ((measurable_stepSignedRatio w j (hY w)).comp measurable_fst) measurable_const

private lemma measurable_stepRatio_digitCode (P : UnitPartition m)
    (hY : ∀ w, Measurable (Y w)) (k : ℕ) :
    Measurable fun p : Θ × ℝ ↦
      stepRatio Y (infPrefix (P.digitCode p.2) k) (P.digitCode p.2 k) p.1 := by
  have heq : (fun p : Θ × ℝ ↦
      stepRatio Y (infPrefix (P.digitCode p.2) k) (P.digitCode p.2 k) p.1) =
      fun p ↦ ∑ i : Fin m, if P.digitCode p.2 k = i then
        |stepSignedRatio Y (infPrefix (P.digitCode p.2) k) i p.1| else 0 := by
    ext ⟨θ, x⟩; rw [Finset.sum_ite_eq]; simp [stepRatio_def]
  rw [heq]
  refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
  have hi_meas : MeasurableSet {p : Θ × ℝ | P.digitCode p.2 k = i} :=
    ((P.measurable_digitCode k) (measurableSet_singleton i)).preimage measurable_snd
  exact Measurable.ite hi_meas
    (continuous_abs.measurable.comp (measurable_stepSignedRatio_digitCode P hY k i))
    measurable_const

private lemma measurable_wordHeight_div_wordLen_digitCode (P : UnitPartition m)
    (hY : ∀ w, Measurable (Y w)) (n : ℕ) :
    Measurable fun p : Θ × ℝ ↦
      wordHeight Y (infPrefix (P.digitCode p.2) n) p.1 /
        P.wordLen (infPrefix (P.digitCode p.2) n) := by
  have heq : (fun p : Θ × ℝ ↦
      wordHeight Y (infPrefix (P.digitCode p.2) n) p.1 /
        P.wordLen (infPrefix (P.digitCode p.2) n)) =
      fun p ↦ ∏ k ∈ Finset.range n,
        (stepRatio Y (infPrefix (P.digitCode p.2) k) (P.digitCode p.2 k) p.1 /
          P.len (P.digitCode p.2 k)) := by
    ext ⟨θ, x⟩
    rw [wordHeight_infPrefix, wordLen_infPrefix_eq_prod, Finset.prod_div_distrib]
  rw [heq]
  refine Finset.measurable_fun_prod _ fun k _ ↦ ?_
  exact (measurable_stepRatio_digitCode P hY k).div
    ((measurable_of_countable P.len).comp ((P.measurable_digitCode k).comp measurable_snd))

private lemma ae_not_differentiableWithinAt_of_lyapunovExp_pos (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y]
    (hφ : 0 < lyapunovExp P μ Y) :
    ∀ᵐ θ ∂μ, ∀ᵐ x ∂unitLebesgue,
      ¬ DifferentiableWithinAt ℝ (statSelfAffineFun P Y θ) (Icc 0 1) x := by
  have hint_pos := integrable_log_baseRatio_of_lyapunovExp_nonneg P hφ.le
  let φ_real : ℝ := ∑ i : Fin m, P.len i *
    ((∫ θ, Real.log (baseRatio Y i θ) ∂μ) - Real.log (P.len i))
  have hφ_real_pos : 0 < φ_real :=
    EReal.coe_pos.mp (lyapunovExp_eq_coe_sum_of_nonneg P hφ.le ▸ hφ)
  let E : Set (Θ × ℝ) :=
    {p | GoodRealization m Y p.1} ∩ ({p | p.2 ∈ Icc (0 : ℝ) 1} ∩
      {p | Tendsto (fun n : ℕ ↦ wordHeight Y (infPrefix (P.digitCode p.2) n) p.1 /
        P.wordLen (infPrefix (P.digitCode p.2) n)) atTop atTop})
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {p : Θ × ℝ | GoodRealization m Y p.1} :=
      (measurableSet_goodRealization (Y := Y)
        (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))).preimage measurable_fst
    have h2 : MeasurableSet {p : Θ × ℝ | p.2 ∈ Icc (0 : ℝ) 1} :=
      measurableSet_Icc.preimage measurable_snd
    have heq : {p : Θ × ℝ | Tendsto (fun n : ℕ ↦
        wordHeight Y (infPrefix (P.digitCode p.2) n) p.1 /
          P.wordLen (infPrefix (P.digitCode p.2) n)) atTop atTop} =
        ⋂ K : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, if N ≤ n then
          {p : Θ × ℝ | (K : ℝ) ≤ wordHeight Y (infPrefix (P.digitCode p.2) n) p.1 /
            P.wordLen (infPrefix (P.digitCode p.2) n)}
        else univ := by
      ext p; simp only [tendsto_atTop, mem_ofPred_eq, mem_iInter, mem_iUnion, eventually_atTop]
      exact ⟨fun h K ↦ let ⟨N, hN⟩ := h (K : ℝ);
        ⟨N, fun n ↦ by split_ifs with hn; exacts [hN n hn, mem_univ _]⟩,
        fun h b ↦ let ⟨K, hK⟩ := exists_nat_ge b; let ⟨N, hN⟩ := h K;
        ⟨N, fun n hn ↦ hK.trans (by have := hN n; simpa [hn] using this)⟩⟩
    refine h1.inter (h2.inter ?_)
    rw [heq]
    refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦ ?_
    split_ifs
    · exact (measurable_wordHeight_div_wordLen_digitCode P
        (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)) n) measurableSet_Ici
    · exact MeasurableSet.univ
  have hae_swap : ∀ᵐ x ∂unitLebesgue, ∀ᵐ θ ∂μ, (θ, x) ∈ E := by
    filter_upwards [P.ae_isNormal] with x hx
    have hpos_step : ∀ k : ℕ, ∀ᵐ θ ∂μ,
        0 < stepRatio Y (infPrefix (P.digitCode x) k) (P.digitCode x k) θ := fun k ↦
      (identDistrib_stepRatio (infPrefix (P.digitCode x) k) (P.digitCode x k)).symm.ae_snd
        measurableSet_Ioi (hint_pos (P.digitCode x k)).1
    let gLog : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else Real.log u
    have hgLog_meas : Measurable gLog :=
      Measurable.ite measurableSet_Iic measurable_const measurable_id.log
    have hgLog_int : ∀ i : Fin m, Integrable (fun θ ↦ gLog (baseRatio Y i θ)) μ := fun i ↦
      (hint_pos i).2.congr ((hint_pos i).1.mono fun _ hθ ↦ by simp [gLog, not_le.mpr hθ])
    have hgLog_eq : ∀ i : Fin m,
        ∫ θ, gLog (baseRatio Y i θ) ∂μ = ∫ θ, Real.log (baseRatio Y i θ) ∂μ := fun i ↦
      integral_congr_ae ((hint_pos i).1.mono fun _ hθ ↦ by simp [gLog, not_le.mpr hθ])
    have hae_slln : ∀ i : Fin m, ∀ᵐ θ ∂μ, Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.range n,
          if P.digitCode x k = i then
            gLog (stepRatio Y (infPrefix (P.digitCode x) k) i θ) else 0) / (n : ℝ))
        atTop (𝓝 (P.len i * ∫ θ, Real.log (baseRatio Y i θ) ∂μ)) := fun i ↦ by
      simpa [hgLog_eq i] using ae_tendsto_sum_digit_slln P hx i hgLog_meas (hgLog_int i)
    filter_upwards [ae_goodRealization (μ := μ) (Y := Y) P,
      ae_all_iff.mpr hpos_step, ae_all_iff.mpr hae_slln] with θ hθ hpos_all hlim
    refine ⟨hθ, hx.mem_Icc, ?_⟩
    have hlog_lim := tendsto_sum_digit_sub_log P hx
      (fun i k ↦ gLog (stepRatio Y (infPrefix (P.digitCode x) k) i θ))
      (fun i ↦ ∫ θ', Real.log (baseRatio Y i θ') ∂μ) hlim
    have hexp_atTop := Real.tendsto_exp_atTop.comp
      (Tendsto.atTop_mul_pos hφ_real_pos tendsto_natCast_atTop_atTop hlog_lim)
    refine hexp_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change Real.exp ((n : ℝ) *
        ((∑ k ∈ Finset.range n,
            (gLog (stepRatio Y (infPrefix (P.digitCode x) k) (P.digitCode x k) θ) -
              Real.log (P.len (P.digitCode x k)))) / (n : ℝ))) =
      wordHeight Y (infPrefix (P.digitCode x) n) θ / P.wordLen (infPrefix (P.digitCode x) n)
    rw [mul_div_cancel₀ _ hn_ne, Real.exp_sum, wordHeight_infPrefix, wordLen_infPrefix_eq_prod,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk_pos := hpos_all k
    simp only [gLog, not_le.mpr hk_pos, ↓reduceIte, Real.exp_sub, Real.exp_log hk_pos,
      Real.exp_log (P.len_pos _)]
  have hae_comm := (Measure.ae_ae_comm (μ := μ) (ν := unitLebesgue) hE_meas).mpr hae_swap
  filter_upwards [hae_comm] with θ hθ
  filter_upwards [hθ] with x ⟨hgood, hx_mem, hlim⟩
  exact not_differentiableWithinAt_of_tendsto_secant_atTop P hgood hx_mem hlim

private noncomputable def criticalStepInc (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (k : ℕ) (p : Θ × ℝ) : ℝ :=
  if stepRatio Y (infPrefix (P.digitCode p.2) k) (P.digitCode p.2 k) p.1 ≤ 0 then 0
  else Real.log (stepRatio Y (infPrefix (P.digitCode p.2) k) (P.digitCode p.2 k) p.1 /
    P.len (P.digitCode p.2 k))

private lemma measurable_criticalStepInc (P : UnitPartition m)
    (hY : ∀ w, Measurable (Y w)) (k : ℕ) :
    Measurable (criticalStepInc P Y k) := by
  have hm_ratio := measurable_stepRatio_digitCode P hY k
  have hm_len : Measurable fun p : Θ × ℝ ↦ P.len (P.digitCode p.2 k) :=
    (measurable_of_countable P.len).comp ((P.measurable_digitCode k).comp measurable_snd)
  exact Measurable.ite (hm_ratio measurableSet_Iic) measurable_const (hm_ratio.div hm_len).log

private lemma lintegral_digitCode_indicator (P : UnitPartition m) (k : ℕ) (c : Fin m → ℝ≥0∞) :
    (∫⁻ x, c (P.digitCode x k) ∂unitLebesgue) =
      ∑ i : Fin m, ENNReal.ofReal (P.len i) * c i := by
  have hsum : ∀ x, c (P.digitCode x k) =
      ∑ i : Fin m, ((fun y ↦ P.digitCode y k) ⁻¹' {i}).indicator (fun _ ↦ c i) x := fun x ↦ by
    symm
    have hs : (∑ i : Fin m, ((fun y ↦ P.digitCode y k) ⁻¹' {i}).indicator (fun _ ↦ c i) x) =
        ∑ i : Fin m, if P.digitCode x k = i then c i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : P.digitCode x k = i <;> simp [Set.indicator, h]
    rw [hs, Finset.sum_ite_eq]; simp
  simp_rw [hsum]
  rw [lintegral_finsetSum Finset.univ fun i _ ↦
    measurable_const.indicator ((P.measurable_digitCode k) (measurableSet_singleton i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator_const ((P.measurable_digitCode k) (measurableSet_singleton i)),
    show (fun y ↦ P.digitCode y k) ⁻¹' {i} = {y | P.digitCode y k = i} from rfl,
    P.unitLebesgue_digitCode_eq k i, mul_comm]

private lemma criticalStepInc_law_eq (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y] (k : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (μ.prod unitLebesgue) (criticalStepInc P Y k ⁻¹' A) =
      ∑ i : Fin m, ENNReal.ofReal (P.len i) *
        μ {θ | (if baseRatio Y i θ ≤ 0 then 0
          else Real.log (baseRatio Y i θ / P.len i)) ∈ A} := by
  let g : Fin m → ℝ → ℝ := fun i u ↦ if u ≤ 0 then 0 else Real.log (u / P.len i)
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦
    Measurable.ite measurableSet_Iic measurable_const (measurable_id.div_const (P.len i)).log
  have hmset : MeasurableSet (criticalStepInc P Y k ⁻¹' A) :=
    (measurable_criticalStepInc P (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)) k) hA
  rw [Measure.prod_apply_symm hmset]
  have hslice : ∀ x : ℝ, μ ((fun θ ↦ (θ, x)) ⁻¹' (criticalStepInc P Y k ⁻¹' A)) =
      μ {θ | g (P.digitCode x k) (baseRatio Y (P.digitCode x k) θ) ∈ A} := fun x ↦ by
    have hpre : (fun θ ↦ (θ, x)) ⁻¹' (criticalStepInc P Y k ⁻¹' A) =
        (g (P.digitCode x k) ∘
          stepRatio Y (infPrefix (P.digitCode x) k) (P.digitCode x k)) ⁻¹' A := rfl
    exact hpre ▸ ((identDistrib_stepRatio (infPrefix (P.digitCode x) k) (P.digitCode x k)).comp
      (hg_meas (P.digitCode x k))).measure_mem_eq hA
  simp_rw [hslice]
  exact lintegral_digitCode_indicator P k fun i ↦ μ {θ | g i (baseRatio Y i θ) ∈ A}

private lemma identDistrib_criticalStepInc (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y] (k : ℕ) :
    IdentDistrib (criticalStepInc P Y k) (criticalStepInc P Y 0)
      (μ.prod unitLebesgue) (μ.prod unitLebesgue) :=
  have hm := fun r ↦ measurable_criticalStepInc P
    (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)) r
  ⟨(hm k).aemeasurable, (hm 0).aemeasurable, Measure.ext fun _ hA ↦ by
    rw [Measure.map_apply (hm k) hA, Measure.map_apply (hm 0) hA,
      criticalStepInc_law_eq P k hA, criticalStepInc_law_eq P 0 hA]⟩

private lemma iIndepFun_criticalStepInc (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y] :
    iIndepFun (criticalStepInc P Y) (μ.prod unitLebesgue) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let g : Fin m → ℝ → ℝ := fun i u ↦ if u ≤ 0 then 0 else Real.log (u / P.len i)
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦
    Measurable.ite measurableSet_Iic measurable_const (measurable_id.div_const (P.len i)).log
  let E : Set (Θ × ℝ) := ⋂ k ∈ S, criticalStepInc P Y k ⁻¹' sets k
  have hE_meas : MeasurableSet E := Finset.measurableSet_biInter S fun k hk ↦
    (measurable_criticalStepInc P (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)) k)
      (hsets k hk)
  rw [Measure.prod_apply_symm hE_meas]
  have hslice : ∀ x : ℝ, μ ((fun θ ↦ (θ, x)) ⁻¹' E) =
      ∏ k ∈ S, μ {θ | g (P.digitCode x k) (baseRatio Y (P.digitCode x k) θ) ∈ sets k} := fun x ↦ by
    let Yx : ℕ → Θ → ℝ := fun k θ ↦
      g (P.digitCode x k) (stepRatio Y (infPrefix (P.digitCode x) k) (P.digitCode x k) θ)
    have hinj : Function.Injective (infPrefix (P.digitCode x)) := fun a b hab ↦ by
      simpa [length_infPrefix] using congrArg List.length hab
    have hind_x : iIndepFun Yx μ := (iIndepFun_stepRatio (Y := Y) (μ := μ)
      (infPrefix (P.digitCode x)) hinj (P.digitCode x)).comp
      (fun k ↦ g (P.digitCode x k)) (fun k ↦ hg_meas (P.digitCode x k))
    have hpre : (fun θ ↦ (θ, x)) ⁻¹' E = ⋂ k ∈ S, Yx k ⁻¹' sets k := by
      ext θ; simp only [E, Yx, criticalStepInc, g, mem_preimage, mem_iInter]
    rw [hpre, hind_x.measure_inter_preimage_eq_mul S hsets]
    exact Finset.prod_congr rfl fun k hk ↦
      ((identDistrib_stepRatio (infPrefix (P.digitCode x) k) (P.digitCode x k)).comp
        (hg_meas (P.digitCode x k))).measure_mem_eq (hsets k hk)
  simp_rw [hslice]
  let FX : ℕ → ℝ → ℝ≥0∞ := fun k x ↦
    μ {θ | g (P.digitCode x k) (baseRatio Y (P.digitCode x k) θ) ∈ sets k}
  have hFX_meas : ∀ k, Measurable (FX k) := fun k ↦
    (measurable_of_countable fun i : Fin m ↦ μ {θ | g i (baseRatio Y i θ) ∈ sets k}).comp
      (P.measurable_digitCode k)
  have hind_FX : iIndepFun FX unitLebesgue := P.iIndepFun_digitCode.comp
    (fun k i ↦ μ {θ | g i (baseRatio Y i θ) ∈ sets k}) (fun _ ↦ measurable_of_countable _)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun S FX hind_FX hFX_meas]
  exact Finset.prod_congr rfl fun k hk ↦
    (lintegral_digitCode_indicator P k fun i ↦ μ {θ | g i (baseRatio Y i θ) ∈ sets k}).trans
      (criticalStepInc_law_eq P k (hsets k hk)).symm

private lemma integrable_and_integral_criticalStepInc_zero (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y]
    (hφ : lyapunovExp P μ Y = 0) :
    Integrable (criticalStepInc P Y 0) (μ.prod unitLebesgue) ∧
      ∫ p, criticalStepInc P Y 0 p ∂(μ.prod unitLebesgue) = 0 := by
  have hint_pos := integrable_log_baseRatio_of_lyapunovExp_nonneg P hφ.ge
  let g : Fin m → Θ → ℝ := fun i θ ↦
    if baseRatio Y i θ ≤ 0 then 0 else Real.log (baseRatio Y i θ / P.len i)
  have hg_int : ∀ i : Fin m, Integrable (g i) μ := fun i ↦
    ((hint_pos i).2.sub (integrable_const (Real.log (P.len i)))).congr
      ((hint_pos i).1.mono fun _ hθ ↦ by
        simp only [g, not_le.mpr hθ, ↓reduceIte]
        exact (Real.log_div hθ.ne' (P.len_ne_zero i)).symm)
  have hg_mean : ∀ i : Fin m,
      ∫ θ, g i θ ∂μ = (∫ θ, Real.log (baseRatio Y i θ) ∂μ) - Real.log (P.len i) := fun i ↦ by
    calc ∫ θ, g i θ ∂μ
        = ∫ θ, (Real.log (baseRatio Y i θ) - Real.log (P.len i)) ∂μ :=
          integral_congr_ae ((hint_pos i).1.mono fun _ hθ ↦ by
            simp [g, not_le.mpr hθ, Real.log_div hθ.ne' (P.len_ne_zero i)])
      _ = (∫ θ, Real.log (baseRatio Y i θ) ∂μ) - Real.log (P.len i) := by
          rw [integral_sub (hint_pos i).2 (integrable_const _), integral_const]; simp
  let S0 : Fin m → Set ℝ := fun i ↦ {x : ℝ | P.digitCode x 0 = i}
  have hS0_meas : ∀ i : Fin m, MeasurableSet (S0 i) := fun i ↦
    (P.measurable_digitCode 0) (measurableSet_singleton i)
  have hsum_eq : criticalStepInc P Y 0 = fun p : Θ × ℝ ↦
      ∑ i : Fin m, g i p.1 * (S0 i).indicator (1 : ℝ → ℝ) p.2 := by
    ext ⟨θ, x⟩
    have hs : (∑ i : Fin m, g i θ * (S0 i).indicator (1 : ℝ → ℝ) x) =
        ∑ i : Fin m, if P.digitCode x 0 = i then g i θ else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : x ∈ S0 i
        · have hc : P.digitCode x 0 = i := h
          rw [Set.indicator_of_mem h, Pi.one_apply, mul_one, ite_eq_left hc]
        · have hc : P.digitCode x 0 ≠ i := h
          rw [Set.indicator_of_notMem h, mul_zero, ite_eq_right hc]
    rw [hs, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, criticalStepInc, infPrefix_zero, g, baseRatio_def]
    rfl
  have hterm_int : ∀ i : Fin m, Integrable (fun p : Θ × ℝ ↦
      g i p.1 * (S0 i).indicator (1 : ℝ → ℝ) p.2) (μ.prod unitLebesgue) := fun i ↦
    (hg_int i).mul_prod ((integrable_const (1 : ℝ)).indicator (hS0_meas i))
  refine ⟨hsum_eq ▸ integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i, ?_⟩
  rw [hsum_eq, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  have hterm_val : ∀ i : Fin m,
      ∫ p, g i p.1 * (S0 i).indicator (1 : ℝ → ℝ) p.2 ∂(μ.prod unitLebesgue) =
      P.len i * ((∫ θ, Real.log (baseRatio Y i θ) ∂μ) - Real.log (P.len i)) := fun i ↦ by
    rw [integral_prod_mul (f := g i) (g := (S0 i).indicator (1 : ℝ → ℝ)),
      hg_mean i, integral_indicator_one (hS0_meas i), measureReal_def,
      P.unitLebesgue_digitCode_eq 0 i, ENNReal.toReal_ofReal (P.len_nonneg i), mul_comm]
  simp_rw [hterm_val]
  exact EReal.coe_eq_zero.mp ((lyapunovExp_eq_coe_sum_of_nonneg P hφ.ge).symm.trans hφ)

private lemma criticalStepInc_zero_nondegenerate (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y]
    (hpos : ∀ i : Fin m, ∀ᵐ θ ∂μ, 0 < baseRatio Y i θ) :
    (μ.prod unitLebesgue) {p | criticalStepInc P Y 0 p = 0} ≠ 1 := by
  let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩
  have hprob_lt : μ {θ | baseSignedRatio Y lastIdx θ = P.len lastIdx} < 1 :=
    IsStatSelfAffine.prob_signedRatio_eq_len_lt_one lastIdx
      (by have := P.two_le; dsimp [lastIdx]; omega)
  have hratio_eq_signed : ∀ θ, baseRatio Y lastIdx θ = baseSignedRatio Y lastIdx θ := fun θ ↦ by
    rw [baseRatio_def, stepRatio_def, ← baseSignedRatio_def, abs_of_nonneg]
    have hsucc : lastIdx.succ = Fin.last m := by ext; simp [lastIdx, Nat.sub_add_cancel P.pos]
    rw [baseSignedRatio_def, stepSignedRatio_def, hsucc, extCoord_last Y [] θ P.pos]
    linarith [(extCoord_mem_Icc Y [] θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) [] θ)
      lastIdx.castSucc).2]
  have hne_pos : 0 < μ {θ | baseRatio Y lastIdx θ ≠ P.len lastIdx} := by
    have heq_set : {θ | baseRatio Y lastIdx θ ≠ P.len lastIdx} =
        {θ | baseSignedRatio Y lastIdx θ = P.len lastIdx}ᶜ := by ext θ; simp [hratio_eq_signed θ]
    have hmset : MeasurableSet {θ | baseSignedRatio Y lastIdx θ = P.len lastIdx} :=
      (measurable_baseSignedRatio lastIdx (IsStatSelfAffineProcess.measurable (μ := μ) []))
        (measurableSet_singleton _)
    rw [heq_set, measure_compl hmset (measure_ne_top μ _), measure_univ]
    exact tsub_pos_of_lt hprob_lt
  let A : Set Θ := {θ | 0 < baseRatio Y lastIdx θ ∧ baseRatio Y lastIdx θ ≠ P.len lastIdx}
  have hA_pos : 0 < μ A := by
    have hcov : {θ | baseRatio Y lastIdx θ ≠ P.len lastIdx} ⊆
        A ∪ {θ | ¬ 0 < baseRatio Y lastIdx θ} := fun θ hθ ↦
      if hp : 0 < baseRatio Y lastIdx θ then Or.inl ⟨hp, hθ⟩ else Or.inr hp
    exact hne_pos.trans_le ((measure_mono hcov).trans
      ((measure_union_le _ _).trans_eq (by rw [ae_iff.mp (hpos lastIdx), add_zero])))
  let B : Set ℝ := {x | P.digitCode x 0 = lastIdx}
  have hB_pos : 0 < unitLebesgue B := by
    rw [P.unitLebesgue_digitCode_eq 0 lastIdx]; exact ENNReal.ofReal_pos.mpr (P.len_pos lastIdx)
  have hsub : A ×ˢ B ⊆ {p : Θ × ℝ | criticalStepInc P Y 0 p ≠ 0} := by
    rintro ⟨θ, x⟩ ⟨⟨h1, h2⟩, hx⟩
    simp only [B, mem_ofPred_eq] at hx
    simp only [mem_ofPred_eq, criticalStepInc, infPrefix_zero, hx, ← baseRatio_def,
      not_le.mpr h1, ↓reduceIte]
    intro hlog0
    have hdiv1 : baseRatio Y lastIdx θ / P.len lastIdx = 1 :=
      (Real.log_eq_zero.mp hlog0).resolve_left (div_pos h1 (P.len_pos lastIdx)).ne' |>.resolve_right
        (by linarith [div_pos h1 (P.len_pos lastIdx)])
    exact h2 ((div_eq_one_iff_eq (P.len_ne_zero lastIdx)).mp hdiv1)
  have hprod_pos : 0 < (μ.prod unitLebesgue) {p | criticalStepInc P Y 0 p ≠ 0} :=
    (ENNReal.mul_pos hA_pos.ne' hB_pos.ne').trans_le
      ((Measure.prod_prod A B).symm.trans_le (measure_mono hsub))
  intro h1
  have hm0 : MeasurableSet {p : Θ × ℝ | criticalStepInc P Y 0 p = 0} :=
    (measurable_criticalStepInc P (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)) 0)
      (measurableSet_singleton 0)
  have hcompl0 : (μ.prod unitLebesgue) {p : Θ × ℝ | criticalStepInc P Y 0 p = 0}ᶜ = 0 := by
    rw [measure_compl hm0 (measure_ne_top _ _), measure_univ, h1, tsub_self]
  exact hprod_pos.ne' (by simpa [compl_ofPred] using hcompl0)

private lemma ae_not_differentiableWithinAt_of_lyapunovExp_eq_zero (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y]
    (hφ : lyapunovExp P μ Y = 0) :
    ∀ᵐ θ ∂μ, ∀ᵐ x ∂unitLebesgue,
      ¬ DifferentiableWithinAt ℝ (statSelfAffineFun P Y θ) (Icc 0 1) x := by
  have hint_pos := integrable_log_baseRatio_of_lyapunovExp_nonneg P hφ.ge
  obtain ⟨hint_X0, hmean_X0⟩ := integrable_and_integral_criticalStepInc_zero P hφ
  have hosc := ProbabilityTheory.frequently_walkSum_pos_of_integral_eq_zero
    (iIndepFun_criticalStepInc P) (identDistrib_criticalStepInc P) hint_X0 hmean_X0
    (criticalStepInc_zero_nondegenerate P fun i ↦ (hint_pos i).1)
  let j1 : Fin m := ⟨1, P.one_lt⟩
  have hj1_lt : μ {θ | baseSignedRatio Y j1 θ = P.len j1} < 1 :=
    IsStatSelfAffine.prob_signedRatio_eq_len_lt_one j1 (by simp [j1])
  let E_good : Set (Θ × ℝ) := {p | GoodRealization m Y p.1 ∧ p.2 ∈ Icc (0 : ℝ) 1}
  let E_pos : Set (Θ × ℝ) :=
    ⋂ k : ℕ, {p | 0 < stepRatio Y (infPrefix (P.digitCode p.2) k) (P.digitCode p.2 k) p.1}
  let E_nt : Set (Θ × ℝ) :=
    {p | ¬ Tendsto (fun n : ℕ ↦
      stepSignedRatio Y (infPrefix (P.digitCode p.2) n) j1 p.1 / P.len j1) atTop (𝓝 1)}
  have hY_meas : ∀ w, Measurable (Y w) := IsStatSelfAffineProcess.measurable (μ := μ)
  have hm_good : MeasurableSet E_good :=
    ((measurableSet_goodRealization hY_meas).preimage measurable_fst).inter
      (measurableSet_Icc.preimage measurable_snd)
  have hm_pos : MeasurableSet E_pos :=
    MeasurableSet.iInter fun k ↦ (measurable_stepRatio_digitCode P hY_meas k) measurableSet_Ioi
  have hm_nt : MeasurableSet E_nt :=
    (measurableSet_tendsto (𝓝 (1 : ℝ)) fun n ↦
      (measurable_stepSignedRatio_digitCode P hY_meas n j1).div_const (P.len j1)).compl
  have hae_good : ∀ᵐ p ∂(μ.prod unitLebesgue), p ∈ E_good := by
    refine (Measure.ae_prod_iff_ae_ae hm_good).mpr ?_
    filter_upwards [ae_goodRealization (μ := μ) (Y := Y) P] with θ hθ
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using ⟨hθ, hx⟩
  have hae_pos : ∀ᵐ p ∂(μ.prod unitLebesgue), p ∈ E_pos := by
    refine (Measure.ae_prod_iff_ae_ae hm_pos).mpr
      ((Measure.ae_ae_comm (μ := μ) (ν := unitLebesgue) hm_pos).mpr
        (ae_of_all unitLebesgue fun x ↦ ?_))
    have hk_ae : ∀ k : ℕ, ∀ᵐ θ ∂μ,
        0 < stepRatio Y (infPrefix (P.digitCode x) k) (P.digitCode x k) θ := fun k ↦
      (identDistrib_stepRatio (infPrefix (P.digitCode x) k) (P.digitCode x k)).symm.ae_snd
        measurableSet_Ioi (hint_pos (P.digitCode x k)).1
    filter_upwards [ae_all_iff.mpr hk_ae] with θ hθ using mem_iInter.mpr hθ
  have hae_nt : ∀ᵐ p ∂(μ.prod unitLebesgue), p ∈ E_nt :=
    (Measure.ae_prod_iff_ae_ae hm_nt).mpr
      ((Measure.ae_ae_comm (μ := μ) (ν := unitLebesgue) hm_nt).mpr
        (ae_of_all unitLebesgue fun x ↦ by
          rw [ae_iff]
          simpa [E_nt] using
            measure_tendsto_stepSignedRatio_div_len_eq_zero P j1 hj1_lt (P.digitCode x)))
  have hae_iter := Measure.ae_ae_of_ae_prod (hae_good.and (hae_pos.and (hae_nt.and hosc)))
  filter_upwards [hae_iter] with θ hθ
  filter_upwards [hθ] with x ⟨⟨hgood, hx_mem⟩, hpos_all, hnt, hfreq⟩ hdiff
  have hc0 : derivWithin (statSelfAffineFun P Y θ) (Icc 0 1) x = 0 := by
    by_contra hne
    exact hnt (tendsto_stepSignedRatio_div_len_of_hasDerivWithinAt_ne_zero P hgood hx_mem
      hdiff.hasDerivWithinAt hne j1)
  have hderiv0 : HasDerivWithinAt (statSelfAffineFun P Y θ) 0 (Icc 0 1) x := by
    have hd := hdiff.hasDerivWithinAt
    rwa [hc0] at hd
  have hsec0 : Tendsto (fun n : ℕ ↦
      wordHeight Y (infPrefix (P.digitCode x) n) θ /
        P.wordLen (infPrefix (P.digitCode x) n)) atTop (𝓝 0) := by
    have habs := (tendsto_wordSignedHeight_div_wordLen_of_hasDerivWithinAt P hgood hx_mem
      hderiv0).abs
    rw [abs_zero] at habs
    exact habs.congr fun n ↦ by rw [abs_div, wordHeight_def, abs_of_pos (P.wordLen_pos _)]
  have hfreq1 : ∃ᶠ n : ℕ in atTop,
      1 < wordHeight Y (infPrefix (P.digitCode x) n) θ /
        P.wordLen (infPrefix (P.digitCode x) n) := by
    refine hfreq.mono fun n hn ↦ ?_
    have hexp_eq : Real.exp (ProbabilityTheory.walkSum (criticalStepInc P Y) n (θ, x)) =
        wordHeight Y (infPrefix (P.digitCode x) n) θ /
          P.wordLen (infPrefix (P.digitCode x) n) := by
      rw [ProbabilityTheory.walkSum_def, Real.exp_sum, wordHeight_infPrefix,
        wordLen_infPrefix_eq_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk_pos : 0 < stepRatio Y (infPrefix (P.digitCode x) k) (P.digitCode x k) θ :=
        mem_iInter.mp hpos_all k
      simp only [criticalStepInc, not_le.mpr hk_pos, ↓reduceIte]
      exact Real.exp_log (div_pos hk_pos (P.len_pos _))
    exact hexp_eq ▸ Real.one_lt_exp_iff.mpr hn
  obtain ⟨n, hgt1, hlt1⟩ :=
    (hfreq1.and_eventually (hsec0.eventually (Iio_mem_nhds zero_lt_one))).exists
  exact lt_irrefl (1 : ℝ) (hgt1.trans hlt1)

/-- When the Lyapunov exponent satisfies $\varphi \ge 0$, almost surely `statSelfAffineFun P Y θ`
is not differentiable within $[0, 1]$ at Lebesgue-almost every $x \in [0, 1]$. -/
theorem ae_not_differentiableWithinAt_of_lyapunovExp_nonneg (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y]
    (hφ : 0 ≤ lyapunovExp P μ Y) :
    ∀ᵐ θ ∂μ, ∀ᵐ x ∂unitLebesgue,
      ¬ DifferentiableWithinAt ℝ (statSelfAffineFun P Y θ) (Icc 0 1) x := by
  rcases eq_or_lt_of_le hφ with heq | hpos
  · exact ae_not_differentiableWithinAt_of_lyapunovExp_eq_zero P heq.symm
  · exact ae_not_differentiableWithinAt_of_lyapunovExp_pos P hpos

/-- When the Lyapunov exponent satisfies $\varphi \ge 0$, almost surely `statSelfAffineFun P Y θ`
is not differentiable at Lebesgue-almost every $x \in [0, 1]$. -/
theorem ae_not_differentiableAt_of_lyapunovExp_nonneg (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y]
    (hφ : 0 ≤ lyapunovExp P μ Y) :
    ∀ᵐ θ ∂μ, ∀ᵐ x ∂unitLebesgue, ¬ DifferentiableAt ℝ (statSelfAffineFun P Y θ) x := by
  filter_upwards [ae_not_differentiableWithinAt_of_lyapunovExp_nonneg P hφ] with θ hθ
  filter_upwards [hθ] with x hnd hdiff using hnd hdiff.differentiableWithinAt

/-- Complete differentiability dichotomy for statistically self-affine functions:
* if $\varphi < 0$, then almost surely $F_\theta'(x) = 0$ for $\lambda$-almost every $x \in [0, 1]$;
* if $\varphi \ge 0$, then almost surely $F_\theta$ is non-differentiable at $\lambda$-almost every
  $x \in [0, 1]$. -/
theorem ae_differentiability_dichotomy (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y] :
    (lyapunovExp P μ Y < 0 →
      ∀ᵐ θ ∂μ, ∀ᵐ x ∂unitLebesgue, HasDerivAt (statSelfAffineFun P Y θ) 0 x) ∧
    (0 ≤ lyapunovExp P μ Y →
      ∀ᵐ θ ∂μ, ∀ᵐ x ∂unitLebesgue, ¬ DifferentiableAt ℝ (statSelfAffineFun P Y θ) x) :=
  ⟨ae_hasDerivAt_zero_of_lyapunovExp_lt_zero P, ae_not_differentiableAt_of_lyapunovExp_nonneg P⟩

end DifferentiabilityDichotomy

end Papers.arxiv_2208_00035
