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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2208_00035.Continuity
public import Papers.arxiv_2208_00035.NormalNumbers

import Mathlib.Probability.Independence.Integration

/-!
# Pointwise Vanishing of Finite Derivatives and Extended-Real Lyapunov Exponent

This module proves that at any fixed point $x$, almost surely the only possible finite derivative
of a statistically self-affine function $F_\theta$ is $0$, and develops the extended-real Lyapunov
exponent $\varphi = \sum_{i=0}^{m-1} l_i (\mathbb{E}[\log a_i] - \log l_i) \in
\overline{\mathbb{R}}$ together with its Bochner-integral bridges (`arXiv:2208.00035`).

## Main declarations

* `Papers.«arxiv-2208.00035».tendsto_stepSignedRatio_div_len_of_hasDerivWithinAt_ne_zero`,
  `Papers.«arxiv-2208.00035».ae_derivWithin_eq_zero_of_exists_baseSignedRatio_ne_len`,
  `Papers.«arxiv-2208.00035».ae_deriv_eq_zero_of_exists_baseSignedRatio_ne_len`,
  `Papers.«arxiv-2208.00035».ae_derivWithin_eq_zero_of_exists_coord_ne_pts`,
  `Papers.«arxiv-2208.00035».ae_derivWithin_eq_zero_of_differentiableWithinAt`,
  `Papers.«arxiv-2208.00035».ae_deriv_eq_zero_of_differentiableAt`: pointwise almost-sure
  vanishing of any finite derivative.
* `Papers.«arxiv-2208.00035».expectedLogBaseRatio`,
  `Papers.«arxiv-2208.00035».lyapunovExp`,
  `Papers.«arxiv-2208.00035».expectedLogBaseRatio_eq_integral`,
  `Papers.«arxiv-2208.00035».lyapunovExp_eq_coe_sum`,
  `Papers.«arxiv-2208.00035».integrable_log_baseRatio_of_lyapunovExp_nonneg`,
  `Papers.«arxiv-2208.00035».lyapunovExp_eq_coe_sum_of_nonneg`: extended-real Lyapunov functional
  $\varphi$ and Bochner-integral bridges.

## Source correspondence

* `random-self-affine-functions.tex` (`arXiv:2208.00035`):
  - `\label{prop:easy}` (lines 446--472) and Remark (lines 474--478):
    `tendsto_stepSignedRatio_div_len_of_hasDerivWithinAt_ne_zero`,
    `ae_derivWithin_eq_zero_of_exists_baseSignedRatio_ne_len`,
    `ae_deriv_eq_zero_of_exists_baseSignedRatio_ne_len`,
    `ae_derivWithin_eq_zero_of_exists_coord_ne_pts`,
    `ae_derivWithin_eq_zero_of_differentiableWithinAt`,
    `ae_deriv_eq_zero_of_differentiableAt`.
  - `\label{diff thm}` (Lyapunov functional $\varphi$, line 325): `expectedLogBaseRatio`,
    `lyapunovExp`, `expectedLogBaseRatio_eq_integral`, `lyapunovExp_eq_coe_sum`,
    `integrable_log_baseRatio_of_lyapunovExp_nonneg`, `lyapunovExp_eq_coe_sum_of_nonneg`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2208_00035

open ProbabilityTheory

/-! ### Vanishing of any finite derivative at a fixed point -/

section DeterministicVanishing

variable {m : ℕ} {Θ : Type*} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}

/-- Product formula $l_{\omega|_n} = \prod_{k=0}^{n-1} l_{\omega_k}$ for prefix interval lengths. -/
theorem wordLen_infPrefix_eq_prod {P : UnitPartition m} (ω : ℕ → Fin m) (n : ℕ) :
    P.wordLen (infPrefix ω n) = ∏ k ∈ Finset.range n, P.len (ω k) := by
  induction n with
  | zero => simp
  | succ r ih => rw [infPrefix_succ, P.wordLen_append, P.wordLen_singleton, ih,
      Finset.prod_range_succ]

private lemma tendsto_secant_subinterval_eq_derivWithin (P : UnitPartition m) {θ : Θ}
    {x c : ℝ} (hc : HasDerivWithinAt (statSelfAffineFun P Y θ) c (Icc 0 1) x)
    (a d u v : ℕ → ℝ) (ha_le : ∀ n, a n ≤ x) (hx_le : ∀ n, x ≤ d n)
    (hau : ∀ n, a n ≤ u n) (huv : ∀ n, u n ≤ v n) (hvd : ∀ n, v n ≤ d n)
    (ha_mem : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hd_mem : ∀ n, d n ∈ Icc (0 : ℝ) 1)
    (ha_lim : Tendsto a atTop (𝓝 x)) (hd_lim : Tendsto d atTop (𝓝 x))
    (κ : ℝ) (hκ_pos : 0 < κ) (huv_len : ∀ n, v n - u n = κ * (d n - a n))
    (had_pos : ∀ n, 0 < d n - a n) :
    Tendsto (fun n : ℕ ↦ (statSelfAffineFun P Y θ (v n) - statSelfAffineFun P Y θ (u n)) /
      (v n - u n)) atTop (𝓝 c) := by
  let f := statSelfAffineFun P Y θ
  have hl : (fun z : ℝ ↦ f z - f x - (z - x) * c) =o[𝓝[Icc 0 1] x] fun z ↦ z - x := by
    simpa only [smul_eq_mul] using hc.isLittleO
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp (hl.bound (by positivity : 0 < ε * κ / 4))
  filter_upwards [(Metric.tendsto_nhds.mp ha_lim) r hr_pos,
    (Metric.tendsto_nhds.mp hd_lim) r hr_pos] with n hna hnd
  have hu_mem : u n ∈ Icc (0 : ℝ) 1 :=
    ⟨(ha_mem n).1.trans (hau n), ((huv n).trans (hvd n)).trans (hd_mem n).2⟩
  have hv_mem : v n ∈ Icc (0 : ℝ) 1 :=
    ⟨(ha_mem n).1.trans ((hau n).trans (huv n)), (hvd n).trans (hd_mem n).2⟩
  rw [Real.dist_eq, abs_lt] at hna hnd
  have hnu : dist (u n) x < r := by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hau n], by linarith [huv n, hvd n]⟩
  have hnv : dist (v n) x < r := by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hau n, huv n], by linarith [hvd n]⟩
  have hdiff_u : |f (u n) - f x - (u n - x) * c| ≤ (ε * κ / 4) * |u n - x| := by
    simpa [Real.norm_eq_abs] using hr ⟨hnu, hu_mem⟩
  have hdiff_v : |f (v n) - f x - (v n - x) * c| ≤ (ε * κ / 4) * |v n - x| := by
    simpa [Real.norm_eq_abs] using hr ⟨hnv, hv_mem⟩
  have hux : |u n - x| ≤ d n - a n :=
    abs_le.mpr ⟨by linarith [hau n, hx_le n], by linarith [huv n, hvd n, ha_le n]⟩
  have hvx : |v n - x| ≤ d n - a n :=
    abs_le.mpr ⟨by linarith [hau n, huv n, hx_le n], by linarith [hvd n, ha_le n]⟩
  have htri : |(f (v n) - f (u n)) - c * (v n - u n)| ≤ (ε * κ / 2) * (d n - a n) := by
    calc |(f (v n) - f (u n)) - c * (v n - u n)|
        = |(f (v n) - f x - (v n - x) * c) - (f (u n) - f x - (u n - x) * c)| := by ring_nf
      _ ≤ |f (v n) - f x - (v n - x) * c| + |f (u n) - f x - (u n - x) * c| := abs_sub _ _
      _ ≤ (ε * κ / 4) * |v n - x| + (ε * κ / 4) * |u n - x| := add_le_add hdiff_v hdiff_u
      _ ≤ (ε * κ / 4) * (d n - a n) + (ε * κ / 4) * (d n - a n) := by gcongr
      _ = (ε * κ / 2) * (d n - a n) := by ring
  have hvu_pos : 0 < v n - u n := by rw [huv_len n]; exact mul_pos hκ_pos (had_pos n)
  rw [Real.dist_eq, show (f (v n) - f (u n)) / (v n - u n) - c =
      ((f (v n) - f (u n)) - c * (v n - u n)) / (v n - u n) by field_simp [hvu_pos.ne'],
    abs_div, abs_of_pos hvu_pos]
  calc |f (v n) - f (u n) - c * (v n - u n)| / (v n - u n)
      ≤ ((ε * κ / 2) * (d n - a n)) / (v n - u n) :=
          div_le_div_of_nonneg_right htri hvu_pos.le
    _ = ((ε * κ / 2) * (d n - a n)) / (κ * (d n - a n)) := by rw [huv_len n]
    _ = ε / 2 := by field_simp [hκ_pos.ne', (had_pos n).ne']
    _ < ε := half_lt_self hε

/-- Along a good realization, basic-interval secant slopes converge to any derivative within
$[0, 1]$. -/
theorem tendsto_wordSignedHeight_div_wordLen_of_hasDerivWithinAt (P : UnitPartition m)
    {θ : Θ} (hθ : GoodRealization m Y θ) {x c : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hc : HasDerivWithinAt (statSelfAffineFun P Y θ) c (Icc 0 1) x) :
    Tendsto (fun n : ℕ ↦ wordSignedHeight Y (infPrefix (P.digitCode x) n) θ /
      P.wordLen (infPrefix (P.digitCode x) n)) atTop (𝓝 c) := by
  let a : ℕ → ℝ := fun n ↦ P.wordLeftPt (infPrefix (P.digitCode x) n)
  let d : ℕ → ℝ := fun n ↦ P.wordRightPt (infPrefix (P.digitCode x) n)
  have ht := tendsto_secant_subinterval_eq_derivWithin P hc a d a d
    (fun n ↦ (P.mem_wordIcc_infPrefix hx n).1) (fun n ↦ (P.mem_wordIcc_infPrefix hx n).2)
    (fun _ ↦ le_rfl) (fun n ↦ P.wordLeftPt_le_wordRightPt _) (fun _ ↦ le_rfl)
    (fun n ↦ Ico_subset_Icc_self (P.wordLeftPt_mem_Ico _)) (fun n ↦ P.wordRightPt_mem_Icc _)
    (P.tendsto_wordLeftPt_infPrefix hx) (P.tendsto_wordRightPt_infPrefix hx) 1 zero_lt_one
    (fun _ ↦ (one_mul _).symm)
    (fun n ↦ by simp only [d, a, P.wordRightPt_sub_wordLeftPt]; exact P.wordLen_pos _)
  refine ht.congr fun n ↦ ?_
  rw [statSelfAffineFun_wordRightPt_sub_wordLeftPt P hθ, P.wordRightPt_sub_wordLeftPt]

/-- Divergence of unsigned basic-interval secant slopes to $+\infty$ precludes differentiability
within $[0, 1]$. -/
theorem not_differentiableWithinAt_of_tendsto_secant_atTop (P : UnitPartition m)
    {θ : Θ} (hθ : GoodRealization m Y θ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto (fun n : ℕ ↦ wordHeight Y (infPrefix (P.digitCode x) n) θ /
      P.wordLen (infPrefix (P.digitCode x) n)) atTop atTop) :
    ¬ DifferentiableWithinAt ℝ (statSelfAffineFun P Y θ) (Icc 0 1) x := by
  intro hdiff
  have hsec := (tendsto_wordSignedHeight_div_wordLen_of_hasDerivWithinAt P hθ hx
    hdiff.hasDerivWithinAt).abs
  have habs : (fun n : ℕ ↦ |wordSignedHeight Y (infPrefix (P.digitCode x) n) θ /
      P.wordLen (infPrefix (P.digitCode x) n)|) =
      fun n ↦ wordHeight Y (infPrefix (P.digitCode x) n) θ /
        P.wordLen (infPrefix (P.digitCode x) n) := by
    ext n; rw [abs_div, wordHeight_def, abs_of_pos (P.wordLen_pos _)]
  rw [habs] at hsec
  exact not_tendsto_nhds_of_tendsto_atTop hlim _ hsec

/-- Deterministic key lemma: on a good realization $\theta$, if $F_\theta$ has nonzero derivative
$c \ne 0$ within $[0, 1]$ at $x \in [0, 1]$, then for every $j \in \mathrm{Fin}\, m$, the
step ratios $\tilde{a}_{\omega(x)|_n, j}(\theta) / l_j$ converge to $1$ as $n \to \infty$. -/
theorem tendsto_stepSignedRatio_div_len_of_hasDerivWithinAt_ne_zero (P : UnitPartition m)
    {θ : Θ} (hθ : GoodRealization m Y θ) {x c : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hc : HasDerivWithinAt (statSelfAffineFun P Y θ) c (Icc 0 1) x) (hc0 : c ≠ 0)
    (j : Fin m) :
    Tendsto (fun n : ℕ ↦ stepSignedRatio Y (infPrefix (P.digitCode x) n) j θ / P.len j)
      atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun n ↦ P.wordLeftPt (infPrefix (P.digitCode x) n)
  let d : ℕ → ℝ := fun n ↦ P.wordRightPt (infPrefix (P.digitCode x) n)
  let u : ℕ → ℝ := fun n ↦ P.wordLeftPt (infPrefix (P.digitCode x) n ++ [j])
  let v : ℕ → ℝ := fun n ↦ P.wordRightPt (infPrefix (P.digitCode x) n ++ [j])
  have ha_mem : ∀ n, a n ∈ Icc (0 : ℝ) 1 := fun n ↦ Ico_subset_Icc_self (P.wordLeftPt_mem_Ico _)
  have hd_mem : ∀ n, d n ∈ Icc (0 : ℝ) 1 := fun n ↦ P.wordRightPt_mem_Icc _
  have hmem_n : ∀ n, x ∈ Icc (a n) (d n) := fun n ↦ P.mem_wordIcc_infPrefix hx n
  have hmain := tendsto_wordSignedHeight_div_wordLen_of_hasDerivWithinAt P hθ hx hc
  have hsub : Tendsto (fun n : ℕ ↦
      (wordSignedHeight Y (infPrefix (P.digitCode x) n) θ *
          stepSignedRatio Y (infPrefix (P.digitCode x) n) j θ) /
        (P.wordLen (infPrefix (P.digitCode x) n) * P.len j)) atTop (𝓝 c) := by
    have hsub_icc : ∀ n, Icc (u n) (v n) ⊆ Icc (a n) (d n) := fun n ↦
      P.wordIcc_subset_of_isPrefix ⟨[j], rfl⟩
    have ht := tendsto_secant_subinterval_eq_derivWithin P hc a d u v
      (fun n ↦ (hmem_n n).1) (fun n ↦ (hmem_n n).2)
      (fun n ↦ (hsub_icc n ⟨le_rfl, P.wordLeftPt_le_wordRightPt _⟩).1)
      (fun n ↦ P.wordLeftPt_le_wordRightPt _)
      (fun n ↦ (hsub_icc n ⟨P.wordLeftPt_le_wordRightPt _, le_rfl⟩).2)
      ha_mem hd_mem (P.tendsto_wordLeftPt_infPrefix hx) (P.tendsto_wordRightPt_infPrefix hx)
      (P.len j) (P.len_pos j)
      (fun n ↦ by simp only [u, v, d, a, P.wordRightPt_sub_wordLeftPt, P.wordLen_append,
        P.wordLen_singleton, mul_comm])
      (fun n ↦ by simp only [d, a, P.wordRightPt_sub_wordLeftPt]; exact P.wordLen_pos _)
    refine ht.congr fun n ↦ ?_
    simp only [u, v]
    rw [statSelfAffineFun_wordRightPt_sub_wordLeftPt P hθ, P.wordRightPt_sub_wordLeftPt,
      wordSignedHeight_append_singleton, P.wordLen_append, P.wordLen_singleton]
  have hdiv := hsub.div hmain hc0
  rw [div_self hc0] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hmain.eventually_ne hc0] with n hn
  have hH0 : wordSignedHeight Y (infPrefix (P.digitCode x) n) θ ≠ 0 := fun h0 ↦ by simp [h0] at hn
  change ((wordSignedHeight Y (infPrefix (P.digitCode x) n) θ *
        stepSignedRatio Y (infPrefix (P.digitCode x) n) j θ) /
      (P.wordLen (infPrefix (P.digitCode x) n) * P.len j)) /
    (wordSignedHeight Y (infPrefix (P.digitCode x) n) θ /
      P.wordLen (infPrefix (P.digitCode x) n)) = _
  field_simp [hH0, P.wordLen_ne_zero _, P.len_ne_zero j]

end DeterministicVanishing

section VanishingDerivative

variable {m : ℕ} {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
  {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}

/-- Zero probability that independent identically distributed non-diagonal step ratios converge to
$l_j$. -/
theorem measure_tendsto_stepSignedRatio_div_len_eq_zero (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y]
    (j : Fin m) (hj : μ {θ | baseSignedRatio Y j θ = P.len j} < 1)
    (ω : ℕ → Fin m) :
    μ {θ | Tendsto (fun n : ℕ ↦ stepSignedRatio Y (infPrefix ω n) j θ / P.len j)
      atTop (𝓝 1)} = 0 := by
  let S : ℕ → Set Θ := fun k ↦ {θ | |baseSignedRatio Y j θ / P.len j - 1| ≤ 1 / ((k : ℝ) + 1)}
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦
    (continuous_abs.measurable.comp
      (((measurable_baseSignedRatio j
        (IsStatSelfAffineProcess.measurable (μ := μ) [])).div_const (P.len j)).sub_const 1))
      measurableSet_Iic
  have hS_anti : Antitone S := fun a b hab _ hθ ↦
    hθ.trans (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (a : ℝ) + 1)
      (add_le_add_left (Nat.cast_le.mpr hab) 1))
  have hS_inter : (⋂ k : ℕ, S k) = {θ | baseSignedRatio Y j θ = P.len j} := by
    ext θ; simp only [S, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h k ↦ by
      rw [h, div_self (P.len_ne_zero j), sub_self, abs_zero]; positivity⟩
    have h0 : |baseSignedRatio Y j θ / P.len j - 1| ≤ 0 :=
      le_of_forall_pos_lt_add fun ε hε ↦ by
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        exact (h k).trans_lt (by simpa using hk)
    exact (div_eq_one_iff_eq (P.len_ne_zero j)).mp (sub_eq_zero.mp (abs_nonpos_iff.mp h0))
  have hlim_S : Tendsto (fun k : ℕ ↦ μ (S k)) atTop
      (𝓝 (μ {θ | baseSignedRatio Y j θ = P.len j})) := by
    rw [← hS_inter]
    exact tendsto_measure_iInter_atTop (fun k ↦ (hS_meas k).nullMeasurableSet) hS_anti
      ⟨0, measure_ne_top μ _⟩
  obtain ⟨k, hk⟩ := (hlim_S.eventually (Iio_mem_nhds hj)).exists
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let p : ℝ≥0∞ := μ (S k)
  let X : ℕ → Θ → ℝ := fun n θ ↦ stepSignedRatio Y (infPrefix ω n) j θ / P.len j
  have hinj : Function.Injective (infPrefix ω) := fun a b hab ↦ by
    simpa [length_infPrefix] using congrArg List.length hab
  have hind : iIndepFun X μ :=
    (iIndepFun_stepSignedRatio (Y := Y) (μ := μ) (infPrefix ω) hinj (fun _ ↦ j)).comp
      (fun _ x ↦ x / P.len j) fun _ ↦ measurable_id.div_const (P.len j)
  let B : Set ℝ := Icc (1 - ε) (1 + ε)
  have hX_prob : ∀ n : ℕ, μ (X n ⁻¹' B) = p := fun n ↦ by
    have hid : IdentDistrib (X n) (fun θ ↦ baseSignedRatio Y j θ / P.len j) μ μ :=
      (identDistrib_stepSignedRatio (infPrefix ω n) j).comp (measurable_id.div_const (P.len j))
    rw [hid.measure_mem_eq measurableSet_Icc]
    congr 1; ext θ; simp only [S, ε, mem_ofPred_eq, mem_preimage, mem_Icc, abs_sub_le_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hE_sub : {θ | Tendsto (fun n : ℕ ↦ X n θ) atTop (𝓝 1)} ⊆
      ⋃ N : ℕ, ⋂ n ∈ {n : ℕ | N ≤ n}, X n ⁻¹' B := fun θ hθ ↦ by
    have hB_nhds : B ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hθ.eventually hB_nhds)
    exact mem_iUnion.mpr ⟨N, mem_iInter.mpr fun n ↦ mem_iInter.mpr fun hn ↦ hN n hn⟩
  refine measure_mono_null hE_sub (measure_iUnion_null fun N ↦ ?_)
  refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hk)
    (Eventually.of_forall fun K ↦ ?_)) bot_le
  let sK : Finset ℕ := Finset.Ico N (N + K)
  have hsub_sK : (⋂ n ∈ {n : ℕ | N ≤ n}, X n ⁻¹' B) ⊆ ⋂ n ∈ sK, X n ⁻¹' B := fun θ hθ ↦ by
    simp only [mem_iInter, mem_preimage, sK, Finset.mem_Ico] at hθ ⊢
    exact fun n hn ↦ hθ n hn.1
  calc μ (⋂ n ∈ {n : ℕ | N ≤ n}, X n ⁻¹' B)
      ≤ μ (⋂ n ∈ sK, X n ⁻¹' B) := measure_mono hsub_sK
    _ = ∏ n ∈ sK, μ (X n ⁻¹' B) :=
        hind.measure_inter_preimage_eq_mul sK (sets := fun _ ↦ B) fun _ _ ↦ measurableSet_Icc
    _ = ∏ _n ∈ sK, p := Finset.prod_congr rfl fun n _ ↦ hX_prob n
    _ = p ^ K := by simp [sK]

/-- Under `∃ j, μ {θ | baseSignedRatio Y j θ = P.len j} < 1`, at every fixed `x ∈ [0, 1]`,
almost surely any derivative of `statSelfAffineFun P Y θ` within `[0, 1]` at `x` vanishes. -/
theorem ae_derivWithin_eq_zero_of_exists_baseSignedRatio_ne_len (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y]
    (h : ∃ j : Fin m, μ {θ | baseSignedRatio Y j θ = P.len j} < 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ θ ∂μ, DifferentiableWithinAt ℝ (statSelfAffineFun P Y θ) (Icc 0 1) x →
      derivWithin (statSelfAffineFun P Y θ) (Icc 0 1) x = 0 := by
  obtain ⟨j, hj⟩ := h
  have hnull : ∀ᵐ θ ∂μ,
      ¬ Tendsto (fun n : ℕ ↦ stepSignedRatio Y (infPrefix (P.digitCode x) n) j θ / P.len j)
        atTop (𝓝 1) := by
    rw [ae_iff]; simpa using measure_tendsto_stepSignedRatio_div_len_eq_zero P j hj (P.digitCode x)
  filter_upwards [ae_goodRealization (μ := μ) (Y := Y) P, hnull] with θ hθ hnt hdiff
  by_contra hc0
  exact hnt (tendsto_stepSignedRatio_div_len_of_hasDerivWithinAt_ne_zero P hθ hx
    hdiff.hasDerivWithinAt hc0 j)

/-- Under `∃ j, μ {θ | baseSignedRatio Y j θ = P.len j} < 1`, at every fixed `x : ℝ`, almost
surely any two-sided derivative of `statSelfAffineFun P Y θ` at `x` vanishes. -/
theorem ae_deriv_eq_zero_of_exists_baseSignedRatio_ne_len (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y]
    (h : ∃ j : Fin m, μ {θ | baseSignedRatio Y j θ = P.len j} < 1) (x : ℝ) :
    ∀ᵐ θ ∂μ, DifferentiableAt ℝ (statSelfAffineFun P Y θ) x →
      deriv (statSelfAffineFun P Y θ) x = 0 := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · filter_upwards [ae_derivWithin_eq_zero_of_exists_baseSignedRatio_ne_len P h hx] with θ hθ hdiff
    have heq_deriv : derivWithin (statSelfAffineFun P Y θ) (Icc 0 1) x =
        deriv (statSelfAffineFun P Y θ) x :=
      (hdiff.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc_zero_one x hx)
    exact heq_deriv ▸ hθ hdiff.differentiableWithinAt
  · refine ae_of_all μ fun θ _ ↦ ?_
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx0 | hx1
    · have hev : statSelfAffineFun P Y θ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset (Iio_mem_nhds hx0) fun _ hy ↦ statSelfAffineFun_of_nonpos P Y θ hy.le
      rw [hev.deriv_eq, deriv_const]
    · have hev : statSelfAffineFun P Y θ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.mem_of_superset (Ioi_mem_nhds hx1) fun _ hy ↦ statSelfAffineFun_of_one_le P Y θ hy.le
      rw [hev.deriv_eq, deriv_const]

/-- If `μ {θ | Y [] θ i = P.pts (i + 1)} < 1` for at least one interior index
`i : Fin (m - 1)`, then at every `x ∈ [0, 1]`, almost surely any derivative within `[0, 1]` at `x`
vanishes. -/
theorem ae_derivWithin_eq_zero_of_exists_coord_ne_pts (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y]
    (h : ∃ i : Fin (m - 1), μ {θ | Y [] θ i = P.pts ⟨i.1 + 1, by omega⟩} < 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ θ ∂μ, DifferentiableWithinAt ℝ (statSelfAffineFun P Y θ) (Icc 0 1) x →
      derivWithin (statSelfAffineFun P Y θ) (Icc 0 1) x = 0 := by
  have hex : ∃ j : Fin m, μ {θ | baseSignedRatio Y j θ = P.len j} < 1 := by
    by_contra! hge
    have hall_ae : ∀ j : Fin m, ∀ᵐ θ ∂μ, baseSignedRatio Y j θ = P.len j := fun j ↦ by
      have hm1 : μ {θ | baseSignedRatio Y j θ = P.len j} = 1 := le_antisymm prob_le_one (hge j)
      have hmset : MeasurableSet {θ | baseSignedRatio Y j θ = P.len j} :=
        (measurable_baseSignedRatio j (IsStatSelfAffineProcess.measurable (μ := μ) []))
          (measurableSet_singleton (P.len j))
      rw [ae_iff, show {θ | ¬ baseSignedRatio Y j θ = P.len j} =
        {θ | baseSignedRatio Y j θ = P.len j}ᶜ from rfl,
        measure_compl hmset (measure_ne_top μ _), measure_univ, hm1, tsub_self]
    obtain ⟨i, hi⟩ := h
    have hi_ae : ∀ᵐ θ ∂μ, Y [] θ i = P.pts ⟨i.1 + 1, by omega⟩ := by
      filter_upwards [ae_all_iff.mpr hall_ae] with θ hθ
      have htel : ∀ k : ℕ, (hk : k ≤ m) →
          extCoord Y [] θ ⟨k, Nat.lt_succ_of_le hk⟩ = P.pts ⟨k, Nat.lt_succ_of_le hk⟩ := by
        intro k; induction k with
        | zero => intro _; simp [P.pts_zero]
        | succ k ih =>
          intro hk
          have hkm : k < m := Nat.lt_of_succ_le hk
          have hstep := hθ ⟨k, hkm⟩
          have hcast : (⟨k, hkm⟩ : Fin m).castSucc = ⟨k, Nat.lt_succ_of_le hkm.le⟩ := by ext; rfl
          have hsucc : (⟨k, hkm⟩ : Fin m).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := by ext; rfl
          rw [baseSignedRatio_def, stepSignedRatio_def, hcast, hsucc, ih hkm.le,
            P.len_def, hcast, hsucc] at hstep
          linarith
      have hext := htel (i.1 + 1) (by omega)
      rwa [extCoord_succ_of_lt] at hext
    have hmset : MeasurableSet {θ | Y [] θ i = P.pts ⟨i.1 + 1, by omega⟩} :=
      ((measurable_pi_apply i).comp (IsStatSelfAffineProcess.measurable (μ := μ) []))
        (measurableSet_singleton _)
    have hcompl : μ {θ | Y [] θ i = P.pts ⟨i.1 + 1, by omega⟩}ᶜ = 0 := ae_iff.mp hi_ae
    have hadd := measure_add_measure_compl (μ := μ) hmset
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hi.ne hadd
  exact ae_derivWithin_eq_zero_of_exists_baseSignedRatio_ne_len P hex hx

/-- At every fixed $x \in [0, 1]$, almost surely any derivative of `statSelfAffineFun P Y θ` within
$[0, 1]$ at $x$ vanishes. -/
theorem ae_derivWithin_eq_zero_of_differentiableWithinAt (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y] {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ θ ∂μ, DifferentiableWithinAt ℝ (statSelfAffineFun P Y θ) (Icc 0 1) x →
      derivWithin (statSelfAffineFun P Y θ) (Icc 0 1) x = 0 :=
  have hne : (⟨1, P.one_lt⟩ : Fin m).1 ≠ 0 := by simp
  ae_derivWithin_eq_zero_of_exists_baseSignedRatio_ne_len P
    ⟨⟨1, P.one_lt⟩, IsStatSelfAffine.prob_signedRatio_eq_len_lt_one ⟨1, P.one_lt⟩ hne⟩ hx

/-- At every fixed $x \in \mathbb{R}$, almost surely any two-sided derivative of
`statSelfAffineFun P Y θ` at $x$ vanishes. -/
theorem ae_deriv_eq_zero_of_differentiableAt (P : UnitPartition m)
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y] (x : ℝ) :
    ∀ᵐ θ ∂μ, DifferentiableAt ℝ (statSelfAffineFun P Y θ) x →
      deriv (statSelfAffineFun P Y θ) x = 0 :=
  have hne : (⟨1, P.one_lt⟩ : Fin m).1 ≠ 0 := by simp
  ae_deriv_eq_zero_of_exists_baseSignedRatio_ne_len P
    ⟨⟨1, P.one_lt⟩, IsStatSelfAffine.prob_signedRatio_eq_len_lt_one ⟨1, P.one_lt⟩ hne⟩ x

end VanishingDerivative

/-! ### Extended-real Lyapunov exponent $\varphi$ and Bochner-integral bridges -/

section LyapunovExp

variable {m : ℕ} {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
  {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}

/-- Extended-real expected logarithm $\mathbb{E}[\log a_i] \in [-\infty, 0]$ of the $i$-th
vertical base ratio, guarded against $a_i = 0$ by sending $a_i \le 0$ to $\infty$ inside
$-\int^\oplus$. -/
noncomputable def expectedLogBaseRatio (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (i : Fin m) : EReal :=
  -((∫⁻ θ, if baseRatio Y i θ ≤ 0 then ⊤
    else ENNReal.ofReal (-Real.log (baseRatio Y i θ)) ∂μ).toEReal)

theorem expectedLogBaseRatio_def (μ : Measure Θ) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) :
    expectedLogBaseRatio μ Y i =
      -((∫⁻ θ, if baseRatio Y i θ ≤ 0 then ⊤
        else ENNReal.ofReal (-Real.log (baseRatio Y i θ)) ∂μ).toEReal) := rfl

/-- Extended-real Lyapunov exponent
$\varphi := \sum_{i=0}^{m-1} l_i (\mathbb{E}[\log a_i] - \log l_i) \in \overline{\mathbb{R}}$. -/
noncomputable def lyapunovExp (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) : EReal :=
  ∑ i : Fin m, (P.len i : EReal) * (expectedLogBaseRatio μ Y i - (Real.log (P.len i) : EReal))

theorem lyapunovExp_def (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) :
    lyapunovExp P μ Y =
      ∑ i : Fin m,
        (P.len i : EReal) * (expectedLogBaseRatio μ Y i - (Real.log (P.len i) : EReal)) := rfl

private lemma measurable_negLogBaseRatio [IsStatSelfAffineProcess μ Y] (i : Fin m) :
    Measurable fun θ ↦
      if baseRatio Y i θ ≤ 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (-Real.log (baseRatio Y i θ)) :=
  Measurable.ite
    ((measurable_baseRatio i (IsStatSelfAffineProcess.measurable (μ := μ) [])) measurableSet_Iic)
    measurable_const
    ((measurable_baseRatio i
      (IsStatSelfAffineProcess.measurable (μ := μ) [])).log.neg.ennreal_ofReal)

/-- Every expected log base ratio lies in $[-\infty, 0]$. -/
theorem expectedLogBaseRatio_nonpos {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    (i : Fin m) :
    expectedLogBaseRatio μ Y i ≤ 0 := by
  rw [expectedLogBaseRatio_def, EReal.neg_le_zero]
  exact EReal.coe_ennreal_nonneg _

/-- `expectedLogBaseRatio μ Y i` never equals $+\infty$. -/
theorem expectedLogBaseRatio_ne_top (μ : Measure Θ) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) : expectedLogBaseRatio μ Y i ≠ ⊤ := by
  rw [expectedLogBaseRatio_def, ne_eq, EReal.neg_eq_top_iff]
  exact EReal.coe_ennreal_ne_bot _

/-- Bridge from `expectedLogBaseRatio` to the Bochner integral when $a_i > 0$ a.s. and
$\log a_i \in L^1(\mu)$. -/
theorem expectedLogBaseRatio_eq_integral [IsStatSelfAffineProcess μ Y] {i : Fin m}
    (hpos : ∀ᵐ θ ∂μ, 0 < baseRatio Y i θ)
    (hint : Integrable (fun θ ↦ Real.log (baseRatio Y i θ)) μ) :
    expectedLogBaseRatio μ Y i = ((∫ θ, Real.log (baseRatio Y i θ) ∂μ : ℝ) : EReal) := by
  have hae_nonneg : 0 ≤ᵐ[μ] fun θ ↦ -Real.log (baseRatio Y i θ) := by
    filter_upwards [hpos] with θ hθ
    exact neg_nonneg.mpr (Real.log_nonpos hθ.le
      (baseRatio_le_one Y i θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) [] θ)))
  have hae_eq : (fun θ ↦
      if baseRatio Y i θ ≤ 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (-Real.log (baseRatio Y i θ))) =ᵐ[μ]
      fun θ ↦ ENNReal.ofReal (-Real.log (baseRatio Y i θ)) := by
    filter_upwards [hpos] with θ hθ using by simp [not_le.mpr hθ]
  have hlint : ∫⁻ θ, ENNReal.ofReal (-Real.log (baseRatio Y i θ)) ∂μ =
      ENNReal.ofReal (∫ θ, -Real.log (baseRatio Y i θ) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hint.neg hae_nonneg).symm
  rw [expectedLogBaseRatio_def, lintegral_congr_ae hae_eq, hlint, integral_neg]
  have hneg_nn : 0 ≤ -∫ θ, Real.log (baseRatio Y i θ) ∂μ :=
    integral_neg (fun θ ↦ Real.log (baseRatio Y i θ)) ▸ integral_nonneg_of_ae hae_nonneg
  rw [EReal.coe_ennreal_ofReal, max_eq_left hneg_nn, EReal.coe_neg, neg_neg]

private lemma coe_ereal_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, EReal.coe_add, ih]

/-- Bridge from `lyapunovExp` to the real finite sum when all $\log a_i$ are a.e. finite and
integrable. -/
theorem lyapunovExp_eq_coe_sum (P : UnitPartition m) [IsStatSelfAffineProcess μ Y]
    (h : ∀ i : Fin m, (∀ᵐ θ ∂μ, 0 < baseRatio Y i θ) ∧
      Integrable (fun θ ↦ Real.log (baseRatio Y i θ)) μ) :
    lyapunovExp P μ Y =
      ((∑ i : Fin m, P.len i * ((∫ θ, Real.log (baseRatio Y i θ) ∂μ) - Real.log (P.len i)) :
        ℝ) : EReal) := by
  rw [lyapunovExp_def, coe_ereal_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [expectedLogBaseRatio_eq_integral (h i).1 (h i).2, ← EReal.coe_sub, ← EReal.coe_mul]

/-- When `0 ≤ lyapunovExp P μ Y`, every base ratio $a_i$ is almost surely strictly positive and
$\log a_i$ is $\mu$-integrable. -/
theorem integrable_log_baseRatio_of_lyapunovExp_nonneg (P : UnitPartition m)
    [IsStatSelfAffineProcess μ Y]
    (hφ : 0 ≤ lyapunovExp P μ Y) (i : Fin m) :
    (∀ᵐ θ ∂μ, 0 < baseRatio Y i θ) ∧ Integrable (fun θ ↦ Real.log (baseRatio Y i θ)) μ := by
  have hne_bot : expectedLogBaseRatio μ Y i ≠ ⊥ := by
    intro hbot
    have hterm_bot : (P.len i : EReal) *
        (expectedLogBaseRatio μ Y i - (Real.log (P.len i) : EReal)) = ⊥ := by
      rw [hbot, EReal.bot_sub, EReal.coe_mul_bot_of_pos (P.len_pos i)]
    have hsum_bot : lyapunovExp P μ Y = ⊥ := by
      rw [lyapunovExp_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hterm_bot,
        EReal.bot_add]
    exact not_le_of_gt (EReal.bot_lt_coe (0 : ℝ)) (hsum_bot ▸ hφ)
  rw [expectedLogBaseRatio_def, ne_eq, EReal.neg_eq_bot_iff,
    EReal.coe_ennreal_eq_top_iff] at hne_bot
  have hpos : ∀ᵐ θ ∂μ, 0 < baseRatio Y i θ := by
    filter_upwards [ae_lt_top (measurable_negLogBaseRatio (μ := μ) i) hne_bot] with θ hθ
    by_contra! hle; simp [hle] at hθ
  have hmeas_log : AEStronglyMeasurable (fun θ ↦ -Real.log (baseRatio Y i θ)) μ :=
    ((measurable_baseRatio i
      (IsStatSelfAffineProcess.measurable (μ := μ) [])).log.neg).aestronglyMeasurable
  have hae_nn : 0 ≤ᵐ[μ] fun θ ↦ -Real.log (baseRatio Y i θ) := by
    filter_upwards [hpos] with θ hθ using neg_nonneg.mpr (Real.log_nonpos hθ.le
      (baseRatio_le_one Y i θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) [] θ)))
  have hlint_eq : ∫⁻ θ, ENNReal.ofReal (-Real.log (baseRatio Y i θ)) ∂μ =
      ∫⁻ θ, if baseRatio Y i θ ≤ 0 then (⊤ : ℝ≥0∞)
        else ENNReal.ofReal (-Real.log (baseRatio Y i θ)) ∂μ :=
    lintegral_congr_ae (hpos.mono fun _ hθ ↦ by simp [not_le.mpr hθ])
  have hint_neg : Integrable (fun θ ↦ -Real.log (baseRatio Y i θ)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas_log hae_nn).mp (hlint_eq ▸ hne_bot)
  exact ⟨hpos, by simpa using hint_neg.neg⟩

/-- Coerced Bochner-integral formula for `lyapunovExp P μ Y` whenever `0 ≤ lyapunovExp P μ Y`. -/
theorem lyapunovExp_eq_coe_sum_of_nonneg (P : UnitPartition m)
    [IsStatSelfAffineProcess μ Y] (hφ : 0 ≤ lyapunovExp P μ Y) :
    lyapunovExp P μ Y =
      ((∑ i : Fin m, P.len i * ((∫ θ, Real.log (baseRatio Y i θ) ∂μ) - Real.log (P.len i)) :
        ℝ) : EReal) :=
  lyapunovExp_eq_coe_sum P fun i ↦ integrable_log_baseRatio_of_lyapunovExp_nonneg P hφ i

end LyapunovExp

end Papers.arxiv_2208_00035
