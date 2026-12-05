module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Hutter, Thomas Allard, Helmut
   Bölcskei, "Metric entropy of causal, discrete-time LTI systems", arXiv:2211.15466,
   https://arxiv.org/abs/2211.15466. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2211_15466.HardyZTransform

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Metric Space of Causal LTI Systems, Exponential Decay Class $\mathcal{C}(a, b)$,
  and Metric Entropy

This module formalizes the metric space of causal discrete-time LTI systems with
$\mathcal{H}^\infty$ transfer functions (`Definition 2.2`), the exponential-decay system class
$\mathcal{C}(a, b)$ (`\eqref{eq:setC}`), and metric entropy / covering-packing inequalities
Clemens Hutter, Thomas Allard, and Helmut Bölcskei,
*Metric entropy of causal, discrete-time LTI systems* (`arXiv:2211.15466`).

## Main declarations

* `Papers.«arxiv-2211.15466».CausalLTISystem`: causal discrete-time LTI systems with real
  bounded impulse response $k \in \ell_\infty(\mathbb{N}; \mathbb{R})$ and transfer function
  $K \in \mathcal{H}^\infty$, equipped with the $\mathcal{H}^\infty$ metric
  $\rho(\mathcal{L}, \mathcal{L}') = \|K - K'\|_{\mathcal{H}^\infty}$.
* `Papers.«arxiv-2211.15466».CausalLTISystem.dist_le_tsum_abs`,
  `Papers.«arxiv-2211.15466».CausalLTISystem.edist_le_tsum_abs`: $\ell^1$ upper bounds on
  $\rho(\mathcal{L}, \mathcal{L}')$ in $\mathbb{R}$ and unconditionally in $[0, \infty]$
  (`Lemma 3.2`, `\label{lem:hard_diff_l1_bound}`).
* `Papers.«arxiv-2211.15466».ltiDecayClass`: the class $\mathcal{C}(a, b)$ of causal LTI
  systems satisfying $|k_{\mathcal{L}}[t]| \le a e^{-bt}$ for all $t \in \mathbb{N}$.
* `Papers.«arxiv-2211.15466».expDecaySystem`: non-degenerate intended-domain witness
  $k[t] = a e^{-bt}$ in $\mathcal{C}(a, b)$ for $a, b > 0$.
* `Papers.«arxiv-2211.15466».isCompact_ltiDecayClass`: compactness of $\mathcal{C}(a, b)$ in the
  $\mathcal{H}^\infty$ metric for $a \ge 0$ and $b > 0$.
* `Papers.«arxiv-2211.15466».metricEntropy`, `Papers.«arxiv-2211.15466».metricEntropyReal`:
  base-2 metric entropy $\mathcal{E}(\epsilon; \mathcal{C}, \rho) =
  \log_2 N(\epsilon; \mathcal{C}, \rho)$.
* `Papers.«arxiv-2211.15466».packingNumber_two_mul_le_coveringNumber`,
  `Papers.«arxiv-2211.15466».coveringNumber_le_packingNumber`,
  `Papers.«arxiv-2211.15466».metricEntropy_sandwiched_of_packing_covering`: covering-packing
  sandwich $M(2\epsilon; \mathcal{C}, \rho) \le N(\epsilon; \mathcal{C}, \rho) \le
  M(\epsilon; \mathcal{C}, \rho)$ and its logarithmic entropy form.

## Source correspondence

* `main.tex` (`arXiv:2211.15466`):
  - `\label{def:metric}`: `CausalLTISystem`, `CausalLTISystem.instMetricSpace`.
  - `\label{lem:hard_diff_l1_bound}`: `CausalLTISystem.dist_le_tsum_abs`,
    `CausalLTISystem.edist_le_tsum_abs`.
  - `\eqref{eq:setC}`: `ltiDecayClass`, `isCompact_ltiDecayClass`.
  - `\label{def:metric_entropy}`, Definition A.2: `metricEntropy`, `metricEntropyReal`,
    `Metric.coveringNumber`, `Metric.packingNumber`.
  - `\label{lem:covering-packing}`: `packingNumber_two_mul_le_coveringNumber`,
    `coveringNumber_le_packingNumber`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_15466

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Metric Space of Causal LTI Systems (`\label{def:metric}`) -/

section CausalLTISystem

/-- A causal discrete-time LTI system with bounded real impulse response
$k \in \ell_\infty(\mathbb{N}; \mathbb{R})$ whose one-sided $\mathcal{Z}$-transform belongs to
$\mathcal{H}^\infty$. -/
@[ext]
structure CausalLTISystem where
  /-- Causal impulse response sequence $k[t]$ for $t \in \mathbb{N}$. -/
  impulse : lp (fun _ : ℕ ↦ ℝ) ⊤
  /-- The system transfer function $K(z) = \sum_{t=0}^\infty k[t] z^t$ lies in
  $\mathcal{H}^\infty$. -/
  isInHardyInfty : IsInHardyInfty (zTransform fun t ↦ (impulse t : ℂ))

/-- One-sided $\mathcal{Z}$-transform transfer function $K(z)$ of a causal LTI system. -/
def CausalLTISystem.transfer (L : CausalLTISystem) (z : ℂ) : ℂ :=
  zTransform (fun t ↦ (L.impulse t : ℂ)) z

/-- Explicit formula for `CausalLTISystem.transfer`. -/
lemma CausalLTISystem.transfer_def (L : CausalLTISystem) (z : ℂ) :
    L.transfer z = zTransform (fun t ↦ (L.impulse t : ℂ)) z :=
  rfl

/-- Input-output convolution action $(\mathcal{L} x)[t] = (k_{\mathcal{L}} * x)[t]$
(`\eqref{eq:sys_is_conv}`). -/
def CausalLTISystem.apply (L : CausalLTISystem) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  causalConvReal L.impulse x t

/-- Explicit formula for `CausalLTISystem.apply`. -/
lemma CausalLTISystem.apply_def (L : CausalLTISystem) (x : ℕ → ℝ) (t : ℕ) :
    L.apply x t = causalConvReal L.impulse x t :=
  rfl

lemma CausalLTISystem.impulse_complex_memℓp_infty (L : CausalLTISystem) :
    Memℓp (fun t ↦ (L.impulse t : ℂ)) ⊤ := by
  obtain ⟨C, hC⟩ := memℓp_infty_iff.mp L.impulse.2
  refine memℓp_infty ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  simpa using hC ⟨t, rfl⟩

instance : Zero CausalLTISystem where
  zero := ⟨0, by
    convert isInHardyInfty_zero using 1
    ext z
    simp [zTransform_def]⟩

@[simp, grind =]
lemma CausalLTISystem.impulse_zero (t : ℕ) : (0 : CausalLTISystem).impulse t = 0 :=
  rfl

@[simp, grind =]
lemma CausalLTISystem.transfer_zero (z : ℂ) : (0 : CausalLTISystem).transfer z = 0 := by
  simp [CausalLTISystem.transfer_def, zTransform_def]

/-- Metric space structure $\rho(\mathcal{L}, \mathcal{L}') = \|K - K'\|_{\mathcal{H}^\infty}$ on
causal LTI systems with $\mathcal{H}^\infty$ transfer functions (`Definition 2.2`). -/
instance : MetricSpace CausalLTISystem where
  dist L L' := hardyInftyNorm (L.transfer - L'.transfer)
  dist_self L := by
    rw [sub_self, hardyInftyNorm_zero]
  dist_comm L L' := by
    simp only [hardyInftyNorm_def]
    congr 1
    ext y
    simp only [Set.mem_image]
    refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
    simp [Pi.sub_apply, norm_sub_rev]
  dist_triangle L₁ L₂ L₃ := by
    refine hardyInftyNorm_le fun z hz ↦ ?_
    simp only [Pi.sub_apply]
    calc ‖L₁.transfer z - L₃.transfer z‖
        ≤ ‖L₁.transfer z - L₂.transfer z‖ + ‖L₂.transfer z - L₃.transfer z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ hardyInftyNorm (L₁.transfer - L₂.transfer) +
            hardyInftyNorm (L₂.transfer - L₃.transfer) :=
          add_le_add
            (norm_apply_le_hardyInftyNorm (L₁.isInHardyInfty.sub L₂.isInHardyInfty) hz)
            (norm_apply_le_hardyInftyNorm (L₂.isInHardyInfty.sub L₃.isInHardyInfty) hz)
  eq_of_dist_eq_zero {L L'} hdist := by
    have hdiff := L.isInHardyInfty.sub L'.isInHardyInfty
    have heq_ball : EqOn (zTransform fun t ↦ (L.impulse t : ℂ))
        (zTransform fun t ↦ (L'.impulse t : ℂ)) (Metric.ball (0 : ℂ) 1) := by
      intro z hz
      have hle : ‖L.transfer z - L'.transfer z‖ ≤ 0 := by
        rw [← hdist]
        exact norm_apply_le_hardyInftyNorm hdiff hz
      have h0 : L.transfer z - L'.transfer z = 0 :=
        norm_le_zero_iff.mp hle
      exact sub_eq_zero.mp h0
    have hcoeff := eq_of_zTransform_eqOn_ball L.impulse_complex_memℓp_infty
      L'.impulse_complex_memℓp_infty heq_ball
    ext t
    exact ofReal_injective (congrFun hcoeff t)

/-- Explicit formula for the distance $\rho(\mathcal{L}, \mathcal{L}')$ (`Definition 2.2`). -/
theorem CausalLTISystem.dist_eq_hardyInftyNorm (L L' : CausalLTISystem) :
    dist L L' = hardyInftyNorm (L.transfer - L'.transfer) :=
  rfl

/-- $\ell^1$ upper bound on the system distance (`\label{lem:hard_diff_l1_bound}`). -/
theorem CausalLTISystem.dist_le_tsum_abs (L L' : CausalLTISystem)
    (hl1 : Summable fun t : ℕ ↦ |L.impulse t - L'.impulse t|) :
    dist L L' ≤ ∑' t : ℕ, |L.impulse t - L'.impulse t| := by
  have hl1' : Summable fun t : ℕ ↦ ‖(L.impulse t : ℂ) - (L'.impulse t : ℂ)‖ := by
    refine hl1.congr fun t ↦ ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hardyInftyNorm_sub_le_tsum_norm L.impulse_complex_memℓp_infty
    L'.impulse_complex_memℓp_infty hl1'
  rw [CausalLTISystem.dist_eq_hardyInftyNorm]
  unfold CausalLTISystem.transfer
  refine h1.trans_eq (tsum_congr fun t ↦ ?_)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- Unconditional $\mathbb{R}_{\ge 0}^\infty$ form of Lemma 3.2 (`\label{lem:hard_diff_l1_bound}`):
$\rho(\mathcal{L}, \mathcal{L}') \le \sum_{t=0}^\infty |k_{\mathcal{L}}[t] - k_{\mathcal{L}'}[t]|$
in $[0, \infty]$ without assuming $\ell^1$-summability. -/
theorem CausalLTISystem.edist_le_tsum_abs (L L' : CausalLTISystem) :
    edist L L' ≤ ∑' t : ℕ, ENNReal.ofReal |L.impulse t - L'.impulse t| := by
  by_cases hl1 : Summable fun t : ℕ ↦ |L.impulse t - L'.impulse t|
  · rw [edist_dist, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hl1]
    exact ENNReal.ofReal_le_ofReal (L.dist_le_tsum_abs L' hl1)
  · have htop : (∑' t : ℕ, ENNReal.ofReal |L.impulse t - L'.impulse t|) = ⊤ := by
      by_contra hne
      have hs := ENNReal.summable_toReal hne
      exact hl1 (hs.congr fun t ↦ ENNReal.toReal_ofReal (abs_nonneg _))
    rw [htop]
    exact le_top

/-- Construct a `CausalLTISystem` from any real sequence $k : \mathbb{N} \to \mathbb{R}$
with $\sum_{t=0}^\infty |k[t]| < \infty$. -/
def CausalLTISystem.ofSummableAbs (k : ℕ → ℝ) (hl1 : Summable fun t : ℕ ↦ |k t|) :
    CausalLTISystem where
  impulse := ⟨k, by
    refine memℓp_infty ⟨∑' t : ℕ, |k t|, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs]
    exact hl1.le_tsum t fun _ _ ↦ abs_nonneg _⟩
  isInHardyInfty := by
    have hk_inf : Memℓp (fun t : ℕ ↦ (k t : ℂ)) ⊤ := by
      refine memℓp_infty ⟨∑' t : ℕ, |k t|, ?_⟩
      rintro _ ⟨t, rfl⟩
      dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hl1.le_tsum t fun _ _ ↦ abs_nonneg _
    refine ⟨⟨fun t ↦ (k t : ℂ), hk_inf, fun _ _ ↦ rfl⟩, ⟨∑' t : ℕ, |k t|, ?_⟩⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [mem_ball_zero_iff] at hz
    have hsw := summable_norm_mul_pow_of_memℓp_infty hk_inf (mem_ball_zero_iff.mpr hz)
    calc ‖zTransform (fun t ↦ (k t : ℂ)) z‖
        ≤ ∑' t : ℕ, ‖(k t : ℂ) * z ^ t‖ := norm_tsum_le_tsum_norm hsw
      _ ≤ ∑' t : ℕ, |k t| := by
          refine Summable.tsum_le_tsum (fun t ↦ ?_) hsw hl1
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (pow_le_one₀ (norm_nonneg z) hz.le)

@[simp, grind =]
lemma CausalLTISystem.impulse_ofSummableAbs (k : ℕ → ℝ) (hl1 : Summable fun t : ℕ ↦ |k t|) (t : ℕ) :
    (CausalLTISystem.ofSummableAbs k hl1).impulse t = k t :=
  rfl

end CausalLTISystem

/-! ### Exponential-Decay LTI System Class $\mathcal{C}(a, b)$ (`\eqref{eq:setC}`) -/

section DecayClass

/-- The class $\mathcal{C}(a, b)$ of causal discrete-time LTI systems whose impulse responses
satisfy $|k_{\mathcal{L}}[t]| \le a e^{-b t}$ for all $t \in \mathbb{N}$ (`\eqref{eq:setC}`). -/
def ltiDecayClass (a b : ℝ) : Set CausalLTISystem :=
  { L | ∀ t : ℕ, |L.impulse t| ≤ a * Real.exp (-b * t) }

/-- Membership characterization for `ltiDecayClass`. -/
@[simp, grind =]
lemma mem_ltiDecayClass_iff {a b : ℝ} {L : CausalLTISystem} :
    L ∈ ltiDecayClass a b ↔ ∀ t : ℕ, |L.impulse t| ≤ a * Real.exp (-b * t) :=
  Iff.rfl

/-- The zero LTI system belongs to $\mathcal{C}(a, b)$ whenever $a \ge 0$. -/
lemma zero_mem_ltiDecayClass {a b : ℝ} (ha : 0 ≤ a) :
    (0 : CausalLTISystem) ∈ ltiDecayClass a b := by
  intro t
  simp only [CausalLTISystem.impulse_zero, abs_zero]
  positivity

/-- Summability of the exponential envelope $t \mapsto a e^{-bt}$ for $b > 0$. -/
lemma summable_exp_neg_mul (a b : ℝ) (hb : 0 < b) :
    Summable fun t : ℕ ↦ a * Real.exp (-b * t) := by
  have hlt : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
  have hgeom := (summable_geometric_of_lt_one (Real.exp_nonneg _) hlt).mul_left a
  refine hgeom.congr fun t ↦ ?_
  rw [← Real.exp_nat_mul]
  ring_nf

/-- Non-degenerate intended-domain witness $k[t] = a e^{-bt}$ in $\mathcal{C}(a, b)$
for $a, b > 0$. -/
def expDecaySystem (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : CausalLTISystem :=
  CausalLTISystem.ofSummableAbs (fun t : ℕ ↦ a * Real.exp (-b * t)) (by
    refine (summable_exp_neg_mul a b hb).congr fun t ↦ ?_
    rw [abs_of_pos (by positivity)])

@[simp, grind =]
lemma expDecaySystem_impulse (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (t : ℕ) :
    (expDecaySystem a b ha hb).impulse t = a * Real.exp (-b * t) :=
  rfl

lemma expDecaySystem_mem_ltiDecayClass (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    expDecaySystem a b ha hb ∈ ltiDecayClass a b := by
  intro t
  dsimp [expDecaySystem]
  rw [abs_of_pos (by positivity)]

lemma expDecaySystem_ne_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    expDecaySystem a b ha hb ≠ 0 := by
  intro h0
  have h := congrArg (fun L : CausalLTISystem ↦ L.impulse 0) h0
  dsimp [expDecaySystem] at h
  simp [ha.ne'] at h

/-- Compactness of the exponential-decay LTI system class $\mathcal{C}(a, b)$ in the
$\mathcal{H}^\infty$ metric for $a \ge 0$ and $b > 0$ (verifying the compactness assumption of
Appendix A, Definitions A.1–A.2 and Lemma A.3). -/
theorem isCompact_ltiDecayClass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsCompact (ltiDecayClass a b) := by
  let S : Set (ℕ → ℝ) :=
    Set.pi Set.univ fun t : ℕ ↦ Set.Icc (-(a * Real.exp (-b * t))) (a * Real.exp (-b * t))
  have hS_compact : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
  have hk_abs : ∀ k : S, ∀ t : ℕ, |k.1 t| ≤ a * Real.exp (-b * t) := fun k t ↦
    abs_le.mpr (k.2 t trivial)
  have hk_sum : ∀ k : S, Summable fun t : ℕ ↦ |k.1 t| := fun k ↦
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hk_abs k) (summable_exp_neg_mul a b hb)
  let Φ : S → CausalLTISystem := fun k ↦ CausalLTISystem.ofSummableAbs k.1 (hk_sum k)
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff']
    intro ε hε
    let g : ℕ → ℝ := fun t ↦ 2 * (a * Real.exp (-b * t))
    have hg : Summable g := (summable_exp_neg_mul a b hb).mul_left 2
    have hg_nn : ∀ t : ℕ, 0 ≤ g t := fun t ↦
      mul_nonneg (by norm_num) (mul_nonneg ha (Real.exp_nonneg _))
    have htend : Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, g t) atTop (𝓝 (∑' t : ℕ, g t)) :=
      hg.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε / 2) (half_pos hε)
    have htail : (∑' t : ℕ, g (t + N)) < ε / 2 := by
      have hdist := hN N le_rfl
      rw [Real.dist_eq, abs_lt] at hdist
      have hsplit := hg.sum_add_tsum_nat_add N
      linarith
    let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hmem : ∀ᶠ y in 𝓝 x, ∀ t ∈ Finset.range N, |y.1 t - x.1 t| < δ := by
      rw [Filter.eventually_all_finset]
      intro t _
      have hct : Continuous (fun y : S ↦ y.1 t) :=
        (continuous_apply t).comp continuous_subtype_val
      have hball : ∀ᶠ y in 𝓝 x, dist (y.1 t) (x.1 t) < δ :=
        Metric.tendsto_nhds.mp (hct.continuousAt.tendsto) δ hδ
      filter_upwards [hball] with y hy
      rwa [Real.dist_eq] at hy
    filter_upwards [hmem] with y hy
    have hdiff_le : ∀ t : ℕ, |y.1 t - x.1 t| ≤ g t := fun t ↦
      calc |y.1 t - x.1 t|
          ≤ |y.1 t| + |x.1 t| := abs_sub _ _
        _ ≤ a * Real.exp (-b * t) + a * Real.exp (-b * t) := add_le_add (hk_abs y t) (hk_abs x t)
        _ = g t := by dsimp [g]; ring
    have hdiff_sum : Summable fun t : ℕ ↦ |(Φ y).impulse t - (Φ x).impulse t| :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdiff_le hg
    have hhead : (∑ t ∈ Finset.range N, |y.1 t - x.1 t|) < ε / 2 := by
      calc (∑ t ∈ Finset.range N, |y.1 t - x.1 t|)
          ≤ ∑ _t ∈ Finset.range N, δ :=
            Finset.sum_le_sum fun t ht ↦ (hy t ht).le
        _ = (N : ℝ) * δ := by simp
        _ < ((N : ℝ) + 1) * δ := by
            have : (N : ℝ) < (N : ℝ) + 1 := lt_add_one _
            exact mul_lt_mul_of_pos_right this hδ
        _ = ε / 2 := by
            dsimp [δ]
            have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hN1]
    have htail_y : (∑' t : ℕ, |y.1 (t + N) - x.1 (t + N)|) ≤ ∑' t : ℕ, g (t + N) := by
      have hdiff_shift : Summable fun t : ℕ ↦ |y.1 (t + N) - x.1 (t + N)| :=
        (summable_nat_add_iff N).mpr hdiff_sum
      have hg_shift : Summable fun t : ℕ ↦ g (t + N) := (summable_nat_add_iff N).mpr hg
      exact hdiff_shift.tsum_le_tsum (fun t ↦ hdiff_le (t + N)) hg_shift
    have hdist_le : dist (Φ y) (Φ x) ≤ ∑' t : ℕ, |y.1 t - x.1 t| :=
      (Φ y).dist_le_tsum_abs (Φ x) hdiff_sum
    have hsplit_y := hdiff_sum.sum_add_tsum_nat_add N
    simp only [Φ, CausalLTISystem.impulse_ofSummableAbs] at hsplit_y
    linarith
  have hrange : ltiDecayClass a b = Set.range Φ := by
    ext L
    constructor
    · intro hL
      refine ⟨⟨fun t ↦ L.impulse t, fun t _ ↦ abs_le.mp (hL t)⟩, ?_⟩
      ext t
      rfl
    · rintro ⟨k, rfl⟩ t
      exact hk_abs k t
  rw [hrange]
  exact isCompact_range hΦ_cont

end DecayClass

/-! ### Metric Entropy and Covering-Packing Inequalities (`Appendix A`) -/

section MetricEntropy

/-- Base-2 metric entropy $\mathcal{E}(\epsilon; \mathcal{C}, \rho) :=
\log_2 N(\epsilon; \mathcal{C}, \rho)$ (`Definition A.1`, `\label{def:metric_entropy}`). -/
def metricEntropy {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0) (C : Set X) : ℝ :=
  Real.logb 2 (Metric.coveringNumber ε C).toNat

/-- Metric entropy parameterized by a real radius $\epsilon \in \mathbb{R}$. -/
def metricEntropyReal {X : Type*} [PseudoEMetricSpace X] (ε : ℝ) (C : Set X) : ℝ :=
  metricEntropy (Real.toNNReal ε) C

/-- Explicit formula for `metricEntropy`. -/
lemma metricEntropy_def {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0) (C : Set X) :
    metricEntropy ε C = Real.logb 2 (Metric.coveringNumber ε C).toNat :=
  rfl

/-- Explicit formula for `metricEntropyReal`. -/
lemma metricEntropyReal_def {X : Type*} [PseudoEMetricSpace X] (ε : ℝ) (C : Set X) :
    metricEntropyReal ε C = metricEntropy (Real.toNNReal ε) C :=
  rfl

/-- **Lemma A.1** (`\label{lem:covering-packing}`, lower bound):
$M(2\epsilon; \mathcal{C}, \rho) \le N(\epsilon; \mathcal{C}, \rho)$. -/
theorem packingNumber_two_mul_le_coveringNumber {X : Type*} [PseudoEMetricSpace X]
    (ε : ℝ≥0) (C : Set X) :
    Metric.packingNumber (2 * ε) C ≤ Metric.coveringNumber ε C :=
  (Metric.packingNumber_two_mul_le_externalCoveringNumber ε C).trans
    (Metric.externalCoveringNumber_le_coveringNumber ε C)

/-- **Lemma A.1** (`\label{lem:covering-packing}`, upper bound):
$N(\epsilon; \mathcal{C}, \rho) \le M(\epsilon; \mathcal{C}, \rho)$. -/
theorem coveringNumber_le_packingNumber {X : Type*} [PseudoEMetricSpace X]
    (ε : ℝ≥0) (C : Set X) :
    Metric.coveringNumber ε C ≤ Metric.packingNumber ε C :=
  Metric.coveringNumber_le_packingNumber ε C

/-- Sandwiching the base-2 metric entropy between a finite $(2\epsilon)$-packing of size $M$
and a finite internal $\epsilon$-covering of size $N$. -/
theorem metricEntropy_sandwiched_of_packing_covering {X : Type*} [PseudoEMetricSpace X]
    {ε : ℝ≥0} {C P Cov : Set X} {M N : ℕ} (hM : 1 ≤ M)
    (hP_sub : P ⊆ C) (hP_sep : Metric.IsSeparated (2 * ε) P) (hP_card : P.encard = M)
    (hCov_sub : Cov ⊆ C) (hCov_cov : Metric.IsCover ε C Cov) (hCov_card : Cov.encard ≤ N) :
    Real.logb 2 M ≤ metricEntropy ε C ∧ metricEntropy ε C ≤ Real.logb 2 N := by
  have h1 : (M : ℕ∞) ≤ Metric.coveringNumber ε C := by
    rw [← hP_card]
    exact (hP_sep.encard_le_packingNumber hP_sub).trans
      (packingNumber_two_mul_le_coveringNumber ε C)
  have h2 : Metric.coveringNumber ε C ≤ (N : ℕ∞) :=
    (hCov_cov.coveringNumber_le_encard hCov_sub).trans hCov_card
  have hne_top : Metric.coveringNumber ε C ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top N) h2
  have hcoe_eq : ((Metric.coveringNumber ε C).toNat : ℕ∞) = Metric.coveringNumber ε C :=
    ENat.natCast_toNat hne_top
  have hM_le_toNat : M ≤ (Metric.coveringNumber ε C).toNat :=
    Nat.cast_le.mp (hcoe_eq.symm ▸ h1)
  have htoNat_le_N : (Metric.coveringNumber ε C).toNat ≤ N :=
    Nat.cast_le.mp (hcoe_eq.symm ▸ h2)
  have htoNat_pos : 0 < (Metric.coveringNumber ε C).toNat :=
    lt_of_lt_of_le (by positivity) hM_le_toNat
  have hN_pos : 0 < N := lt_of_lt_of_le htoNat_pos htoNat_le_N
  rw [metricEntropy_def]
  refine ⟨?_, ?_⟩
  · exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (Nat.cast_le.mpr hM_le_toNat)
  · exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (Nat.cast_le.mpr htoNat_le_N)

end MetricEntropy

end Papers.arxiv_2211_15466
