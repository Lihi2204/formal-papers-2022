module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh and T. D. Narang,
   "Round and sleek subspaces of linear metric spaces and metric spaces",
   arXiv:2209.03101 (v1), https://arxiv.org/abs/2209.03101. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_03101.Defs
public import Papers.arxiv_2209_03101.LinearSubspaces

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Fréchet Sequence Space $(\mathbb{R}^\omega, D)$ and $\mathbb{R}^\infty$ (`arXiv:2209.03101v1`)

This module formalizes Example 4.3 from Section 4 (`\label{sec3}`, lines 417--432) of Jitender
Singh and T. D. Narang, *"Round and sleek subspaces of linear metric spaces and metric spaces"*
(`arXiv:2209.03101v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Product-topology metrization and completeness**: proves the homeomorphism
   `frechetRealSeqHomeomorph : FrechetRealSeq ≃ₜ (ℕ → ℝ)` recovering the product topology on
   $\mathbb{R}^\omega$ from the translation-invariant Fréchet metric $D$, completeness
   (`instCompleteSpaceFrechetRealSeq`), and joint continuity of scalar multiplication
   (`instContinuousSMulFrechetRealSeq`).
2. **Radial strict monotonicity, roundness, and sleekness**: proves strict monotonicity and
   continuity of $t \mapsto \frac{t |c|}{1 + t |c|}$
   (`strictMonoOn_and_continuousOn_radial_term`), radial distance expansion
   `dist_zero_smul_frechetRealSeq_of_nonneg`, strict radial monotonicity on $[0, \infty)$ and
   $[0, 1]$, roundness and sleekness of `FrechetRealSeq`, and topological roundness, sleekness,
   and metrizability of `ℕ → ℝ` (`isRoundSpace_pi_real`, `isSleekSpace_pi_real`,
   `metrizableSpace_pi_real`).
3. **Eventually-zero subspace $\mathbb{R}^\infty$ and convexity counterexamples**: defines
   `eventuallyZeroSeqSubmodule`, proves affine closure, nontriviality, absence of isolated points,
   metric and topological roundness and sleekness, and refutes both ball convexity and strict
   convexity on `FrechetRealSeq`.

## Main declarations

- `Papers.«arxiv-2209.03101».frechetRealSeqHomeomorph`,
  `Papers.«arxiv-2209.03101».frechetRealSeqHomeomorph_apply`,
  `Papers.«arxiv-2209.03101».frechetRealSeqHomeomorph_symm_apply`,
  `Papers.«arxiv-2209.03101».instCompleteSpaceFrechetRealSeq`,
  `Papers.«arxiv-2209.03101».instContinuousSMulFrechetRealSeq`.
- `Papers.«arxiv-2209.03101».strictMonoOn_and_continuousOn_radial_term`,
  `Papers.«arxiv-2209.03101».dist_zero_smul_frechetRealSeq_of_nonneg`,
  `Papers.«arxiv-2209.03101».strictMonoOn_dist_zero_smul_frechetRealSeq`,
  `Papers.«arxiv-2209.03101».strictMonoOn_dist_zero_smul_Icc_frechetRealSeq`,
  `Papers.«arxiv-2209.03101».instIsRoundMetricSpaceFrechetRealSeq`,
  `Papers.«arxiv-2209.03101».instIsSleekMetricSpaceFrechetRealSeq`,
  `Papers.«arxiv-2209.03101».isRoundSpace_pi_real`,
  `Papers.«arxiv-2209.03101».isSleekSpace_pi_real`,
  `Papers.«arxiv-2209.03101».metrizableSpace_pi_real`.
- `Papers.«arxiv-2209.03101».eventuallyZeroSeqSubmodule`,
  `Papers.«arxiv-2209.03101».eventuallyZeroSeqSubmodule_carrier`,
  `Papers.«arxiv-2209.03101».mem_eventuallyZeroSeqSubmodule_iff`,
  `Papers.«arxiv-2209.03101».affine_combo_mem_eventuallyZeroSeqSubmodule`,
  `Papers.«arxiv-2209.03101».nontrivial_eventuallyZeroSeqSubmodule`,
  `Papers.«arxiv-2209.03101».isRoundMetricSpace_eventuallyZeroSeqSubmodule`,
  `Papers.«arxiv-2209.03101».isRoundSpace_eventuallyZeroSeqSubmodule`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_eventuallyZeroSeqSubmodule`,
  `Papers.«arxiv-2209.03101».isSleekSpace_eventuallyZeroSeqSubmodule`,
  `Papers.«arxiv-2209.03101».not_isOpen_singleton_eventuallyZeroSeqSubmodule`,
  `Papers.«arxiv-2209.03101».not_isBallConvexLinearMetric_frechetRealSeq`,
  `Papers.«arxiv-2209.03101».not_isStrictlyConvexLinearMetric_frechetRealSeq`.

## Source correspondence

- `articleII-2022v1.tex` (`arXiv:2209.03101v1`), Section 4
  (`\label{sec3}`): Example 4.3 (lines 417--432). See `README.md#formalization-notes` for notes on
  the proof cross-reference on line 431.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2209_03101

/-! ### 1. Product Topology Homeomorphism, Completeness, and Continuous Scaling -/

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
  (show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n by
    ext n; ring) ▸ summable_geometric_two.mul_left (1 / 2)

private lemma tsum_half_pow_add_succ (N : ℕ) :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1)) = (1 / 2 : ℝ) ^ N := by
  rw [show (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + N + 1)) =
      fun k ↦ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k by
      ext k; rw [show k + N + 1 = (N + 1) + k by omega, pow_add],
    tsum_mul_left, tsum_geometric_two, pow_succ]
  ring

private lemma frac_le_one {u : ℝ} (hu : 0 ≤ u) : u / (1 + u) ≤ 1 :=
  (div_le_one (by linarith)).mpr (by linarith)

private lemma frac_le_self {u : ℝ} (hu : 0 ≤ u) : u / (1 + u) ≤ u :=
  div_le_self hu (by linarith)

private lemma frac_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : u / (1 + u) ≤ v / (1 + v) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private lemma frac_strictMono {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) : u / (1 + u) < v / (1 + v) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Homeomorphism between `FrechetRealSeq` and `ℕ → ℝ`, recovering the product topology from the
Fréchet metric $D$. -/
def frechetRealSeqHomeomorph : FrechetRealSeq ≃ₜ (ℕ → ℝ) where
  toFun := FrechetRealSeq.toSeq
  invFun := FrechetRealSeq.ofSeq
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun m ↦ Metric.continuous_iff.mpr fun _ ε hε ↦
    ⟨(1 / 2 : ℝ) ^ (m + 1) * (ε / (1 + ε)), by positivity,
      fun {_} hy ↦ by rw [Real.dist_eq]; exact coord_lt_of_dist_lt_frechetRealSeq hε hy⟩
  continuous_invFun := continuous_iff_continuousAt.mpr fun f ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
        |>.eventually (gt_mem_nhds (half_pos hε)))
    have hfin : ∀ᶠ g : ℕ → ℝ in nhds f, ∀ n ∈ Finset.range N, |g n - f n| ≤ ε / 2 := by
      refine (eventually_all_finset (Finset.range N)).mpr fun n _ ↦ ?_
      have hcont : Continuous (fun g : ℕ → ℝ ↦ |g n - f n|) :=
        ((continuous_apply n).sub continuous_const).abs
      have h0 : |f n - f n| < ε / 2 := by simpa only [sub_self, abs_zero] using half_pos hε
      exact hcont.continuousAt.eventually (ge_mem_nhds h0)
    refine hfin.mono fun g hg ↦ ?_
    let term : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1) * (|g n - f n| / (1 + |g n - f n|))
    have hsum : Summable term := summable_frechetRealSeq_term (.ofSeq g) (.ofSeq f)
    have hsplit := (hsum.sum_add_tsum_nat_add N).symm
    have hle_sum : ∑ n ∈ Finset.range N, term n ≤
        (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1)) * (ε / 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
        ((frac_le_self (abs_nonneg _)).trans (hg n hn)) (by positivity)
    have h1 := tsum_half_pow_add_succ 0
    simp only [add_zero, pow_zero] at h1
    have hprefix : ∑ n ∈ Finset.range N, term n ≤ ε / 2 :=
      hle_sum.trans ((mul_le_mul_of_nonneg_right
        (summable_half_pow_succ.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)
        (by positivity)).trans_eq (by rw [h1, one_mul]))
    have htail : (∑' k : ℕ, term (k + N)) ≤ (1 / 2 : ℝ) ^ N :=
      ((hsum.comp_injective (add_left_injective N)).tsum_le_tsum
        (fun _ ↦ mul_le_of_le_one_right (by positivity) (frac_le_one (abs_nonneg _)))
        (summable_half_pow_succ.comp_injective (add_left_injective N))).trans_eq
        (tsum_half_pow_add_succ N)
    have hN_lt : (1 / 2 : ℝ) ^ N < ε / 2 := hN N le_rfl
    change dist (FrechetRealSeq.ofSeq g) (FrechetRealSeq.ofSeq f) < ε
    rw [FrechetRealSeq.dist_eq]
    change ∑' n : ℕ, term n < ε
    linarith

@[simp, grind =]
theorem frechetRealSeqHomeomorph_apply (x : FrechetRealSeq) :
    frechetRealSeqHomeomorph x = x.toSeq := rfl

@[simp, grind =]
theorem frechetRealSeqHomeomorph_symm_apply (f : ℕ → ℝ) :
    frechetRealSeqHomeomorph.symm f = FrechetRealSeq.ofSeq f := rfl

/-- Completeness of the Fréchet sequence space $(\mathbb{R}^\omega, D)$. -/
instance instCompleteSpaceFrechetRealSeq : CompleteSpace FrechetRealSeq := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord : ∀ m : ℕ, ∃ l : ℝ, Tendsto (fun k ↦ u k m) atTop (nhds l) := fun m ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu
      ((1 / 2 : ℝ) ^ (m + 1) * (ε / (1 + ε))) (by positivity)
    exact ⟨K, fun i hi j hj ↦ by
      rw [Real.dist_eq]
      exact coord_lt_of_dist_lt_frechetRealSeq hε (hK i hi j hj)⟩
  choose L hL using hcoord
  exact ⟨FrechetRealSeq.ofSeq L,
    (frechetRealSeqHomeomorph.symm.continuous.tendsto L).comp (tendsto_pi_nhds.mpr hL)⟩

/-- Joint continuity of scalar multiplication on `FrechetRealSeq`. -/
instance instContinuousSMulFrechetRealSeq : ContinuousSMul ℝ FrechetRealSeq :=
  ⟨(show (fun p : ℝ × FrechetRealSeq ↦ p.1 • p.2) =
      fun p ↦ frechetRealSeqHomeomorph.symm (p.1 • frechetRealSeqHomeomorph p.2) from rfl) ▸
    frechetRealSeqHomeomorph.symm.continuous.comp
      (continuous_fst.smul (frechetRealSeqHomeomorph.continuous.comp continuous_snd))⟩

/-! ### 2. Radial Strict Monotonicity, Roundness, and Sleekness of $\mathbb{R}^\omega$ -/

/-- For any nonzero real number $c$, the coordinate radial term $t \mapsto \frac{t |c|}{1 + t |c|}$
is strictly increasing and continuous on $[0, \infty)$ (and in particular on $(0, \infty)$). -/
theorem strictMonoOn_and_continuousOn_radial_term {c : ℝ} (hc : c ≠ 0) :
    StrictMonoOn (fun t : ℝ ↦ (t * |c|) / (1 + t * |c|)) (Ici 0) ∧
      ContinuousOn (fun t : ℝ ↦ (t * |c|) / (1 + t * |c|)) (Ici 0) := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  refine ⟨fun s hs t _ hst ↦ frac_strictMono (mul_nonneg hs hc_pos.le)
      (mul_lt_mul_of_pos_right hst hc_pos), ?_⟩
  refine ContinuousOn.div (continuousOn_id.mul continuousOn_const)
    (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) fun t ht ↦ ?_
  have hnonneg : 0 ≤ t * |c| := mul_nonneg (mem_Ici.mp ht) hc_pos.le
  linarith

/-- Radial Fréchet distance $D(0, t x) = \sum_{n=0}^\infty 2^{-(n+1)} \frac{t |x_n|}{1 + t |x_n|}$
for $t \ge 0$. -/
theorem dist_zero_smul_frechetRealSeq_of_nonneg {t : ℝ} (ht : 0 ≤ t) (x : FrechetRealSeq) :
    dist (0 : FrechetRealSeq) (t • x) =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (t * |x n| / (1 + t * |x n|)) := by
  rw [FrechetRealSeq.dist_eq]
  refine tsum_congr fun n ↦ ?_
  rw [FrechetRealSeq.zero_apply, zero_sub, abs_neg, FrechetRealSeq.smul_apply, abs_mul,
    abs_of_nonneg ht]

/-- Strict radial monotonicity of $t \mapsto D(0, t x)$ on $[0, \infty)$ for nonzero
$x \in \mathbb{R}^\omega$. -/
theorem strictMonoOn_dist_zero_smul_frechetRealSeq :
    ∀ x : FrechetRealSeq, x ≠ 0 →
      StrictMonoOn (fun t : ℝ ↦ dist (0 : FrechetRealSeq) (t • x)) (Ici 0) := by
  intro x hx s hs t ht hst
  obtain ⟨m, hm⟩ : ∃ m : ℕ, x m ≠ 0 := by
    by_contra! hall
    exact hx (FrechetRealSeq.ext (funext hall))
  have hxm : 0 < |x m| := abs_pos.mpr hm
  let g : ℝ → ℕ → ℝ := fun u n ↦ (1 / 2 : ℝ) ^ (n + 1) * (u * |x n| / (1 + u * |x n|))
  have hg_sum : ∀ {u : ℝ}, 0 ≤ u → Summable (g u) := fun {u} hu ↦
    (show g u = fun n ↦ (1 / 2 : ℝ) ^ (n + 1) *
        (|(0 : FrechetRealSeq) n - (u • x) n| / (1 + |(0 : FrechetRealSeq) n - (u • x) n|)) by
      ext n
      simp only [g, FrechetRealSeq.zero_apply, zero_sub, abs_neg, FrechetRealSeq.smul_apply,
        abs_mul, abs_of_nonneg hu]) ▸ summable_frechetRealSeq_term 0 (u • x)
  have hfs_sum := hg_sum (mem_Ici.mp hs)
  have hft_sum := hg_sum (mem_Ici.mp ht)
  have hle : ∀ n, g s n ≤ g t n := fun n ↦ mul_le_mul_of_nonneg_left
    (frac_mono (mul_nonneg hs (abs_nonneg _)) (mul_le_mul_of_nonneg_right hst.le (abs_nonneg _)))
    (by positivity)
  have hlt_m : g s m < g t m := mul_lt_mul_of_pos_left
    (frac_strictMono (mul_nonneg hs hxm.le) (mul_lt_mul_of_pos_right hst hxm)) (by positivity)
  have hdiff_pos : 0 < ∑' n : ℕ, (g t n - g s n) :=
    (sub_pos.mpr hlt_m).trans_le ((hft_sum.sub hfs_sum).le_tsum m fun k _ ↦ sub_nonneg.mpr (hle k))
  rw [hft_sum.tsum_sub hfs_sum] at hdiff_pos
  change dist (0 : FrechetRealSeq) (s • x) < dist (0 : FrechetRealSeq) (t • x)
  rw [dist_zero_smul_frechetRealSeq_of_nonneg hs, dist_zero_smul_frechetRealSeq_of_nonneg ht]
  exact sub_pos.mp hdiff_pos

/-- Restriction of `strictMonoOn_dist_zero_smul_frechetRealSeq` to $[0, 1]$. -/
theorem strictMonoOn_dist_zero_smul_Icc_frechetRealSeq :
    ∀ x : FrechetRealSeq, x ≠ 0 →
      StrictMonoOn (fun t : ℝ ↦ dist (0 : FrechetRealSeq) (t • x)) (Icc 0 1) :=
  fun x hx ↦ (strictMonoOn_dist_zero_smul_frechetRealSeq x hx).mono Icc_subset_Ici_self

/-- The Fréchet sequence space $(\mathbb{R}^\omega, D)$ is a round metric space. -/
instance instIsRoundMetricSpaceFrechetRealSeq : Metric.IsRoundMetricSpace FrechetRealSeq :=
  (isRound_and_isSleek_submodule_of_strictMonoOn_Ici strictMonoOn_dist_zero_smul_frechetRealSeq).1

/-- The Fréchet sequence space $(\mathbb{R}^\omega, D)$ is a sleek metric space. -/
instance instIsSleekMetricSpaceFrechetRealSeq : Metric.IsSleekMetricSpace FrechetRealSeq :=
  (isRound_and_isSleek_submodule_of_strictMonoOn_Ici
    strictMonoOn_dist_zero_smul_frechetRealSeq).2.1

/-- The countable product `ℕ → ℝ` with the product topology is a round topological space. -/
theorem isRoundSpace_pi_real : TopologicalSpace.IsRoundSpace (ℕ → ℝ) :=
  (TopologicalSpace.isRoundSpace_iff_of_homeomorph frechetRealSeqHomeomorph).mp inferInstance

/-- The countable product `ℕ → ℝ` with the product topology is a sleek topological space. -/
theorem isSleekSpace_pi_real : TopologicalSpace.IsSleekSpace (ℕ → ℝ) :=
  (TopologicalSpace.isSleekSpace_iff_of_homeomorph frechetRealSeqHomeomorph).mp inferInstance

/-- Metrizability of the product topology on `ℕ → ℝ`, recovered from `FrechetRealSeq`. -/
theorem metrizableSpace_pi_real : TopologicalSpace.MetrizableSpace (ℕ → ℝ) := by
  have hR : TopologicalSpace.IsRoundSpace (ℕ → ℝ) := isRoundSpace_pi_real
  exact hR.metrizableSpace

/-! ### 3. Subspace $\mathbb{R}^\infty$ and Convexity Counterexamples on $(\mathbb{R}^\omega, D)$ -/

/-- The `ℝ`-linear subspace $\mathbb{R}^\infty \subseteq \mathbb{R}^\omega$ of eventually-zero real
sequences (`∀ᶠ n in atTop, x n = 0`). -/
def eventuallyZeroSeqSubmodule : Submodule ℝ FrechetRealSeq where
  carrier := {x : FrechetRealSeq | ∀ᶠ n in atTop, x n = 0}
  zero_mem' := Eventually.of_forall fun _ ↦ rfl
  add_mem' hx hy := (hx.and hy).mono fun _ ⟨h1, h2⟩ ↦ by simp [h1, h2]
  smul_mem' _ _ hx := hx.mono fun _ h1 ↦ by simp [h1]

theorem eventuallyZeroSeqSubmodule_carrier :
    (eventuallyZeroSeqSubmodule : Set FrechetRealSeq) =
      {x : FrechetRealSeq | ∀ᶠ n in atTop, x n = 0} := rfl

@[simp, grind =]
theorem mem_eventuallyZeroSeqSubmodule_iff {x : FrechetRealSeq} :
    x ∈ eventuallyZeroSeqSubmodule ↔ ∀ᶠ n in atTop, x n = 0 := Iff.rfl

/-- Affine combinations $(1 - t) x + t y$ preserve `eventuallyZeroSeqSubmodule` for all
$t \in \mathbb{R}$. -/
theorem affine_combo_mem_eventuallyZeroSeqSubmodule {x y : FrechetRealSeq}
    (hx : x ∈ eventuallyZeroSeqSubmodule) (hy : y ∈ eventuallyZeroSeqSubmodule) (t : ℝ) :
    (1 - t) • x + t • y ∈ eventuallyZeroSeqSubmodule :=
  eventuallyZeroSeqSubmodule.add_mem (eventuallyZeroSeqSubmodule.smul_mem (1 - t) hx)
    (eventuallyZeroSeqSubmodule.smul_mem t hy)

/-- `eventuallyZeroSeqSubmodule` ($\mathbb{R}^\infty$) contains at least two distinct elements. -/
theorem nontrivial_eventuallyZeroSeqSubmodule : Nontrivial eventuallyZeroSeqSubmodule := by
  refine ⟨0, ⟨FrechetRealSeq.ofSeq (Pi.single 0 1),
    eventually_atTop.mpr ⟨1, fun n hn ↦ Pi.single_eq_of_ne (Nat.ne_of_gt hn) 1⟩⟩, fun h ↦ ?_⟩
  have h0 := congrFun (congrArg (fun u : eventuallyZeroSeqSubmodule ↦ u.1.toSeq) h) 0
  simp only [ZeroMemClass.coe_zero, FrechetRealSeq.toSeq_zero, Pi.zero_apply,
    Pi.single_eq_same] at h0
  exact zero_ne_one h0

/-- The eventually-zero subspace $\mathbb{R}^\infty$ is round in the induced Fréchet metric. -/
theorem isRoundMetricSpace_eventuallyZeroSeqSubmodule :
    Metric.IsRoundMetricSpace eventuallyZeroSeqSubmodule :=
  (isRound_and_isSleek_submodule_of_strictMonoOn_Ici
    strictMonoOn_dist_zero_smul_frechetRealSeq).2.2 eventuallyZeroSeqSubmodule |>.1

/-- The eventually-zero subspace $\mathbb{R}^\infty$ is a round topological space. -/
theorem isRoundSpace_eventuallyZeroSeqSubmodule :
    TopologicalSpace.IsRoundSpace eventuallyZeroSeqSubmodule := by
  have hR : Metric.IsRoundMetricSpace eventuallyZeroSeqSubmodule :=
    isRoundMetricSpace_eventuallyZeroSeqSubmodule
  infer_instance

/-- The eventually-zero subspace $\mathbb{R}^\infty$ is sleek in the induced Fréchet metric. -/
theorem isSleekMetricSpace_eventuallyZeroSeqSubmodule :
    Metric.IsSleekMetricSpace eventuallyZeroSeqSubmodule :=
  (isRound_and_isSleek_submodule_of_strictMonoOn_Ici
    strictMonoOn_dist_zero_smul_frechetRealSeq).2.2 eventuallyZeroSeqSubmodule |>.2

/-- The eventually-zero subspace $\mathbb{R}^\infty$ is a sleek topological space. -/
theorem isSleekSpace_eventuallyZeroSeqSubmodule :
    TopologicalSpace.IsSleekSpace eventuallyZeroSeqSubmodule := by
  have hS : Metric.IsSleekMetricSpace eventuallyZeroSeqSubmodule :=
    isSleekMetricSpace_eventuallyZeroSeqSubmodule
  infer_instance

/-- The eventually-zero subspace $\mathbb{R}^\infty$ has no isolated points. -/
theorem not_isOpen_singleton_eventuallyZeroSeqSubmodule (x : eventuallyZeroSeqSubmodule) :
    ¬ IsOpen ({x} : Set eventuallyZeroSeqSubmodule) := fun hx ↦ by
  have hnt : Nontrivial eventuallyZeroSeqSubmodule := nontrivial_eventuallyZeroSeqSubmodule
  have hR : Metric.IsRoundMetricSpace eventuallyZeroSeqSubmodule :=
    isRoundMetricSpace_eventuallyZeroSeqSubmodule
  exact Metric.not_isRoundMetricSpace_of_isOpen_singleton hx hR

private lemma dist_zero_single_frechetRealSeq (m : ℕ) (c : ℝ) :
    dist (0 : FrechetRealSeq) (FrechetRealSeq.ofSeq (Pi.single m c)) =
      (1 / 2 : ℝ) ^ (m + 1) * (|c| / (1 + |c|)) := by
  rw [FrechetRealSeq.dist_eq, tsum_eq_single m]
  · simp only [FrechetRealSeq.zero_apply, Pi.single_eq_same, zero_sub, abs_neg]
  · intro n hn
    simp only [FrechetRealSeq.zero_apply, Pi.single_eq_of_ne hn, sub_zero, abs_zero, zero_div,
      mul_zero]

private lemma frechet_counterexample_dists :
    ∃ e₀ e₁ : FrechetRealSeq, e₀ ≠ e₁ ∧ dist (0 : FrechetRealSeq) e₀ = 1 / 3 ∧
      dist (0 : FrechetRealSeq) e₁ = 1 / 6 ∧
      dist (0 : FrechetRealSeq) ((2⁻¹ : ℝ) • (e₀ + e₁)) = 3 / 8 := by
  let e₀ : FrechetRealSeq := FrechetRealSeq.ofSeq (Pi.single 0 2)
  let e₁ : FrechetRealSeq := FrechetRealSeq.ofSeq (Pi.single 1 2)
  refine ⟨e₀, e₁, fun h ↦ ?_, by rw [dist_zero_single_frechetRealSeq]; norm_num,
    by rw [dist_zero_single_frechetRealSeq]; norm_num, ?_⟩
  · have h0 := congrFun (congrArg FrechetRealSeq.toSeq h) 0
    simp only [e₀, e₁, Pi.single_eq_same, Pi.single_eq_of_ne Nat.zero_ne_one] at h0
    norm_num at h0
  · let m : FrechetRealSeq := (2⁻¹ : ℝ) • (e₀ + e₁)
    have hsplit := ((summable_frechetRealSeq_term 0 m).sum_add_tsum_nat_add 2).symm
    have htail : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2 + 1) *
        (|(0 : FrechetRealSeq) (k + 2) - m (k + 2)| /
          (1 + |(0 : FrechetRealSeq) (k + 2) - m (k + 2)|))) = 0 :=
      (tsum_congr fun k ↦ by
        simp only [m, e₀, e₁, FrechetRealSeq.zero_apply, FrechetRealSeq.smul_apply,
          FrechetRealSeq.add_apply, Pi.single_eq_of_ne (by omega : k + 2 ≠ 0),
          Pi.single_eq_of_ne (by omega : k + 2 ≠ 1), add_zero, mul_zero, sub_zero, abs_zero,
          zero_div]).trans tsum_zero
    rw [FrechetRealSeq.dist_eq, hsplit, htail, add_zero, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [m, e₀, e₁, FrechetRealSeq.zero_apply, FrechetRealSeq.smul_apply,
      FrechetRealSeq.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne Nat.zero_ne_one,
      Pi.single_eq_of_ne (Ne.symm Nat.zero_ne_one)]
    norm_num

/-- The Fréchet sequence space $(\mathbb{R}^\omega, D)$ is not ball convex. -/
theorem not_isBallConvexLinearMetric_frechetRealSeq :
    ¬ Metric.IsBallConvexLinearMetric FrechetRealSeq := by
  intro hBC
  obtain ⟨e₀, e₁, _, he₀, he₁, hmid⟩ := frechet_counterexample_dists
  have hm := (Metric.isBallConvexLinearMetric_iff.mp hBC) (by norm_num : (0 : ℝ) < 1 / 3)
    (by rw [Metric.mem_closedBall, dist_comm, he₀])
    (by rw [Metric.mem_closedBall, dist_comm, he₁]; norm_num)
  rw [Metric.mem_closedBall, dist_comm, hmid] at hm
  norm_num at hm

/-- The Fréchet sequence space $(\mathbb{R}^\omega, D)$ is not strictly convex. -/
theorem not_isStrictlyConvexLinearMetric_frechetRealSeq :
    ¬ Metric.IsStrictlyConvexLinearMetric FrechetRealSeq := by
  intro hSC
  obtain ⟨e₀, e₁, hne, he₀, he₁, hmid⟩ := frechet_counterexample_dists
  have hm := (Metric.isStrictlyConvexLinearMetric_iff.mp hSC) (by norm_num : (0 : ℝ) < 1 / 3)
    (by rw [Metric.mem_closedBall, dist_comm, he₀])
    (by rw [Metric.mem_closedBall, dist_comm, he₁]; norm_num) hne
  rw [Metric.mem_ball, dist_comm, hmid] at hm
  norm_num at hm

end Papers.arxiv_2209_03101
