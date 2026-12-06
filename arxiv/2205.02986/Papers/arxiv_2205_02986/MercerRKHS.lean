module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02986.Setup
public import PaperLib.Analysis.InnerProductSpace.LoewnerOrder
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Mercer Eigen-Expansion, Target Covariance Operator, and Canonical Mercer RKHS

This module formalizes Mercer eigen-expansions of reproducing kernel Hilbert spaces in $L^2(Q)$,
the associated target covariance operator and Parseval identities, the canonical Mercer RKHS
construction from any Mercer system $(Q, \mu, \phi)$, and a nontrivial covariate-shift witness
under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 0. Shared Orthonormal Series Fatou and Parseval Helpers -/

section OrthonormalSeriesHelpers

variable {X : Type*} [MeasurableSpace X] {Q : Measure X} {φ : ℕ → X → ℝ}

private lemma hasSum_nat_of_pos_eigenvalue {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (μ : ℕ → ℝ) {g : {j : ℕ // 0 < μ j} → E} {a : E} (hg : HasSum g a) :
    HasSum (fun k : ℕ ↦ if hk : 0 < μ k then g ⟨k, hk⟩ else 0) a := by
  let f : ℕ → E := fun k ↦ if hk : 0 < μ k then g ⟨k, hk⟩ else 0
  have hcomp : f ∘ Subtype.val = g := by ext ⟨k, hk⟩; simp [f, hk]
  rw [← hcomp] at hg
  refine (Subtype.val_injective.hasSum_iff ?_).mp hg
  rintro k hk
  have hnot : ¬ 0 < μ k := fun hpos ↦ hk ⟨⟨k, hpos⟩, rfl⟩
  simp [hnot]

private lemma ortho_measurable_partialSum (hmeas : ∀ j : ℕ, Measurable (φ j))
    (c : ℕ → ℝ) (N : ℕ) :
    Measurable (fun x : X ↦ ∑ j ∈ Finset.range N, c j * φ j x) := by
  induction N with
  | zero => simp
  | succ K ih =>
    simp_rw [Finset.sum_range_succ]
    exact measurable_add.comp (ih.prodMk (measurable_const.mul (hmeas K)))

private lemma ortho_integrable_mul (hmeas : ∀ j : ℕ, Measurable (φ j))
    (hint_sq : ∀ j : ℕ, Integrable (fun x ↦ (φ j x) ^ 2) Q) (j k : ℕ) :
    Integrable (fun x ↦ φ j x * φ k x) Q := by
  refine (((hint_sq j).add (hint_sq k)).div_const 2).mono'
    ((hmeas j).aestronglyMeasurable.mul (hmeas k).aestronglyMeasurable) ?_
  filter_upwards with x
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  rcases le_total 0 (φ j x * φ k x) with hnn | hnp
  · rw [abs_of_nonneg hnn]; nlinarith [sq_nonneg (φ j x - φ k x)]
  · rw [abs_of_nonpos hnp]; nlinarith [sq_nonneg (φ j x + φ k x)]

private lemma ortho_integral_finset_sq (hmeas : ∀ j : ℕ, Measurable (φ j))
    (hint_sq : ∀ j : ℕ, Integrable (fun x ↦ (φ j x) ^ 2) Q)
    (hortho : ∀ j k : ℕ, ∫ x, φ j x * φ k x ∂Q = if j = k then 1 else 0)
    (A : Finset ℕ) (c : ℕ → ℝ) :
    Integrable (fun x ↦ (∑ j ∈ A, c j * φ j x) ^ 2) Q ∧
      ∫ x, (∑ j ∈ A, c j * φ j x) ^ 2 ∂Q = ∑ j ∈ A, (c j) ^ 2 := by
  have hexp : (fun x ↦ (∑ j ∈ A, c j * φ j x) ^ 2) =
      fun x ↦ ∑ j ∈ A, ∑ k ∈ A, (c j * c k) * (φ j x * φ k x) := by
    ext x; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_jk (j k : ℕ) : Integrable (fun x ↦ (c j * c k) * (φ j x * φ k x)) Q :=
    (ortho_integrable_mul hmeas hint_sq j k).const_mul (c j * c k)
  have hintA : Integrable (fun x ↦ (∑ j ∈ A, c j * φ j x) ^ 2) Q := by
    rw [hexp]
    exact integrable_finsetSum A fun j _ ↦ integrable_finsetSum A fun k _ ↦ hint_jk j k
  refine ⟨hintA, ?_⟩
  rw [hexp, integral_finsetSum A fun j _ ↦ integrable_finsetSum A fun k _ ↦ hint_jk j k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum A fun k _ ↦ hint_jk j k]
  calc ∑ k ∈ A, ∫ x, (c j * c k) * (φ j x * φ k x) ∂Q
      = ∑ k ∈ A, (c j * c k) * (if j = k then 1 else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, hortho j k]
    _ = (c j) ^ 2 := by
        rw [Finset.sum_eq_single j]
        · simp [sq]
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hnot; exact absurd hj hnot

private lemma ortho_lintegral_sub_sq_le_tail (hmeas : ∀ j : ℕ, Measurable (φ j))
    (hint_sq : ∀ j : ℕ, Integrable (fun x ↦ (φ j x) ^ 2) Q)
    (hortho : ∀ j k : ℕ, ∫ x, φ j x * φ k x ∂Q = if j = k then 1 else 0)
    {c : ℕ → ℝ} (hc : Summable (fun j : ℕ ↦ (c j) ^ 2))
    {g : X → ℝ} (hg : ∀ x : X, HasSum (fun j : ℕ ↦ c j * φ j x) (g x)) (N : ℕ) :
    ∫⁻ x, ENNReal.ofReal (((∑ j ∈ Finset.range N, c j * φ j x) - g x) ^ 2) ∂Q ≤
      ENNReal.ofReal (∑' m : ℕ, (c (m + N)) ^ 2) := by
  set F : ℕ → X → ℝ≥0∞ := fun M x ↦
    ENNReal.ofReal (((∑ j ∈ Finset.range N, c j * φ j x) -
      (∑ j ∈ Finset.range (M + N), c j * φ j x)) ^ 2)
  have hF_meas : ∀ M : ℕ, Measurable (F M) := fun M ↦
    Measurable.ennreal_ofReal (Measurable.pow_const
      (measurable_sub.comp ((ortho_measurable_partialSum hmeas c N).prodMk
        (ortho_measurable_partialSum hmeas c (M + N)))) 2)
  have hlim (x : X) :
      ENNReal.ofReal (((∑ j ∈ Finset.range N, c j * φ j x) - g x) ^ 2) =
        Filter.liminf (fun M ↦ F M x) Filter.atTop := by
    refine (Filter.Tendsto.liminf_eq ?_).symm
    have ht_sum : Filter.Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range (M + N), c j * φ j x)
        Filter.atTop (𝓝 (g x)) :=
      (Filter.tendsto_add_atTop_iff_nat N).mpr (hg x).tendsto_sum_nat
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.sub ht_sum).pow 2)
  have hc_shift : Summable (fun m : ℕ ↦ (c (m + N)) ^ 2) := (summable_nat_add_iff N).mpr hc
  rw [lintegral_congr hlim]
  refine (lintegral_liminf_le hF_meas).trans ?_
  refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun M ↦ ?_)
  have hIco_eq : ∑ j ∈ Finset.Ico N (N + M), (c j) ^ 2 =
      ∑ m ∈ Finset.range M, (c (m + N)) ^ 2 := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right N M),
        Finset.sum_range_succ, ih, Nat.add_comm M N]
  have hMN : N + M = M + N := Nat.add_comm N M
  obtain ⟨hintI, heqI⟩ := ortho_integral_finset_sq hmeas hint_sq hortho (Finset.Ico N (N + M)) c
  have hdiff_eq (x : X) :
      ((∑ j ∈ Finset.range N, c j * φ j x) -
        (∑ j ∈ Finset.range (M + N), c j * φ j x)) ^ 2 =
      (∑ j ∈ Finset.Ico N (N + M), c j * φ j x) ^ 2 := by
    rw [← hMN]
    have hI := Finset.sum_range_add_sum_Ico (fun j ↦ c j * φ j x) (Nat.le_add_right N M)
    have hsub : (∑ j ∈ Finset.range N, c j * φ j x) -
        (∑ j ∈ Finset.range (N + M), c j * φ j x) =
        -(∑ j ∈ Finset.Ico N (N + M), c j * φ j x) := by linarith
    rw [hsub, neg_sq]
  simp_rw [F, hdiff_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hintI
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), heqI, hIco_eq]
  exact ENNReal.ofReal_le_ofReal (hc_shift.sum_le_tsum (Finset.range M) fun _ _ ↦ sq_nonneg _)

private lemma ortho_integrable_sq_and_tendsto (hmeas : ∀ j : ℕ, Measurable (φ j))
    (hint_sq : ∀ j : ℕ, Integrable (fun x ↦ (φ j x) ^ 2) Q)
    (hortho : ∀ j k : ℕ, ∫ x, φ j x * φ k x ∂Q = if j = k then 1 else 0)
    {c : ℕ → ℝ} (hc : Summable (fun j : ℕ ↦ (c j) ^ 2))
    {g : X → ℝ} (hg : ∀ x : X, HasSum (fun j : ℕ ↦ c j * φ j x) (g x)) :
    Measurable g ∧
      Integrable (fun x ↦ (g x) ^ 2) Q ∧
      (∀ N : ℕ, Integrable (fun x ↦ ((∑ j ∈ Finset.range N, c j * φ j x) - g x) ^ 2) Q) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ∫ x, ((∑ j ∈ Finset.range N, c j * φ j x) - g x) ^ 2 ∂Q)
        Filter.atTop (𝓝 0) := by
  have hg_meas : Measurable g :=
    measurable_of_tendsto_metrizable (ortho_measurable_partialSum hmeas c)
      (tendsto_pi_nhds.mpr fun x ↦ (hg x).tendsto_sum_nat)
  have hg_sq : Integrable (fun x ↦ (g x) ^ 2) Q := by
    refine ⟨(hg_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have h0 := ortho_lintegral_sub_sq_le_tail hmeas hint_sq hortho hc hg 0
    simp only [Finset.range_zero, Finset.sum_empty, zero_sub, even_two.neg_pow] at h0
    exact lt_of_le_of_lt h0 ENNReal.ofReal_lt_top
  have hint_diff (N : ℕ) :
      Integrable (fun x ↦ ((∑ j ∈ Finset.range N, c j * φ j x) - g x) ^ 2) Q := by
    obtain ⟨hint_S, _⟩ := ortho_integral_finset_sq hmeas hint_sq hortho (Finset.range N) c
    refine (((hint_S.const_mul 2).add (hg_sq.const_mul 2)).mono'
      ((measurable_sub.comp ((ortho_measurable_partialSum hmeas c N).prodMk hg_meas)).pow_const
        2).aestronglyMeasurable ?_)
    filter_upwards with x
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg ((∑ j ∈ Finset.range N, c j * φ j x) + g x)]
  refine ⟨hg_meas, hg_sq, hint_diff, ?_⟩
  have hle_tail (N : ℕ) :
      ∫ x, ((∑ j ∈ Finset.range N, c j * φ j x) - g x) ^ 2 ∂Q ≤ ∑' m : ℕ, (c (m + N)) ^ 2 := by
    have hl := ortho_lintegral_sub_sq_le_tail hmeas hint_sq hortho hc hg N
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_diff N)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)] at hl
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _)).mp hl
  have htail_zero : Filter.Tendsto (fun N : ℕ ↦ ∑' m : ℕ, (c (m + N)) ^ 2)
      Filter.atTop (𝓝 0) := by
    have heq (N : ℕ) : (∑' m : ℕ, (c (m + N)) ^ 2) =
        (∑' j : ℕ, (c j) ^ 2) - ∑ j ∈ Finset.range N, (c j) ^ 2 := by
      linarith [Summable.sum_add_tsum_nat_add N hc]
    simp_rw [heq]
    rw [← sub_self (∑' j : ℕ, (c j) ^ 2)]
    exact tendsto_const_nhds.sub hc.hasSum.tendsto_sum_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_zero
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle_tail

private lemma ortho_coord_eq_integral (hmeas : ∀ j : ℕ, Measurable (φ j))
    (hint_sq : ∀ j : ℕ, Integrable (fun x ↦ (φ j x) ^ 2) Q)
    (hortho : ∀ j k : ℕ, ∫ x, φ j x * φ k x ∂Q = if j = k then 1 else 0)
    {c : ℕ → ℝ} (hc : Summable (fun j : ℕ ↦ (c j) ^ 2))
    {g : X → ℝ} (hg : ∀ x : X, HasSum (fun j : ℕ ↦ c j * φ j x) (g x)) (j : ℕ) :
    c j = ∫ x, g x * φ j x ∂Q := by
  obtain ⟨hg_meas, hg_sq, hint_diff, htendsto⟩ :=
    ortho_integrable_sq_and_tendsto hmeas hint_sq hortho hc hg
  have hint_gφ : Integrable (fun x ↦ g x * φ j x) Q := by
    refine (((hg_sq.add (hint_sq j)).div_const 2).mono'
      (hg_meas.aestronglyMeasurable.mul (hmeas j).aestronglyMeasurable) ?_)
    filter_upwards with x
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    rcases le_total 0 (g x * φ j x) with hnn | hnp
    · rw [abs_of_nonneg hnn]; nlinarith [sq_nonneg (g x - φ j x)]
    · rw [abs_of_nonpos hnp]; nlinarith [sq_nonneg (g x + φ j x)]
  by_contra hne
  set δ := |c j - ∫ x, g x * φ j x ∂Q|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  set ε := δ / 2
  have hε : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (htendsto.eventually (gt_mem_nhds (show 0 < ε ^ 2 by positivity)))
  set N := max N₀ (j + 1)
  have hN_err : ∫ x, ((∑ k ∈ Finset.range N, c k * φ k x) - g x) ^ 2 ∂Q < ε ^ 2 :=
    hN₀ N (le_max_left _ _)
  have hjN : j ∈ Finset.range N :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _))
  have hsum_fn : (fun x ↦ (∑ k ∈ Finset.range N, c k * φ k x) * φ j x) =
      fun x ↦ ∑ k ∈ Finset.range N, c k * (φ k x * φ j x) := by
    ext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_SNφ : Integrable (fun x ↦ (∑ k ∈ Finset.range N, c k * φ k x) * φ j x) Q := by
    rw [hsum_fn]
    exact integrable_finsetSum (Finset.range N)
      fun k _ ↦ (ortho_integrable_mul hmeas hint_sq k j).const_mul (c k)
  have hSN_int : ∫ x, (∑ k ∈ Finset.range N, c k * φ k x) * φ j x ∂Q = c j := by
    rw [hsum_fn, integral_finsetSum (Finset.range N)
      fun k _ ↦ (ortho_integrable_mul hmeas hint_sq k j).const_mul (c k)]
    calc ∑ k ∈ Finset.range N, ∫ x, c k * (φ k x * φ j x) ∂Q
        = ∑ k ∈ Finset.range N, c k * (if k = j then 1 else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, hortho k j]
      _ = c j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro hnot; exact absurd hjN hnot
  have hdiff_eq : c j - ∫ x, g x * φ j x ∂Q =
      ∫ x, ((∑ k ∈ Finset.range N, c k * φ k x) - g x) * φ j x ∂Q := by
    rw [← hSN_int, ← integral_sub hint_SNφ hint_gφ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hphi_one : ∫ x, (φ j x) ^ 2 ∂Q = 1 := by simpa [sq] using hortho j j
  have hle : δ ≤ (1 / (2 * ε)) *
      (∫ x, ((∑ k ∈ Finset.range N, c k * φ k x) - g x) ^ 2 ∂Q) + (ε / 2) * 1 := by
    have hnorm : δ ≤ ∫ x, |((∑ k ∈ Finset.range N, c k * φ k x) - g x) * φ j x| ∂Q := by
      dsimp [δ]; rw [hdiff_eq, ← Real.norm_eq_abs]
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x ↦ ((∑ k ∈ Finset.range N, c k * φ k x) - g x) * φ j x)
    refine hnorm.trans ?_
    have hrhs : (1 / (2 * ε)) * (∫ x, ((∑ k ∈ Finset.range N, c k * φ k x) - g x) ^ 2 ∂Q) +
        (ε / 2) * 1 =
        ∫ x, ((1 / (2 * ε)) * ((∑ k ∈ Finset.range N, c k * φ k x) - g x) ^ 2 +
          (ε / 2) * (φ j x) ^ 2) ∂Q := by
      rw [integral_add ((hint_diff N).const_mul _) ((hint_sq j).const_mul _),
        integral_const_mul, integral_const_mul, hphi_one]
    rw [hrhs]
    have hint_lhs : Integrable
        (fun x ↦ |((∑ k ∈ Finset.range N, c k * φ k x) - g x) * φ j x|) Q :=
      (integrable_congr (Filter.Eventually.of_forall fun x ↦ by
        simp [Real.norm_eq_abs, sub_mul])).mp (hint_SNφ.sub hint_gφ).norm
    refine integral_mono hint_lhs
      (((hint_diff N).const_mul _).add ((hint_sq j).const_mul _)) fun x ↦ ?_
    set a := (∑ k ∈ Finset.range N, c k * φ k x) - g x
    set b := φ j x
    rw [abs_mul]
    have hsq : 0 ≤ (|a| - ε * |b|) ^ 2 := sq_nonneg _
    have hdiv : |a| * |b| ≤ (a ^ 2 + ε ^ 2 * b ^ 2) / (2 * ε) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_abs a, sq_abs b])
    exact hdiv.trans_eq (by field_simp)
  have hlt : (1 / (2 * ε)) *
      (∫ x, ((∑ k ∈ Finset.range N, c k * φ k x) - g x) ^ 2 ∂Q) + (ε / 2) * 1 < δ := by
    have h1 := mul_lt_mul_of_pos_left hN_err (show 0 < 1 / (2 * ε) by positivity)
    have h2 : (1 / (2 * ε)) * ε ^ 2 + (ε / 2) * 1 = δ / 2 := by dsimp [ε]; field_simp; ring
    linarith
  linarith

private lemma ortho_parseval_sq (hmeas : ∀ j : ℕ, Measurable (φ j))
    (hint_sq : ∀ j : ℕ, Integrable (fun x ↦ (φ j x) ^ 2) Q)
    (hortho : ∀ j k : ℕ, ∫ x, φ j x * φ k x ∂Q = if j = k then 1 else 0)
    {c : ℕ → ℝ} (hc : Summable (fun j : ℕ ↦ (c j) ^ 2))
    {g : X → ℝ} (hg : ∀ x : X, HasSum (fun j : ℕ ↦ c j * φ j x) (g x)) :
    ∫ x, (g x) ^ 2 ∂Q = ∑' j : ℕ, (c j) ^ 2 := by
  obtain ⟨_, hg_sq, hint_diff, htendsto⟩ :=
    ortho_integrable_sq_and_tendsto hmeas hint_sq hortho hc hg
  suffices Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (c k) ^ 2) Filter.atTop
      (𝓝 (∫ x, (g x) ^ 2 ∂Q)) from tendsto_nhds_unique this hc.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_nhds]
  intro r hr
  set M := (∑' k : ℕ, (c k) ^ 2) + ∫ x, (g x) ^ 2 ∂Q + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ∑' k : ℕ, (c k) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x, (g x) ^ 2 ∂Q := integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  set η := r / (4 * M)
  have hη : 0 < η := by positivity
  refine (htendsto.eventually (gt_mem_nhds (show 0 < (r / 4) * η by positivity))).mono
    fun N hN ↦ ?_
  obtain ⟨hint_S, heq_S⟩ := ortho_integral_finset_sq hmeas hint_sq hortho (Finset.range N) c
  rw [Real.dist_eq, ← heq_S, ← integral_sub hint_S hg_sq]
  have hbound : |∫ x, ((∑ k ∈ Finset.range N, c k * φ k x) ^ 2 - (g x) ^ 2) ∂Q| ≤
      (1 / η) * (∫ x, ((∑ k ∈ Finset.range N, c k * φ k x) - g x) ^ 2 ∂Q) +
        (2 * η) * ((∫ x, (∑ k ∈ Finset.range N, c k * φ k x) ^ 2 ∂Q) + ∫ x, (g x) ^ 2 ∂Q) := by
    have h1 := norm_integral_le_integral_norm
      (μ := Q) (fun x ↦ (∑ k ∈ Finset.range N, c k * φ k x) ^ 2 - (g x) ^ 2)
    simp only [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have hrhs : (1 / η) * (∫ x, ((∑ k ∈ Finset.range N, c k * φ k x) - g x) ^ 2 ∂Q) +
        (2 * η) * ((∫ x, (∑ k ∈ Finset.range N, c k * φ k x) ^ 2 ∂Q) + ∫ x, (g x) ^ 2 ∂Q) =
        ∫ x, ((1 / η) * ((∑ k ∈ Finset.range N, c k * φ k x) - g x) ^ 2 +
          (2 * η) * ((∑ k ∈ Finset.range N, c k * φ k x) ^ 2 + (g x) ^ 2)) ∂Q := by
      have hsum_int :
          Integrable (fun x ↦ (∑ k ∈ Finset.range N, c k * φ k x) ^ 2 + (g x) ^ 2) Q :=
        hint_S.add hg_sq
      rw [integral_add ((hint_diff N).const_mul _) (hsum_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_add hint_S hg_sq]
    rw [hrhs]
    have hsum_int :
        Integrable (fun x ↦ (∑ k ∈ Finset.range N, c k * φ k x) ^ 2 + (g x) ^ 2) Q :=
      hint_S.add hg_sq
    refine integral_mono (hint_S.sub hg_sq).norm
      (((hint_diff N).const_mul _).add (hsum_int.const_mul _)) fun x ↦ ?_
    dsimp only [Real.norm_eq_abs]
    set a := ∑ k ∈ Finset.range N, c k * φ k x
    set b := g x
    have hprod : |a ^ 2 - b ^ 2| = |a - b| * |a + b| := by rw [← abs_mul]; congr 1; ring
    rw [hprod]
    have hamgm : 2 * η * (|a - b| * |a + b|) ≤ (a - b) ^ 2 + 2 * η ^ 2 * (a ^ 2 + b ^ 2) := by
      have hsq' : 0 ≤ (|a - b| - η * |a + b|) ^ 2 := sq_nonneg _
      have hsum : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
      nlinarith [sq_abs (a - b), sq_abs (a + b), sq_nonneg η]
    have hdiv : |a - b| * |a + b| ≤ ((a - b) ^ 2 + 2 * η ^ 2 * (a ^ 2 + b ^ 2)) / (2 * η) :=
      (le_div_iff₀' (by positivity)).mpr hamgm
    have hstep : ((a - b) ^ 2 + 2 * η ^ 2 * (a ^ 2 + b ^ 2)) / (2 * η) ≤
        (1 / η) * (a - b) ^ 2 + (2 * η) * (a ^ 2 + b ^ 2) := by
      have hrew : ((a - b) ^ 2 + 2 * η ^ 2 * (a ^ 2 + b ^ 2)) / (2 * η) =
          (1 / (2 * η)) * (a - b) ^ 2 + η * (a ^ 2 + b ^ 2) := by field_simp
      rw [hrew]
      have hhalf : 1 / (2 * η) ≤ 1 / η := by rw [div_le_div_iff₀ (by positivity) hη]; linarith
      have hd := mul_le_mul_of_nonneg_right hhalf (sq_nonneg (a - b))
      have hs : 0 ≤ η * (a ^ 2 + b ^ 2) := by positivity
      linarith
    exact hdiv.trans hstep
  have hS_le : (∫ x, (∑ k ∈ Finset.range N, c k * φ k x) ^ 2 ∂Q) + ∫ x, (g x) ^ 2 ∂Q ≤ M := by
    rw [heq_S]
    have hle_tsum := hc.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
    dsimp [M]; linarith
  have hterm1 : (1 / η) * (∫ x, ((∑ k ∈ Finset.range N, c k * φ k x) - g x) ^ 2 ∂Q) < r / 4 := by
    have hlt := mul_lt_mul_of_pos_left hN (show 0 < 1 / η by positivity)
    exact hlt.trans_eq (by field_simp)
  have hterm2 : (2 * η) * ((∫ x, (∑ k ∈ Finset.range N, c k * φ k x) ^ 2 ∂Q) +
      ∫ x, (g x) ^ 2 ∂Q) ≤ r / 2 :=
    (mul_le_mul_of_nonneg_left hS_le (by positivity)).trans_eq (by dsimp [η]; field_simp; ring)
  linarith

end OrthonormalSeriesHelpers

/-! ### 1. `MercerRKHS` Structure, Separability, Measurability, and Kernel Expansion -/

/-- Mercer eigen-expansion data for a reproducing kernel Hilbert space `H` over `X` with respect
to a target measure `Q`, nonnegative summable antitone eigenvalues `μ : ℕ → ℝ`, and `L^2(Q)`
orthonormal eigenfunctions `φ : ℕ → X → ℝ`. -/
structure MercerRKHS (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (Q : Measure X) (μ : ℕ → ℝ) (φ : ℕ → X → ℝ) where
  /-- Nonnegative summable antitone Mercer eigenvalue sequence `μ`. -/
  mercer_eigenvalues : RKHS.IsMercerEigenvalueSeq μ
  /-- Measurability of each eigenfunction `φ j`. -/
  measurable_eigenfun : ∀ j : ℕ, Measurable (φ j)
  /-- Square-integrability of each eigenfunction `φ j` with respect to `Q`. -/
  integrable_eigenfun_sq : ∀ j : ℕ, Integrable (fun x ↦ (φ j x) ^ 2) Q
  /-- Orthonormality of `φ` in `L^2(Q)`. -/
  orthonormal_eigenfun : ∀ j k : ℕ, ∫ x, φ j x * φ k x ∂Q = if j = k then 1 else 0
  /-- Orthonormal Hilbert basis of `H` indexed by positive Mercer modes `{j : ℕ // 0 < μ j}`. -/
  basis : HilbertBasis {j : ℕ // 0 < μ j} ℝ H
  /-- Pointwise evaluation formula `(basis j) x = √(μ j) * φ j x` for positive Mercer modes. -/
  basis_eval : ∀ (j : {j : ℕ // 0 < μ j}) (x : X),
    basis j x = Real.sqrt (μ j.1) * φ j.1 x

section MercerAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
  {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}

/-- Every RKHS admitting a countable Mercer basis is separable. -/
theorem MercerRKHS.separableSpace (hM : MercerRKHS H Q μ φ) :
    TopologicalSpace.SeparableSpace H := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : {j : ℕ // 0 < μ j} ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  exact hM.basis.repr.symm.surjective.denseRange.separableSpace hM.basis.repr.symm.continuous

/-- Mercer coordinate sequence $\theta_j(f) = \sqrt{\mu_j} \langle e_j, f \rangle_{\mathcal{H}}$
for $\mu_j > 0$, and $0$ when $\mu_j \le 0$. -/
def mercerCoord (hM : MercerRKHS H Q μ φ) (f : H) (j : ℕ) : ℝ :=
  if hj : 0 < μ j then Real.sqrt (μ j) * ⟪hM.basis ⟨j, hj⟩, f⟫_ℝ else 0

/-- Unapplied definitional formula for `mercerCoord`. -/
theorem mercerCoord_def (hM : MercerRKHS H Q μ φ) (f : H) :
    mercerCoord hM f =
      fun j : ℕ ↦
        if hj : 0 < μ j then Real.sqrt (μ j) * ⟪hM.basis ⟨j, hj⟩, f⟫_ℝ else 0 := by rfl

/-- Pointwise formula for `mercerCoord`. -/
theorem mercerCoord_apply (hM : MercerRKHS H Q μ φ) (f : H) (j : ℕ) :
    mercerCoord hM f j =
      if hj : 0 < μ j then Real.sqrt (μ j) * ⟪hM.basis ⟨j, hj⟩, f⟫_ℝ else 0 := by rfl

/-- Mercer coordinates of `0` vanish. -/
@[simp]
theorem mercerCoord_zero (hM : MercerRKHS H Q μ φ) (j : ℕ) :
    mercerCoord hM 0 j = 0 := by
  simp [mercerCoord_apply hM]

/-- Additivity of `mercerCoord`. -/
theorem mercerCoord_add (hM : MercerRKHS H Q μ φ) (f g : H) (j : ℕ) :
    mercerCoord hM (f + g) j = mercerCoord hM f j + mercerCoord hM g j := by
  simp only [mercerCoord_apply hM]
  split_ifs with hj
  · rw [inner_add_right, mul_add]
  · ring

/-- Subtraction compatibility of `mercerCoord`. -/
theorem mercerCoord_sub (hM : MercerRKHS H Q μ φ) (f g : H) (j : ℕ) :
    mercerCoord hM (f - g) j = mercerCoord hM f j - mercerCoord hM g j := by
  simp only [mercerCoord_apply hM]
  split_ifs with hj
  · rw [inner_sub_right, mul_sub]
  · ring

/-- Scalar multiplication compatibility of `mercerCoord`. -/
theorem mercerCoord_smul (hM : MercerRKHS H Q μ φ) (c : ℝ) (f : H) (j : ℕ) :
    mercerCoord hM (c • f) j = c * mercerCoord hM f j := by
  simp only [mercerCoord_apply hM]
  split_ifs with hj
  · rw [real_inner_smul_right]; ring
  · ring

/-- Mercer coordinates of a Mercer basis element `hM.basis j`. -/
@[simp]
theorem mercerCoord_basis (hM : MercerRKHS H Q μ φ) (j : {j : ℕ // 0 < μ j}) (k : ℕ) :
    mercerCoord hM (hM.basis j) k = if k = j.1 then Real.sqrt (μ j.1) else 0 := by
  classical
  rw [mercerCoord_apply]
  by_cases hk : 0 < μ k
  · simp only [hk, ↓reduceDIte, ← hM.basis.repr_apply_apply, hM.basis.repr_self]
    by_cases hkj : k = j.1
    · have heq : (⟨k, hk⟩ : {i : ℕ // 0 < μ i}) = j := Subtype.ext hkj
      rw [heq]; simp [hkj]
    · have hne : (⟨k, hk⟩ : {i : ℕ // 0 < μ i}) ≠ j := fun h ↦ hkj (congrArg Subtype.val h)
      simp [lp.single_apply, Pi.single_eq_of_ne hne, hkj]
  · have hkj : k ≠ j.1 := fun h ↦ hk (h ▸ j.2)
    simp [hk, hkj]

/-- Pointwise Mercer series expansion `HasSum (fun j ↦ mercerCoord hM f j * φ j x) (f x)`. -/
theorem MercerRKHS.hasSum_mercerCoord_mul_eigenfun (hM : MercerRKHS H Q μ φ) (f : H) (x : X) :
    HasSum (fun j : ℕ ↦ mercerCoord hM f j * φ j x) (f x) := by
  have hinner : ⟪f, RKHS.kerFun H x 1⟫_ℝ = f x := by
    rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]
  rw [← hinner]
  refine (hasSum_nat_of_pos_eigenvalue μ
    (hM.basis.hasSum_inner_mul_inner f (RKHS.kerFun H x 1))).congr_fun fun j ↦ ?_
  by_cases hj : 0 < μ j
  · simp only [hj, ↓reduceDIte, mercerCoord_apply]
    have hk : ⟪hM.basis ⟨j, hj⟩, RKHS.kerFun H x 1⟫_ℝ = Real.sqrt (μ j) * φ j x := by
      rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul, hM.basis_eval ⟨j, hj⟩ x]
    rw [real_inner_comm (hM.basis ⟨j, hj⟩) f, hk]; ring
  · simp [hj, mercerCoord_apply]

/-- Pointwise Mercer expansion `f x = ∑' j : ℕ, mercerCoord hM f j * φ j x`. -/
theorem MercerRKHS.apply_eq_tsum (hM : MercerRKHS H Q μ φ) (f : H) (x : X) :
    f x = ∑' j : ℕ, mercerCoord hM f j * φ j x :=
  (hM.hasSum_mercerCoord_mul_eigenfun f x).tsum_eq.symm

/-- Every function `f : H` in a `MercerRKHS` is measurable on `X`. -/
theorem MercerRKHS.measurable_apply (hM : MercerRKHS H Q μ φ) (f : H) :
    Measurable (fun x : X ↦ f x) :=
  measurable_of_tendsto_metrizable (ortho_measurable_partialSum hM.measurable_eigenfun _)
    (tendsto_pi_nhds.mpr fun x ↦ (hM.hasSum_mercerCoord_mul_eigenfun f x).tendsto_sum_nat)

/-- Strong measurability of the feature map `x ↦ RKHS.kerFun H x 1` in `H`. -/
theorem MercerRKHS.stronglyMeasurable_kerFun_one (hM : MercerRKHS H Q μ φ) :
    StronglyMeasurable (fun x : X ↦ RKHS.kerFun H x (1 : ℝ)) := by
  set K : ℕ → X → H := fun N x ↦
    ∑ k ∈ Finset.range N,
      if hk : 0 < μ k then (Real.sqrt (μ k) * φ k x) • hM.basis ⟨k, hk⟩ else 0
  have hK_meas : ∀ N : ℕ, StronglyMeasurable (K N) := by
    intro N
    induction N with
    | zero => simpa [K] using stronglyMeasurable_const
    | succ N ih =>
      have hstep : K (N + 1) = fun x ↦ K N x +
          (if hk : 0 < μ N then (Real.sqrt (μ N) * φ N x) • hM.basis ⟨N, hk⟩ else 0) := by
        ext x; simp [K, Finset.sum_range_succ]
      rw [hstep]
      refine ih.add ?_
      by_cases hk : 0 < μ N
      · simp only [hk, ↓reduceDIte]
        exact (measurable_const.mul (hM.measurable_eigenfun N)).stronglyMeasurable.smul
          stronglyMeasurable_const
      · simp [hk, stronglyMeasurable_const]
  have hK_tendsto : Filter.Tendsto K Filter.atTop (𝓝 (fun x : X ↦ RKHS.kerFun H x (1 : ℝ))) := by
    refine tendsto_pi_nhds.mpr fun x ↦ ?_
    have hsum := hasSum_nat_of_pos_eigenvalue μ (hM.basis.hasSum_repr (RKHS.kerFun H x 1))
    have hcongr : (fun k : ℕ ↦
        if hk : 0 < μ k then (Real.sqrt (μ k) * φ k x) • hM.basis ⟨k, hk⟩ else 0) =
        fun k : ℕ ↦
          if hk : 0 < μ k then hM.basis.repr (RKHS.kerFun H x 1) ⟨k, hk⟩ • hM.basis ⟨k, hk⟩
          else 0 := by
      ext k
      by_cases hk : 0 < μ k
      · simp only [hk, ↓reduceDIte, hM.basis.repr_apply_apply, RKHS.inner_kerFun,
          RCLike.inner_apply, conj_trivial, one_mul, hM.basis_eval ⟨k, hk⟩ x]
      · simp [hk]
    simpa only [K, hcongr] using hsum.tendsto_sum_nat
  exact stronglyMeasurable_of_tendsto Filter.atTop hK_meas hK_tendsto

/-- Pointwise Mercer series expansion of the reproducing kernel:
`HasSum (fun j : ℕ ↦ μ j * φ j x * φ j x') (RKHS.kernel H x x' 1)`. -/
theorem MercerRKHS.hasSum_kernel_apply_one (hM : MercerRKHS H Q μ φ) (x x' : X) :
    HasSum (fun j : ℕ ↦ μ j * φ j x * φ j x') (RKHS.kernel H x x' 1) := by
  have hker : RKHS.kernel H x x' 1 = ⟪RKHS.kerFun H x' 1, RKHS.kerFun H x 1⟫_ℝ := by
    simp [RCLike.inner_apply]
  rw [hker]
  refine (hasSum_nat_of_pos_eigenvalue μ
    (hM.basis.hasSum_inner_mul_inner (RKHS.kerFun H x' 1) (RKHS.kerFun H x 1))).congr_fun
    fun j ↦ ?_
  by_cases hj : 0 < μ j
  · simp only [hj, ↓reduceDIte]
    have h1 : ⟪RKHS.kerFun H x' 1, hM.basis ⟨j, hj⟩⟫_ℝ = Real.sqrt (μ j) * φ j x' := by
      rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, hM.basis_eval ⟨j, hj⟩ x']
    have h2 : ⟪hM.basis ⟨j, hj⟩, RKHS.kerFun H x 1⟫_ℝ = Real.sqrt (μ j) * φ j x := by
      rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul, hM.basis_eval ⟨j, hj⟩ x]
    rw [h1, h2]
    calc μ j * φ j x * φ j x'
        = (Real.sqrt (μ j) * Real.sqrt (μ j)) * φ j x * φ j x' := by
          rw [Real.mul_self_sqrt hj.le]
      _ = (Real.sqrt (μ j) * φ j x') * (Real.sqrt (μ j) * φ j x) := by ring
  · have hμ0 : μ j = 0 := le_antisymm (not_lt.mp hj) (hM.mercer_eigenvalues.nonneg j)
    simp [hμ0]

/-- Mercer eigen-expansion of the reproducing kernel:
`RKHS.kernel H x x' 1 = ∑' j : ℕ, μ j * φ j x * φ j x'`. -/
theorem MercerRKHS.kernel_apply_one_eq_tsum (hM : MercerRKHS H Q μ φ) (x x' : X) :
    RKHS.kernel H x x' 1 = ∑' j : ℕ, μ j * φ j x * φ j x' :=
  (hM.hasSum_kernel_apply_one x x').tsum_eq.symm

/-! ### 2. RKHS Norm, Mercer Ellipsoid, and $L^2(Q)$ Parseval Identities -/

/-- Weighted squared Mercer coordinate series converges to `‖f‖ ^ 2`. -/
theorem MercerRKHS.hasSum_mercerCoord_sq_div (hM : MercerRKHS H Q μ φ) (f : H) :
    HasSum (fun j : ℕ ↦ (mercerCoord hM f j) ^ 2 / μ j) (‖f‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq f]
  refine (hasSum_nat_of_pos_eigenvalue μ (hM.basis.hasSum_inner_mul_inner f f)).congr_fun
    fun j ↦ ?_
  by_cases hj : 0 < μ j
  · simp only [hj, ↓reduceDIte, mercerCoord_apply]
    rw [real_inner_comm f (hM.basis ⟨j, hj⟩), mul_pow, Real.sq_sqrt hj.le,
      mul_div_cancel_left₀ _ hj.ne', sq]
  · simp [hj, mercerCoord_apply]

/-- Summability of `(mercerCoord hM f j)^2 / μ j`. -/
theorem MercerRKHS.summable_mercerCoord_sq_div (hM : MercerRKHS H Q μ φ) (f : H) :
    Summable (fun j : ℕ ↦ (mercerCoord hM f j) ^ 2 / μ j) :=
  (hM.hasSum_mercerCoord_sq_div f).summable

/-- Squared RKHS norm in terms of Mercer coordinates:
`‖f‖ ^ 2 = RKHS.mercerNormSqSeq μ (mercerCoord hM f)`. -/
theorem MercerRKHS.norm_sq_eq_mercerNormSqSeq (hM : MercerRKHS H Q μ φ) (f : H) :
    ‖f‖ ^ 2 = RKHS.mercerNormSqSeq μ (mercerCoord hM f) := by
  rw [RKHS.mercerNormSqSeq_def]
  exact (hM.hasSum_mercerCoord_sq_div f).tsum_eq.symm

/-- Membership of `mercerCoord hM f` in the radius-`R` Mercer ellipsoid is equivalent to
`‖f‖ ≤ R` for `0 ≤ R`. -/
theorem MercerRKHS.inMercerEllipsoid_mercerCoord_iff (hM : MercerRKHS H Q μ φ)
    {R : ℝ} (hR : 0 ≤ R) (f : H) :
    RKHS.InMercerEllipsoid μ R (mercerCoord hM f) ↔ ‖f‖ ≤ R := by
  rw [RKHS.inMercerEllipsoid_def, (hM.hasSum_mercerCoord_sq_div f).tsum_eq]
  have hzero : ∀ k : ℕ, μ k = 0 → mercerCoord hM f k = 0 := fun k hk ↦ by
    simp [mercerCoord_apply, hk]
  refine ⟨fun ⟨_, _, _, hle⟩ ↦ by nlinarith [norm_nonneg f],
    fun hle ↦ ⟨hR, hzero, hM.summable_mercerCoord_sq_div f,
      pow_le_pow_left₀ (norm_nonneg f) hle 2⟩⟩

/-- Summability of squared Mercer coordinates `(mercerCoord hM f j)^2`. -/
theorem MercerRKHS.summable_mercerCoord_sq (hM : MercerRKHS H Q μ φ) (f : H) :
    Summable (fun j : ℕ ↦ (mercerCoord hM f j) ^ 2) :=
  RKHS.summable_sq_of_inMercerEllipsoid hM.mercer_eigenvalues
    ((hM.inMercerEllipsoid_mercerCoord_iff (norm_nonneg f) f).mpr le_rfl)

/-- Every function `f : H` in a `MercerRKHS` is square-integrable with respect to `Q`. -/
theorem MercerRKHS.integrable_sq_apply (hM : MercerRKHS H Q μ φ) (f : H) :
    Integrable (fun x ↦ (f x) ^ 2) Q :=
  (ortho_integrable_sq_and_tendsto hM.measurable_eigenfun hM.integrable_eigenfun_sq
    hM.orthonormal_eigenfun (hM.summable_mercerCoord_sq f)
    (hM.hasSum_mercerCoord_mul_eigenfun f)).2.1

/-- Mercer coordinate as an $L^2(Q)$ inner product:
`mercerCoord hM f j = ∫ x, f x * φ j x ∂Q`. -/
theorem MercerRKHS.mercerCoord_eq_integral (hM : MercerRKHS H Q μ φ) (f : H) (j : ℕ) :
    mercerCoord hM f j = ∫ x, f x * φ j x ∂Q :=
  ortho_coord_eq_integral hM.measurable_eigenfun hM.integrable_eigenfun_sq
    hM.orthonormal_eigenfun (hM.summable_mercerCoord_sq f)
    (hM.hasSum_mercerCoord_mul_eigenfun f) j

/-- Parseval identity in $L^2(Q)$ for a single RKHS function:
`l2ErrorSq Q h 0 = RKHS.l2NormSqSeq (mercerCoord hM h)`. -/
theorem MercerRKHS.l2ErrorSq_zero_eq_l2NormSqSeq (hM : MercerRKHS H Q μ φ) (h : H) :
    l2ErrorSq Q h 0 = RKHS.l2NormSqSeq (mercerCoord hM h) := by
  rw [l2ErrorSq_zero_right, RKHS.l2NormSqSeq_def]
  exact ortho_parseval_sq hM.measurable_eigenfun hM.integrable_eigenfun_sq
    hM.orthonormal_eigenfun (hM.summable_mercerCoord_sq h)
    (hM.hasSum_mercerCoord_mul_eigenfun h)

/-- Parseval identity in $L^2(Q)$ for two RKHS functions:
`l2ErrorSq Q f g = RKHS.l2NormSqSeq (fun j ↦ mercerCoord hM f j - mercerCoord hM g j)`. -/
theorem MercerRKHS.l2ErrorSq_eq_l2NormSqSeq (hM : MercerRKHS H Q μ φ) (f g : H) :
    l2ErrorSq Q f g = RKHS.l2NormSqSeq (fun j ↦ mercerCoord hM f j - mercerCoord hM g j) := by
  have heq : l2ErrorSq Q f g = l2ErrorSq Q (fun x ↦ (f - g) x) 0 := by
    rw [l2ErrorSq_def, l2ErrorSq_def]
    congr 1; ext x; simp
  rw [heq, hM.l2ErrorSq_zero_eq_l2NormSqSeq (f - g)]
  congr 1; ext j; exact mercerCoord_sub hM f g j

/-! ### 3. Target and Source Covariance Operators on `H` -/

private def eigenvalueBoundedSeq (hM : MercerRKHS H Q μ φ) :
    lp (fun _ : {j : ℕ // 0 < μ j} ↦ ℝ) ∞ :=
  ⟨fun j ↦ μ j.1, memℓp_infty ⟨μ 0, by
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (hM.mercer_eigenvalues.nonneg j.1)]
    exact hM.mercer_eigenvalues.le_zero j.1⟩⟩

/-- Target covariance operator $\Sigma_Q : H \to_L H$ acting diagonally with eigenvalues
$(\mu_j)_{\mu_j > 0}$ along `hM.basis`. -/
def MercerRKHS.targetCovOp (hM : MercerRKHS H Q μ φ) : H →L[ℝ] H :=
  hM.basis.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := (2 : ℝ≥0∞)) (eigenvalueBoundedSeq hM)).comp
      hM.basis.repr.toLinearIsometry.toContinuousLinearMap)

/-- Coordinate action of `targetCovOp` in `hM.basis.repr`. -/
theorem MercerRKHS.targetCovOp_repr_apply (hM : MercerRKHS H Q μ φ) (f : H)
    (j : {j : ℕ // 0 < μ j}) :
    hM.basis.repr (hM.targetCovOp f) j = μ j.1 * hM.basis.repr f j := by
  dsimp [MercerRKHS.targetCovOp]
  rw [hM.basis.repr.apply_symm_apply]
  simp [eigenvalueBoundedSeq]

/-- Diagonal action of `targetCovOp` on each basis vector `hM.basis j`. -/
@[simp]
theorem MercerRKHS.targetCovOp_basis (hM : MercerRKHS H Q μ φ) (j : {j : ℕ // 0 < μ j}) :
    hM.targetCovOp (hM.basis j) = (μ j.1) • hM.basis j := by
  classical
  apply hM.basis.repr.injective
  ext k
  rw [hM.targetCovOp_repr_apply (hM.basis j) k, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, hM.basis.repr_self]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [lp.single_apply, Pi.single_eq_of_ne hkj]

/-- Quadratic form of `targetCovOp` equals squared $L^2(Q)$ norm:
`⟪hM.targetCovOp f, f⟫_ℝ = l2ErrorSq Q f 0`. -/
theorem MercerRKHS.inner_targetCovOp_self (hM : MercerRKHS H Q μ φ) (f : H) :
    ⟪hM.targetCovOp f, f⟫_ℝ = l2ErrorSq Q f 0 := by
  rw [hM.l2ErrorSq_zero_eq_l2NormSqSeq f, RKHS.l2NormSqSeq_def,
    ← hM.basis.repr.inner_map_map (hM.targetCovOp f) f]
  have hinner : HasSum (fun j : {j : ℕ // 0 < μ j} ↦
      hM.basis.repr (hM.targetCovOp f) j * hM.basis.repr f j)
      ⟪hM.basis.repr (hM.targetCovOp f), hM.basis.repr f⟫_ℝ := by
    simpa [RCLike.inner_apply, mul_comm] using
      lp.hasSum_inner (𝕜 := ℝ) (hM.basis.repr (hM.targetCovOp f)) (hM.basis.repr f)
  refine ((hasSum_nat_of_pos_eigenvalue μ hinner).congr_fun fun k ↦ ?_).tsum_eq.symm
  by_cases hk : 0 < μ k
  · simp only [hk, ↓reduceDIte, hM.targetCovOp_repr_apply f ⟨k, hk⟩, mercerCoord_apply,
      hM.basis.repr_apply_apply]
    rw [mul_pow, Real.sq_sqrt hk.le]; ring
  · simp [hk, mercerCoord_apply]

/-- `targetCovOp` is self-adjoint on `H`. -/
theorem MercerRKHS.isSelfAdjoint_targetCovOp (hM : MercerRKHS H Q μ φ) :
    IsSelfAdjoint hM.targetCovOp := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪hM.targetCovOp x, y⟫_ℝ = ⟪x, hM.targetCovOp y⟫_ℝ
  rw [← hM.basis.repr.inner_map_map (hM.targetCovOp x) y,
    ← hM.basis.repr.inner_map_map x (hM.targetCovOp y), lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, hM.targetCovOp_repr_apply]; ring

/-- `targetCovOp` is a positive operator on `H`. -/
theorem MercerRKHS.isPositive_targetCovOp (hM : MercerRKHS H Q μ φ) :
    hM.targetCovOp.IsPositive := by
  rw [isPositive_def']
  refine ⟨hM.isSelfAdjoint_targetCovOp, fun f ↦ ?_⟩
  rw [reApplyInnerSelf_apply, RCLike.re_to_real, hM.inner_targetCovOp_self]
  exact l2ErrorSq_nonneg Q f 0

/-- Loewner nonnegativity `0 ≤ hM.targetCovOp`. -/
theorem MercerRKHS.nonneg_targetCovOp (hM : MercerRKHS H Q μ φ) :
    0 ≤ hM.targetCovOp :=
  nonneg_iff_isPositive.mpr hM.isPositive_targetCovOp

private lemma summable_subtype_eigenvalues (hM : MercerRKHS H Q μ φ) :
    Summable (fun j : {j : ℕ // 0 < μ j} ↦ μ j.1) :=
  hM.mercer_eigenvalues.summable.comp_injective Subtype.val_injective

/-- `targetCovOp` is trace-class (`nuclearENorm < ⊤`). -/
theorem MercerRKHS.nuclearENorm_targetCovOp_lt_top (hM : MercerRKHS H Q μ φ) :
    hM.targetCovOp.nuclearENorm < ⊤ :=
  (ContinuousLinearMap.operatorTrace_diag_eq_tsum hM.basis hM.targetCovOp_basis
    (fun j ↦ j.2.le) (summable_subtype_eigenvalues hM)).1

/-- Exact trace identity `(hM.targetCovOp).operatorTrace = ∑' j : ℕ, μ j`. -/
theorem MercerRKHS.operatorTrace_targetCovOp (hM : MercerRKHS H Q μ φ) :
    hM.targetCovOp.operatorTrace = ∑' j : ℕ, μ j := by
  rw [(ContinuousLinearMap.operatorTrace_diag_eq_tsum hM.basis hM.targetCovOp_basis
    (fun j ↦ j.2.le) (summable_subtype_eigenvalues hM)).2]
  refine ((hasSum_nat_of_pos_eigenvalue μ (summable_subtype_eigenvalues hM).hasSum).congr_fun
    fun k ↦ ?_).tsum_eq.symm
  by_cases hk : 0 < μ k
  · simp [hk]
  · exact (le_antisymm (not_lt.mp hk) (hM.mercer_eigenvalues.nonneg k)) ▸ by simp

/-- Squared norm under `CFC.sqrt hM.targetCovOp` equals `l2ErrorSq Q f 0`. -/
theorem MercerRKHS.norm_cfcSqrt_targetCovOp_sq (hM : MercerRKHS H Q μ φ) (f : H) :
    ‖CFC.sqrt hM.targetCovOp f‖ ^ 2 = l2ErrorSq Q f 0 := by
  have hsa : IsSelfAdjoint (CFC.sqrt hM.targetCovOp) :=
    (CFC.sqrt_nonneg hM.targetCovOp).isSelfAdjoint
  have hsym : ⟪CFC.sqrt hM.targetCovOp f, CFC.sqrt hM.targetCovOp f⟫_ℝ =
      ⟪CFC.sqrt hM.targetCovOp (CFC.sqrt hM.targetCovOp f), f⟫_ℝ :=
    (isSelfAdjoint_iff_isSymmetric.mp hsa (CFC.sqrt hM.targetCovOp f) f).symm
  rw [← real_inner_self_eq_norm_sq, hsym, ← ContinuousLinearMap.comp_apply,
    cfcSqrt_comp_cfcSqrt hM.nonneg_targetCovOp, hM.inner_targetCovOp_self]

/-- Squared norm of `CFC.sqrt hM.targetCovOp (f - g)` equals `l2ErrorSq Q f g`. -/
theorem MercerRKHS.norm_cfcSqrt_targetCovOp_sub_sq (hM : MercerRKHS H Q μ φ) (f g : H) :
    ‖CFC.sqrt hM.targetCovOp (f - g)‖ ^ 2 = l2ErrorSq Q f g := by
  rw [hM.norm_cfcSqrt_targetCovOp_sq (f - g)]
  simp [l2ErrorSq_def]

/-- Continuity of `f ↦ l2ErrorSq Q f g` on `H` under `MercerRKHS`. -/
theorem MercerRKHS.continuous_l2ErrorSq_left (hM : MercerRKHS H Q μ φ) (g : H) :
    Continuous (fun f : H ↦ l2ErrorSq Q f g) := by
  have heq : (fun f : H ↦ l2ErrorSq Q f g) =
      fun f : H ↦ ‖CFC.sqrt hM.targetCovOp (f - g)‖ ^ 2 := by
    ext f; exact (hM.norm_cfcSqrt_targetCovOp_sub_sq f g).symm
  rw [heq]
  exact ((continuous_pow 2).comp continuous_norm).comp
    ((CFC.sqrt hM.targetCovOp).continuous.comp (continuous_sub_right g))

/-- Exact resolvent trace identity for `targetCovOp` across all `j : ℕ`:
`Tr(M^{1/2} (c • M + lam • 1)⁻¹ M^{1/2}) = ∑' j : ℕ, μ j / (c * μ j + lam)`. -/
theorem MercerRKHS.operatorTrace_targetCovOp_resolvent (hM : MercerRKHS H Q μ φ)
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hcM : (c • hM.targetCovOp).IsPositive) :
    (CFC.sqrt hM.targetCovOp ∘L
        (posAddSmulEquiv (c • hM.targetCovOp) hcM hlam).symm.toContinuousLinearMap ∘L
        CFC.sqrt hM.targetCovOp).operatorTrace =
      ∑' j : ℕ, μ j / (c * μ j + lam) := by
  rw [ContinuousLinearMap.operatorTrace_diag_posAddSmulEquiv_symm hM.basis hM.targetCovOp_basis
    (fun j ↦ j.2.le) (summable_subtype_eigenvalues hM) hc hlam hcM]
  have hsub_sum : Summable (fun j : {j : ℕ // 0 < μ j} ↦ μ j.1 / (c * μ j.1 + lam)) := by
    refine Summable.of_nonneg_of_le (fun j ↦ by have := j.2; positivity)
      (fun j ↦ ?_) ((summable_subtype_eigenvalues hM).mul_right lam⁻¹)
    have hden : lam ≤ c * μ j.1 + lam := by have := j.2; nlinarith
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hlam hden) j.2.le
  refine ((hasSum_nat_of_pos_eigenvalue μ hsub_sum.hasSum).congr_fun fun k ↦ ?_).tsum_eq.symm
  by_cases hk : 0 < μ k
  · simp [hk]
  · have hμ0 : μ k = 0 := le_antisymm (not_lt.mp hk) (hM.mercer_eigenvalues.nonneg k)
    simp [hμ0]

/-- Under `IsKappaBoundedKernel H κ` and `[IsProbabilityMeasure Q]`, the eigenvalue trace
satisfies `(∑' j : ℕ, μ j) ≤ κ ^ 2`. -/
theorem MercerRKHS.tsum_eigenvalues_le_sq_of_isKappaBoundedKernel [IsProbabilityMeasure Q]
    (hM : MercerRKHS H Q μ φ) {κ : ℝ} (hκ : IsKappaBoundedKernel H κ) :
    (∑' j : ℕ, μ j) ≤ κ ^ 2 := by
  have hlint_le : (∫⁻ x, (∑' j : ℕ, ENNReal.ofReal (μ j * (φ j x) ^ 2)) ∂Q) ≤
      ENNReal.ofReal (κ ^ 2) := by
    calc ∫⁻ x, (∑' j : ℕ, ENNReal.ofReal (μ j * (φ j x) ^ 2)) ∂Q
        = ∫⁻ x, ENNReal.ofReal (RKHS.kernel H x x 1) ∂Q := by
          refine lintegral_congr fun x ↦ ?_
          have hsum_sq : HasSum (fun j : ℕ ↦ μ j * (φ j x) ^ 2) (RKHS.kernel H x x 1) :=
            (hM.hasSum_kernel_apply_one x x).congr_fun fun j ↦ by ring
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ mul_nonneg (hM.mercer_eigenvalues.nonneg j) (sq_nonneg _))
            hsum_sq.summable, hsum_sq.tsum_eq]
      _ ≤ ∫⁻ _, ENNReal.ofReal (κ ^ 2) ∂Q :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hκ.kernel_diag_le x)
      _ = ENNReal.ofReal (κ ^ 2) := by simp
  rw [lintegral_tsum (f := fun j x ↦ ENNReal.ofReal (μ j * (φ j x) ^ 2)) fun j ↦
    ((measurable_const.mul ((hM.measurable_eigenfun j).pow_const 2)).ennreal_ofReal).aemeasurable]
    at hlint_le
  have hterm (j : ℕ) : ∫⁻ x, ENNReal.ofReal (μ j * (φ j x) ^ 2) ∂Q = ENNReal.ofReal (μ j) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hM.integrable_eigenfun_sq j).const_mul (μ j))
      (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (hM.mercer_eigenvalues.nonneg j) (sq_nonneg _)),
      integral_const_mul]
    have h1 : ∫ x, (φ j x) ^ 2 ∂Q = 1 := by simpa [sq] using hM.orthonormal_eigenfun j j
    rw [h1, mul_one]
  simp_rw [hterm] at hlint_le
  rw [← ENNReal.ofReal_tsum_of_nonneg hM.mercer_eigenvalues.nonneg
    hM.mercer_eigenvalues.summable] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg κ)).mp hlint_le

/-- `1`-uniformly bounded eigenfunctions with `(∑' j : ℕ, μ j) ≤ κ ^ 2` (`0 < κ`) imply
`IsKappaBoundedKernel H κ`. -/
theorem MercerRKHS.isKappaBoundedKernel_of_isEigenfunBounded (hM : MercerRKHS H Q μ φ)
    (hφ : IsEigenfunBounded φ) {κ : ℝ} (hκ_pos : 0 < κ) (hsum : (∑' j : ℕ, μ j) ≤ κ ^ 2) :
    IsKappaBoundedKernel H κ := by
  refine ⟨hκ_pos, fun x ↦ ?_⟩
  rw [hM.kernel_apply_one_eq_tsum x x]
  have hle_j (j : ℕ) : μ j * φ j x * φ j x ≤ μ j := by
    have habs : (φ j x) ^ 2 ≤ 1 := by
      calc (φ j x) ^ 2 = |φ j x| ^ 2 := (sq_abs _).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ((isEigenfunBounded_iff φ).mp hφ j x) 2
        _ = 1 := one_pow 2
    nlinarith [hM.mercer_eigenvalues.nonneg j]
  have hsum_x : Summable (fun j : ℕ ↦ μ j * φ j x * φ j x) :=
    Summable.of_nonneg_of_le
      (fun j ↦ by nlinarith [hM.mercer_eigenvalues.nonneg j, sq_nonneg (φ j x)])
      hle_j hM.mercer_eigenvalues.summable
  exact (hsum_x.tsum_le_tsum hle_j hM.mercer_eigenvalues.summable).trans hsum

/-- Bochner integrability of the rank-one feature operator `x ↦ (kerFun H x).comp (eval H x)`
against any probability measure `P` under `MercerRKHS` and `IsKappaBoundedKernel`. -/
theorem MercerRKHS.integrable_rankOne_kerFun_of_isKappaBoundedKernel (hM : MercerRKHS H Q μ φ)
    {P : Measure X} [IsProbabilityMeasure P] {κ : ℝ} (hκ : IsKappaBoundedKernel H κ) :
    Integrable (fun x : X ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)) P := by
  let rankOneMap : H → (H →L[ℝ] H) := fun k ↦ ContinuousLinearMap.smulRight (innerSL ℝ k) k
  have hcont : Continuous rankOneMap :=
    (ContinuousLinearMap.smulRightL ℝ H H).continuous₂.comp
      ((innerSL ℝ (E := H)).continuous.prodMk continuous_id)
  have heq : (fun x : X ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)) =
      fun x : X ↦ rankOneMap (RKHS.kerFun H x 1) := by
    ext x u
    simp only [ContinuousLinearMap.comp_apply, RKHS.eval_apply, rankOneMap,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    have hu : u x = ⟪RKHS.kerFun H x 1, u⟫_ℝ := by
      rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
    have hsmul : RKHS.kerFun H x (u x) = (u x) • RKHS.kerFun H x 1 := by
      conv_lhs => rw [show u x = (u x) • (1 : ℝ) by simp]
      exact (RKHS.kerFun H x).map_smul (u x) 1
    rw [hsmul, hu]
  have hsm : StronglyMeasurable (fun x : X ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)) := by
    rw [heq]; exact hcont.comp_stronglyMeasurable hM.stronglyMeasurable_kerFun_one
  refine Integrable.of_bound hsm.aestronglyMeasurable (κ ^ 2)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [congrFun heq x]; dsimp only [rankOneMap]
  refine (ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖RKHS.kerFun H x 1‖) fun u ↦ ?_).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hκ.norm_kerFun_one_le x) 2)
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, innerSL_apply_apply]
  calc |⟪RKHS.kerFun H x 1, u⟫_ℝ| * ‖RKHS.kerFun H x 1‖
      ≤ (‖RKHS.kerFun H x 1‖ * ‖u‖) * ‖RKHS.kerFun H x 1‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖RKHS.kerFun H x 1‖ ^ 2 * ‖u‖ := by ring

end MercerAPI

/-! ### 4. Canonical `MercerSpace` Construction from `(Q, μ, φ)` -/

/-- Pre-RKHS Mercer system `(Q, μ, φ)` consisting of a Mercer eigenvalue sequence `μ`, measurable
square-integrable `L^2(Q)`-orthonormal functions `φ`, and pointwise summable diagonal
`∑_j μ_j φ_j(x)^2 < ∞`. -/
structure MercerSystem {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (μ : ℕ → ℝ) (φ : ℕ → X → ℝ) : Prop where
  mercer_eigenvalues : RKHS.IsMercerEigenvalueSeq μ
  measurable_eigenfun : ∀ j : ℕ, Measurable (φ j)
  integrable_eigenfun_sq : ∀ j : ℕ, Integrable (fun x ↦ (φ j x) ^ 2) Q
  orthonormal_eigenfun : ∀ j k : ℕ, ∫ x, φ j x * φ k x ∂Q = if j = k then 1 else 0
  summable_pointwise : ∀ x : X, Summable (fun j : ℕ ↦ μ j * (φ j x) ^ 2)

/-- Characterization of `MercerSystem`. -/
theorem mercerSystem_iff {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (μ : ℕ → ℝ) (φ : ℕ → X → ℝ) :
    MercerSystem Q μ φ ↔
      RKHS.IsMercerEigenvalueSeq μ ∧
        (∀ j : ℕ, Measurable (φ j)) ∧
        (∀ j : ℕ, Integrable (fun x ↦ (φ j x) ^ 2) Q) ∧
        (∀ j k : ℕ, ∫ x, φ j x * φ k x ∂Q = if j = k then 1 else 0) ∧
        (∀ x : X, Summable (fun j : ℕ ↦ μ j * (φ j x) ^ 2)) :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- Convenience constructor building `MercerSystem Q μ φ` on a probability space `Q` from a
uniform eigenfunction bound `∀ j x, |φ j x| ≤ C`. -/
theorem MercerSystem.of_bounded {X : Type*} [MeasurableSpace X]
    {Q : Measure X} [IsProbabilityMeasure Q] {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} {C : ℝ}
    (hμ : RKHS.IsMercerEigenvalueSeq μ)
    (hmeas : ∀ j : ℕ, Measurable (φ j))
    (hortho : ∀ j k : ℕ, ∫ x, φ j x * φ k x ∂Q = if j = k then 1 else 0)
    (hbdd : ∀ (j : ℕ) (x : X), |φ j x| ≤ C) :
    MercerSystem Q μ φ := by
  have hC : ∀ (j : ℕ) (x : X), (φ j x) ^ 2 ≤ C ^ 2 := fun j x ↦ by
    calc (φ j x) ^ 2 = |φ j x| ^ 2 := (sq_abs _).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbdd j x) 2
  refine ⟨hμ, hmeas, fun j ↦ ?_, hortho, fun x ↦ ?_⟩
  · refine Integrable.of_bound ((hmeas j).pow_const 2).aestronglyMeasurable (C ^ 2)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hC j x
  · exact Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (hμ.nonneg j) (sq_nonneg _))
      (fun j ↦ mul_le_mul_of_nonneg_left (hC j x) (hμ.nonneg j))
      (hμ.summable.mul_right (C ^ 2))

/-- Canonical Mercer Hilbert space associated to `S : MercerSystem Q μ φ`, realized as a dedicated
carrier wrapping `ℓ^2({j : ℕ // 0 < μ j}, ℝ)`. -/
@[ext]
structure MercerSpace {X : Type*} [MeasurableSpace X] {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}
    (_S : MercerSystem Q μ φ) where
  /-- Construct an element of `MercerSpace S` from its `ℓ^2` coordinate vector. -/
  ofLp ::
  /-- Underlying `ℓ^2({j : ℕ // 0 < μ j}, ℝ)` coordinate vector. -/
  toLp : lp (fun _ : {j : ℕ // 0 < μ j} ↦ ℝ) 2

section MercerSpaceInstances

variable {X : Type*} [MeasurableSpace X] {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}
  (S : MercerSystem Q μ φ)

/-- Zero vector in `MercerSpace S`. -/
instance instZeroMercerSpace : Zero (MercerSpace S) := ⟨⟨0⟩⟩
/-- Vector addition on `MercerSpace S`. -/
instance instAddMercerSpace : Add (MercerSpace S) := ⟨fun a b ↦ ⟨a.toLp + b.toLp⟩⟩
/-- Vector negation on `MercerSpace S`. -/
instance instNegMercerSpace : Neg (MercerSpace S) := ⟨fun a ↦ ⟨-a.toLp⟩⟩
/-- Vector subtraction on `MercerSpace S`. -/
instance instSubMercerSpace : Sub (MercerSpace S) := ⟨fun a b ↦ ⟨a.toLp - b.toLp⟩⟩
/-- Natural-number scalar multiplication on `MercerSpace S`. -/
instance instSMulNatMercerSpace : SMul ℕ (MercerSpace S) := ⟨fun n a ↦ ⟨n • a.toLp⟩⟩
/-- Integer scalar multiplication on `MercerSpace S`. -/
instance instSMulIntMercerSpace : SMul ℤ (MercerSpace S) := ⟨fun z a ↦ ⟨z • a.toLp⟩⟩
/-- Real scalar multiplication on `MercerSpace S`. -/
instance instSMulRealMercerSpace : SMul ℝ (MercerSpace S) := ⟨fun c a ↦ ⟨c • a.toLp⟩⟩

/-- Additive commutative group structure on `MercerSpace S`. -/
instance instAddCommGroupMercerSpace : AddCommGroup (MercerSpace S) where
  add_assoc a b c := MercerSpace.ext (add_assoc a.toLp b.toLp c.toLp)
  zero_add a := MercerSpace.ext (zero_add a.toLp)
  add_zero a := MercerSpace.ext (add_zero a.toLp)
  nsmul n a := n • a
  nsmul_zero a := MercerSpace.ext (zero_smul ℕ a.toLp)
  nsmul_succ n a := MercerSpace.ext (succ_nsmul a.toLp n)
  zsmul z a := z • a
  zsmul_zero' a := MercerSpace.ext (zero_smul ℤ a.toLp)
  zsmul_succ' n a := MercerSpace.ext (SubNegMonoid.zsmul_succ' n a.toLp)
  zsmul_neg' n a := MercerSpace.ext (SubNegMonoid.zsmul_neg' n a.toLp)
  neg_add_cancel a := MercerSpace.ext (neg_add_cancel a.toLp)
  add_comm a b := MercerSpace.ext (add_comm a.toLp b.toLp)
  sub_eq_add_neg a b := MercerSpace.ext (sub_eq_add_neg a.toLp b.toLp)

/-- Real module structure on `MercerSpace S`. -/
instance instModuleRealMercerSpace : Module ℝ (MercerSpace S) where
  one_smul a := MercerSpace.ext (one_smul ℝ a.toLp)
  mul_smul c d a := MercerSpace.ext (mul_smul c d a.toLp)
  smul_zero c := MercerSpace.ext (smul_zero c)
  smul_add c a b := MercerSpace.ext (smul_add c a.toLp b.toLp)
  add_smul c d a := MercerSpace.ext (add_smul c d a.toLp)
  zero_smul a := MercerSpace.ext (zero_smul ℝ a.toLp)

/-- Norm on `MercerSpace S` inherited from `ℓ^2`. -/
instance instNormMercerSpace : Norm (MercerSpace S) := ⟨fun a ↦ ‖a.toLp‖⟩

/-- Norm on `MercerSpace S` equals the `ℓ^2` norm of `a.toLp`. -/
theorem MercerSpace.norm_def (a : MercerSpace S) : ‖a‖ = ‖a.toLp‖ := by rfl

/-- `NormedSpace.Core ℝ` witness for `MercerSpace S`. -/
theorem MercerSpace.normedCore : NormedSpace.Core ℝ (MercerSpace S) where
  norm_nonneg a := norm_nonneg a.toLp
  norm_eq_zero_iff a := by
    rw [MercerSpace.norm_def, norm_eq_zero]
    exact ⟨MercerSpace.ext, fun h ↦ by rw [h]; rfl⟩
  norm_smul c a := norm_smul c a.toLp
  norm_triangle a b := norm_add_le a.toLp b.toLp

/-- Normed additive commutative group structure on `MercerSpace S`. -/
instance instNormedAddCommGroupMercerSpace : NormedAddCommGroup (MercerSpace S) :=
  NormedAddCommGroup.ofCore (MercerSpace.normedCore S)

/-- Real normed space structure on `MercerSpace S`. -/
instance instNormedSpaceMercerSpace : NormedSpace ℝ (MercerSpace S) :=
  NormedSpace.ofCore (MercerSpace.normedCore S)

/-- Real inner product on `MercerSpace S` inherited from `ℓ^2`. -/
instance instInnerMercerSpace : Inner ℝ (MercerSpace S) := ⟨fun a b ↦ ⟪a.toLp, b.toLp⟫_ℝ⟩

/-- Inner product on `MercerSpace S` equals the `ℓ^2` inner product of `.toLp`. -/
theorem MercerSpace.inner_def (a b : MercerSpace S) : ⟪a, b⟫_ℝ = ⟪a.toLp, b.toLp⟫_ℝ := by rfl

/-- Real inner product space structure on `MercerSpace S`. -/
instance instInnerProductSpaceMercerSpace : InnerProductSpace ℝ (MercerSpace S) :=
  { instNormedSpaceMercerSpace S with
    norm_sq_eq_re_inner := fun a ↦ norm_sq_eq_re_inner (𝕜 := ℝ) a.toLp
    conj_inner_symm := fun a b ↦ inner_conj_symm (𝕜 := ℝ) a.toLp b.toLp
    add_left := fun a b c ↦ inner_add_left a.toLp b.toLp c.toLp
    smul_left := fun a b r ↦ inner_smul_left (𝕜 := ℝ) a.toLp b.toLp r }

/-- Linear isometric equivalence between `MercerSpace S` and `ℓ^2({j : ℕ // 0 < μ j}, ℝ)`. -/
def MercerSpace.toLpEquiv :
    MercerSpace S ≃ₗᵢ[ℝ] lp (fun _ : {j : ℕ // 0 < μ j} ↦ ℝ) 2 where
  toFun := MercerSpace.toLp
  invFun := MercerSpace.ofLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- Forward application of `MercerSpace.toLpEquiv`. -/
@[simp]
theorem MercerSpace.toLpEquiv_apply (a : MercerSpace S) :
    MercerSpace.toLpEquiv S a = a.toLp := by rfl

/-- Inverse application of `MercerSpace.toLpEquiv`. -/
@[simp]
theorem MercerSpace.toLpEquiv_symm_apply (x : lp (fun _ : {j : ℕ // 0 < μ j} ↦ ℝ) 2) :
    (MercerSpace.toLpEquiv S).symm x = ⟨x⟩ := by rfl

/-- Completeness of `MercerSpace S` as a real Hilbert space. -/
instance instCompleteSpaceMercerSpace : CompleteSpace (MercerSpace S) :=
  (MercerSpace.toLpEquiv S).toIsometryEquiv.completeSpace

/-- Feature vector `(√(μ_j) φ_j(x))_{μ_j > 0}` in `ℓ^2({j : ℕ // 0 < μ j}, ℝ)`. -/
def MercerSystem.featureLp (x : X) : lp (fun _ : {j : ℕ // 0 < μ j} ↦ ℝ) 2 :=
  ⟨fun j ↦ Real.sqrt (μ j.1) * φ j.1 x,
    memℓp_gen (((S.summable_pointwise x).comp_injective Subtype.val_injective).congr fun j ↦ by
      simp only [Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
        sq_abs, mul_pow, Real.sq_sqrt j.2.le])⟩

/-- Continuous linear evaluation embedding `MercerSpace S →L[ℝ] (X → ℝ)`. -/
def MercerSystem.evalCLM : MercerSpace S →L[ℝ] (X → ℝ) :=
  ContinuousLinearMap.pi fun x : X ↦
    (innerSL ℝ (S.featureLp x)).comp
      (MercerSpace.toLpEquiv S).toLinearIsometry.toContinuousLinearMap

private lemma mercerEvalCLM_hasSum (f : MercerSpace S) (x : X) :
    HasSum (fun k : ℕ ↦
      (if hk : 0 < μ k then f.toLp ⟨k, hk⟩ * Real.sqrt (μ k) else 0) * φ k x)
      (S.evalCLM f x) := by
  have hinner : HasSum (fun j : {j : ℕ // 0 < μ j} ↦ (S.featureLp x) j * f.toLp j)
      (S.evalCLM f x) := by
    simpa [MercerSystem.evalCLM, RCLike.inner_apply, mul_comm] using
      lp.hasSum_inner (𝕜 := ℝ) (S.featureLp x) f.toLp
  refine (hasSum_nat_of_pos_eigenvalue μ hinner).congr_fun fun k ↦ ?_
  by_cases hk : 0 < μ k
  · simp only [hk, ↓reduceDIte, MercerSystem.featureLp]; ring
  · simp [hk]

/-- Injectivity of the evaluation map `S.evalCLM : MercerSpace S →L[ℝ] (X → ℝ)`. -/
theorem MercerSystem.evalCLM_injective : Function.Injective S.evalCLM := by
  intro f₁ f₂ hf
  suffices f₁ - f₂ = 0 from sub_eq_zero.mp this
  set h := f₁ - f₂
  have h0 : ∀ x : X, S.evalCLM h x = 0 := fun x ↦ by
    have hx := congrFun hf x
    simp [h, map_sub, hx]
  apply MercerSpace.ext
  ext ⟨j₀, hj₀⟩
  set c : ℕ → ℝ := fun k ↦ if hk : 0 < μ k then h.toLp ⟨k, hk⟩ * Real.sqrt (μ k) else 0
  have hc_sum : Summable (fun k : ℕ ↦ (c k) ^ 2) := by
    have hlp_sq : Summable (fun j : {j : ℕ // 0 < μ j} ↦ (h.toLp j) ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (lp.memℓp h.toLp).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hsub_c : Summable (fun j : {j : ℕ // 0 < μ j} ↦ (c j.1) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
        (hlp_sq.mul_right (μ 0))
      simp only [c, j.2, ↓reduceDIte]
      rw [mul_pow, Real.sq_sqrt j.2.le]
      exact mul_le_mul_of_nonneg_left (S.mercer_eigenvalues.le_zero j.1) (sq_nonneg _)
    exact ((hasSum_nat_of_pos_eigenvalue μ hsub_c.hasSum).congr_fun fun k ↦ by
      by_cases hk : 0 < μ k <;> simp [c, hk]).summable
  have hg : ∀ x : X, HasSum (fun k : ℕ ↦ c k * φ k x) ((0 : X → ℝ) x) := fun x ↦ by
    simpa [c, h0 x] using mercerEvalCLM_hasSum S h x
  have hcj₀ : c j₀ = 0 := by
    have hint := ortho_coord_eq_integral S.measurable_eigenfun S.integrable_eigenfun_sq
      S.orthonormal_eigenfun hc_sum hg j₀
    simpa using hint
  simp only [c, hj₀, ↓reduceDIte] at hcj₀
  exact (mul_eq_zero.mp hcj₀).resolve_right (Real.sqrt_pos.mpr hj₀).ne'

/-- Reproducing kernel Hilbert space structure on `MercerSpace S`. -/
instance instRKHSMercerSpace : RKHS ℝ (MercerSpace S) X ℝ where
  coeCLM := S.evalCLM
  coeCLM_injective := S.evalCLM_injective

/-- Canonical `MercerRKHS` witness on `MercerSpace S`. -/
def mercerRKHSMercerSpace : MercerRKHS (MercerSpace S) Q μ φ where
  mercer_eigenvalues := S.mercer_eigenvalues
  measurable_eigenfun := S.measurable_eigenfun
  integrable_eigenfun_sq := S.integrable_eigenfun_sq
  orthonormal_eigenfun := S.orthonormal_eigenfun
  basis := HilbertBasis.ofRepr (MercerSpace.toLpEquiv S)
  basis_eval j x := by
    classical
    have hb : HilbertBasis.ofRepr (MercerSpace.toLpEquiv S) j =
        (MercerSpace.toLpEquiv S).symm (lp.single 2 j (1 : ℝ)) :=
      (MercerSpace.toLpEquiv S).injective (by
        simpa using (HilbertBasis.ofRepr (MercerSpace.toLpEquiv S)).repr_self j)
    rw [hb]
    change S.evalCLM ((MercerSpace.toLpEquiv S).symm (lp.single 2 j (1 : ℝ))) x =
      Real.sqrt (μ j.1) * φ j.1 x
    dsimp [MercerSystem.evalCLM]
    rw [LinearIsometryEquiv.apply_symm_apply,
      real_inner_comm, lp.inner_single_left]
    simp [MercerSystem.featureLp]

/-- Orthonormal basis of `mercerRKHSMercerSpace S`. -/
@[simp]
theorem mercerRKHS_mercerSpace_basis :
    (mercerRKHSMercerSpace S).basis = HilbertBasis.ofRepr (MercerSpace.toLpEquiv S) := by
  rfl

/-- Coordinate formula for `RKHS.kerFun (MercerSpace S) x c` in `ℓ^2`. -/
@[simp]
theorem MercerSpace.kerFun_toLp_apply (x : X) (c : ℝ) (j : {j : ℕ // 0 < μ j}) :
    (RKHS.kerFun (MercerSpace S) x c).toLp j = c * (Real.sqrt (μ j.1) * φ j.1 x) := by
  have h1 : (RKHS.kerFun (MercerSpace S) x c).toLp j =
      ⟪(mercerRKHSMercerSpace S).basis j, RKHS.kerFun (MercerSpace S) x c⟫_ℝ := by
    rw [← (mercerRKHSMercerSpace S).basis.repr_apply_apply]; rfl
  rw [h1, RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial,
    (mercerRKHSMercerSpace S).basis_eval j x]

/-- Explicit constructor embedding any Mercer-ellipsoid sequence `θ : ℕ → ℝ`
(`RKHS.InMercerEllipsoid μ R θ`) into `MercerSpace S`. -/
def MercerSystem.mkFn {R : ℝ} (θ : ℕ → ℝ) (hθ : RKHS.InMercerEllipsoid μ R θ) :
    MercerSpace S :=
  ⟨⟨fun j ↦ θ j.1 / Real.sqrt (μ j.1),
    memℓp_gen ((hθ.summable_div.comp_injective Subtype.val_injective).congr fun j ↦ by
      simp only [Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
        sq_abs, div_pow, Real.sq_sqrt j.2.le])⟩⟩

/-- `mercerCoord` of `S.mkFn θ hθ` recovers `θ` identically on `ℕ`. -/
@[simp]
theorem MercerSystem.mercerCoord_mkFn {R : ℝ} (θ : ℕ → ℝ) (hθ : RKHS.InMercerEllipsoid μ R θ) :
    mercerCoord (mercerRKHSMercerSpace S) (S.mkFn θ hθ) = θ := by
  ext k
  rw [mercerCoord_apply]
  by_cases hk : 0 < μ k
  · simp only [hk, ↓reduceDIte]
    have hinner : ⟪(mercerRKHSMercerSpace S).basis ⟨k, hk⟩, S.mkFn θ hθ⟫_ℝ =
        θ k / Real.sqrt (μ k) := by
      rw [← (mercerRKHSMercerSpace S).basis.repr_apply_apply]; rfl
    rw [hinner, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hk).ne']
  · simp only [hk, ↓reduceDIte]
    have hμ0 : μ k = 0 := le_antisymm (not_lt.mp hk) (S.mercer_eigenvalues.nonneg k)
    exact (hθ.eq_zero_of_eigenvalue_eq_zero hμ0).symm

/-- Pointwise series expansion of `S.mkFn θ hθ` at `x : X`. -/
theorem MercerSystem.hasSum_mkFn_apply {R : ℝ} (θ : ℕ → ℝ) (hθ : RKHS.InMercerEllipsoid μ R θ)
    (x : X) :
    HasSum (fun j : ℕ ↦ θ j * φ j x) (S.mkFn θ hθ x) := by
  simpa [S.mercerCoord_mkFn θ hθ] using
    (mercerRKHSMercerSpace S).hasSum_mercerCoord_mul_eigenfun (S.mkFn θ hθ) x

/-- Pointwise `tsum` evaluation of `S.mkFn θ hθ` at `x : X`. -/
@[simp]
theorem MercerSystem.mkFn_apply {R : ℝ} (θ : ℕ → ℝ) (hθ : RKHS.InMercerEllipsoid μ R θ) (x : X) :
    S.mkFn θ hθ x = ∑' j : ℕ, θ j * φ j x :=
  (S.hasSum_mkFn_apply θ hθ x).tsum_eq.symm

/-- Squared RKHS norm of `S.mkFn θ hθ` equals `RKHS.mercerNormSqSeq μ θ`. -/
theorem MercerSystem.norm_mkFn_sq {R : ℝ} (θ : ℕ → ℝ) (hθ : RKHS.InMercerEllipsoid μ R θ) :
    ‖S.mkFn θ hθ‖ ^ 2 = RKHS.mercerNormSqSeq μ θ := by
  rw [(mercerRKHSMercerSpace S).norm_sq_eq_mercerNormSqSeq, S.mercerCoord_mkFn]

/-- RKHS norm bound `‖S.mkFn θ hθ‖ ≤ R` for any `hθ : RKHS.InMercerEllipsoid μ R θ`. -/
theorem MercerSystem.norm_mkFn_le {R : ℝ} (θ : ℕ → ℝ) (hθ : RKHS.InMercerEllipsoid μ R θ) :
    ‖S.mkFn θ hθ‖ ≤ R := by
  refine ((mercerRKHSMercerSpace S).inMercerEllipsoid_mercerCoord_iff hθ.radius_nonneg
    (S.mkFn θ hθ)).mp ?_
  rwa [S.mercerCoord_mkFn]

end MercerSpaceInstances

/-! ### 5. Joint Non-Vacuity Witness on a Genuine Infinite-Dimensional Covariate-Shift Model -/

private def witnessSourceWeight (m : ℕ) : ℝ :=
  match m with
  | 0 => 1 / 4
  | 1 => 1 / 2
  | k + 2 => (1 / 2 : ℝ) ^ (k + 3)

private def witnessTargetWeight (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (m + 1)

private def witnessLR (m : ℕ) : ℝ :=
  match m with
  | 0 => 2
  | 1 => 1 / 2
  | _ + 2 => 1

private def witnessEigenval (j : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ (j + 1)

private def witnessEigenfun (j m : ℕ) : ℝ :=
  if m = j then Real.sqrt (2 ^ (j + 1)) else 0

/-- Joint non-vacuity witness instantiating `IsProbabilityMeasure P`, `IsProbabilityMeasure Q`
with `P ≠ Q` (`B = 2 > 1`), `IsBoundedLR P Q ρ 2`, `IsSubgaussianNoiseKernel`,
`MercerSystem`, `MercerSpace`, `MercerRKHS`, and `IsKappaBoundedKernel` simultaneously. -/
theorem exists_covariateShift_mercerRKHS_witness :
    ∃ (P Q : Measure ℕ) (ρ : ℕ → ℝ) (μ : ℕ → ℝ) (φ : ℕ → ℕ → ℝ)
      (S : MercerSystem Q μ φ),
      ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q),
        P ≠ Q ∧
        (∀ j : ℕ, 0 < μ j) ∧
        IsBoundedLR P Q ρ 2 ∧
        IsSubgaussianNoiseKernel
          (Kernel.const ℕ (gaussianReal 0 (NNReal.mk (1 ^ 2) (sq_nonneg 1)))) 1 ∧
        Nonempty (MercerRKHS (MercerSpace S) Q μ φ) ∧
        IsKappaBoundedKernel (MercerSpace S) 1 := by
  let P : Measure ℕ := Measure.count.withDensity (fun m ↦ ENNReal.ofReal (witnessSourceWeight m))
  let Q : Measure ℕ := Measure.count.withDensity (fun m ↦ ENNReal.ofReal (witnessTargetWeight m))
  have hQ_nn (m : ℕ) : 0 ≤ witnessTargetWeight m := by dsimp [witnessTargetWeight]; positivity
  have hP_nn (m : ℕ) : 0 ≤ witnessSourceWeight m := by
    rcases m with _ | _ | k <;> dsimp [witnessSourceWeight] <;> positivity
  have hQ_hasSum : HasSum witnessTargetWeight 1 := by
    have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ((hgeom.mul_left (1 / 2 : ℝ)).congr_fun fun m ↦ ?_).trans_eq (by norm_num)
    dsimp [witnessTargetWeight]; ring
  have hP_hasSum : HasSum witnessSourceWeight 1 := by
    rw [← hasSum_nat_add_iff' 2] at hQ_hasSum ⊢
    have heq_tail : (fun k : ℕ ↦ witnessSourceWeight (k + 2)) =
        fun k : ℕ ↦ witnessTargetWeight (k + 2) := rfl
    rw [heq_tail]
    have hsum2_Q : ∑ i ∈ Finset.range 2, witnessTargetWeight i = 3 / 4 := by
      simp [Finset.sum_range_succ, witnessTargetWeight]; norm_num
    have hsum2_P : ∑ i ∈ Finset.range 2, witnessSourceWeight i = 3 / 4 := by
      simp [Finset.sum_range_succ, witnessSourceWeight]; norm_num
    rwa [hsum2_P, ← hsum2_Q]
  have hprobQ : IsProbabilityMeasure Q := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      ← ENNReal.ofReal_tsum_of_nonneg hQ_nn hQ_hasSum.summable, hQ_hasSum.tsum_eq,
      ENNReal.ofReal_one]⟩
  have hprobP : IsProbabilityMeasure P := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      ← ENNReal.ofReal_tsum_of_nonneg hP_nn hP_hasSum.summable, hP_hasSum.tsum_eq,
      ENNReal.ofReal_one]⟩
  have hPQ_ne : P ≠ Q := by
    intro hPQ
    have h0 : P {0} = Q {0} := congrArg (fun ν : Measure ℕ ↦ ν {0}) hPQ
    rw [withDensity_apply _ (measurableSet_singleton 0),
      withDensity_apply _ (measurableSet_singleton 0),
      lintegral_singleton, lintegral_singleton] at h0
    simp only [Measure.count_singleton, mul_one, witnessSourceWeight, witnessTargetWeight,
      zero_add, pow_one] at h0
    have hreal := congrArg ENNReal.toReal h0
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hreal
    norm_num at hreal
  have hLR : IsBoundedLR P Q witnessLR 2 := by
    refine ⟨⟨measurable_of_countable witnessLR, fun m ↦ ?_, ?_⟩, by norm_num, fun m ↦ ?_⟩
    · rcases m with _ | _ | k <;> dsimp [witnessLR] <;> norm_num
    · dsimp only [Q, P]
      rw [← MeasureTheory.withDensity_mul Measure.count
        (measurable_of_countable _).ennreal_ofReal
        (measurable_of_countable _).ennreal_ofReal]
      congr 1; ext m
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hP_nn m)]
      congr 1
      rcases m with _ | _ | k <;> dsimp [witnessSourceWeight, witnessLR, witnessTargetWeight]
        <;> ring
    · rcases m with _ | _ | k <;> dsimp [witnessLR] <;> norm_num
  have hμ_mercer : RKHS.IsMercerEigenvalueSeq witnessEigenval := by
    rw [RKHS.isMercerEigenvalueSeq_def]
    refine ⟨fun k ↦ by dsimp [witnessEigenval]; positivity, fun a b hab ↦ ?_, ?_⟩
    · dsimp [witnessEigenval]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hab 1)
    · exact ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)).congr fun k ↦ by
          dsimp [witnessEigenval]; ring
  let _ : IsProbabilityMeasure Q := hprobQ
  have hQ_singleton (j : ℕ) : Q.real {j} = (1 / 2 : ℝ) ^ (j + 1) := by
    rw [measureReal_def, withDensity_apply _ (measurableSet_singleton j), lintegral_singleton]
    simp only [Measure.count_singleton, mul_one, witnessTargetWeight]
    exact ENNReal.toReal_ofReal (by positivity)
  have hφ_ind (j : ℕ) : (fun m : ℕ ↦ (witnessEigenfun j m) ^ 2) =
      ({j} : Set ℕ).indicator (fun _ ↦ (2 : ℝ) ^ (j + 1)) := by
    ext m
    by_cases hmj : m = j
    · subst hmj
      simp [witnessEigenfun, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ (m + 1))]
    · simp [witnessEigenfun, hmj]
  have hφ_sq_int (j : ℕ) : Integrable (fun m ↦ (witnessEigenfun j m) ^ 2) Q := by
    rw [hφ_ind j]
    exact (integrable_indicator_iff (measurableSet_singleton j)).mpr integrableOn_const
  have hφ_ortho (j k : ℕ) : ∫ m, witnessEigenfun j m * witnessEigenfun k m ∂Q =
      if j = k then 1 else 0 := by
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have heq_sq : (fun m : ℕ ↦ witnessEigenfun j m * witnessEigenfun j m) =
          ({j} : Set ℕ).indicator (fun _ ↦ (2 : ℝ) ^ (j + 1)) := by
        simpa only [sq] using hφ_ind j
      rw [heq_sq, integral_indicator (measurableSet_singleton j), setIntegral_const,
        smul_eq_mul, hQ_singleton j, ← mul_pow]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
      have hzero : (fun m : ℕ ↦ witnessEigenfun j m * witnessEigenfun k m) = 0 := by
        ext m
        by_cases hmj : m = j
        · subst hmj; simp [witnessEigenfun, hjk]
        · simp [witnessEigenfun, hmj]
      simp [hzero]
  have hpt_sum (m : ℕ) : Summable (fun j : ℕ ↦ witnessEigenval j * (witnessEigenfun j m) ^ 2) :=
    summable_of_ne_finset_zero (s := {m}) fun j hj ↦ by
      simp [witnessEigenfun, Ne.symm (Finset.notMem_singleton.mp hj)]
  let S : MercerSystem Q witnessEigenval witnessEigenfun :=
    ⟨hμ_mercer, fun _ ↦ measurable_of_countable _, hφ_sq_int, hφ_ortho, hpt_sum⟩
  have hκ : IsKappaBoundedKernel (MercerSpace S) 1 := by
    refine ⟨zero_lt_one, fun m ↦ ?_⟩
    rw [(mercerRKHSMercerSpace S).kernel_apply_one_eq_tsum m m, tsum_eq_single m]
    · simp only [witnessEigenval, witnessEigenfun, ↓reduceIte, one_pow]
      have hmul : (1 / 4 : ℝ) ^ (m + 1) * Real.sqrt (2 ^ (m + 1)) * Real.sqrt (2 ^ (m + 1)) =
          (1 / 2 : ℝ) ^ (m + 1) := by
        calc (1 / 4 : ℝ) ^ (m + 1) * Real.sqrt (2 ^ (m + 1)) * Real.sqrt (2 ^ (m + 1))
            = (1 / 4 : ℝ) ^ (m + 1) * (Real.sqrt (2 ^ (m + 1)) * Real.sqrt (2 ^ (m + 1))) := by
              ring
          _ = (1 / 4 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
              rw [Real.mul_self_sqrt (by positivity)]
          _ = ((1 / 4 : ℝ) * 2) ^ (m + 1) := (mul_pow _ _ _).symm
          _ = (1 / 2 : ℝ) ^ (m + 1) := by norm_num
      rw [hmul]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    · intro j hjm; simp [witnessEigenfun, Ne.symm hjm]
  exact ⟨P, Q, witnessLR, witnessEigenval, witnessEigenfun, S, hprobP, hprobQ, hPQ_ne,
    fun j ↦ by dsimp [witnessEigenval]; positivity,
    hLR, isSubgaussianNoiseKernel_const_gaussianReal zero_le_one,
    ⟨mercerRKHSMercerSpace S⟩, hκ⟩

end

end Papers.arxiv_2205_02986
