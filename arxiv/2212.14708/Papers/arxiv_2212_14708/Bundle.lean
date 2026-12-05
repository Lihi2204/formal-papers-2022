module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fakhr-dine Nhari, Mohamed Rossafi,
   "Continuous relay fusion frame in Hilbert spaces", arXiv:2212.14708v1,
   https://arxiv.org/abs/2212.14708. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.ContinuousFusion
public import PaperLib.Topology.LocallyCompactGroupLie.MeasurableBundle
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Relay Hilbert Bundles, Fiber Subspaces, and Direct-Integral Completeness

Product measurable Hilbert bundles, fiber-subspace measurability, and direct-integral $L^2$ spaces
for continuous relay fusion frames (`main.tex`,
`arXiv:2212.14708v1`):

* Completeness `completeSpace_directIntegralL2` of `MeasureTheory.DirectIntegralL2` when every fiber
  is complete, without countability or $\sigma$-finiteness restrictions, and separability from a
  countable dense spanning sequence (`separableSpace_of_dense_span_nat`).
* Product bundle lifts `liftFiberSeq` along `Prod.fst : Ω × Ω₁ → Ω`.
* Joint fiber-subspace measurability `StronglyMeasurableFiberSubspace`, fundamental measurable
  subspace sequences `fiberSubspaceSeq`, and the relay direct-integral Hilbert spaces
  `AmbientL2Space` and `RelayL2Space` over `μ ⊗ₘ κ`.

## Source correspondence

From `main.tex`:

* Section 2, Definition 2.1 (`main.tex:95-108`, item `(3)`):
  `StronglyMeasurableFiberSubspace`, `StronglyMeasurableFiberSubspace.stronglyMeasurableSubspace`.
* Section 2, Definition 2.2 (`main.tex:110-118`):
  `completeSpace_directIntegralL2`, `instCompleteSpaceDirectIntegralL2`, `fiberSubspaceSeq`,
  `isFundamentalMeasurableSeq_fiberSubspaceSeq`, `AmbientL2Space`, `RelayL2Space`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate

namespace Papers.arxiv_2212_14708

/-! ### Completeness of `DirectIntegralL2` and Separability Helper -/

section DirectIntegralComplete

private lemma ofReal_norm_sq_eq_lintegral {X : Type*} [MeasurableSpace X]
    {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (s : ∀ x : X, H x) (hs : IsSquareIntegrableSection e ν s) :
    ENNReal.ofReal (‖DirectIntegralL2.mk he ν s hs‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (‖s x‖ ^ 2) ∂ν := by
  have hnorm : ‖DirectIntegralL2.mk he ν s hs‖ ^ 2 = ∫ x, ‖s x‖ ^ 2 ∂ν := by
    rw [norm_mk, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hnorm, ofReal_integral_eq_lintegral_ofReal hs.2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]

private lemma mul_meas_ge_le_lintegral_ofReal {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {g : X → ℝ} (hg : Measurable g) (c : ℝ) :
    ENNReal.ofReal c * ν {x | c ≤ g x} ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
  let E : Set X := {x | c ≤ g x}
  have hE : MeasurableSet E := measurableSet_le measurable_const hg
  calc
    ENNReal.ofReal c * ν E = ∫⁻ _ in E, ENNReal.ofReal c ∂ν := (setLIntegral_const E _).symm
    _ ≤ ∫⁻ x in E, ENNReal.ofReal (g x) ∂ν := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hE] with x hx
      exact ENNReal.ofReal_le_ofReal hx
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂ν := setLIntegral_le_lintegral E _

private lemma lintegral_ofReal_diff_le {X : Type*} [MeasurableSpace X]
    {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    {u : ℕ → DirectIntegralL2 he ν} (s : ℕ → ∀ x : X, H x)
    (hs : ∀ n, IsSquareIntegrableSection e ν (s n))
    (hmk : ∀ n, DirectIntegralL2.mk he ν (s n) (hs n) = u n)
    {B : ℕ → ℝ} (hu : ∀ N n m : ℕ, N ≤ n → N ≤ m → dist (u n) (u m) < B N) (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (‖s (k + 1) x - s k x‖ ^ 2) ∂ν ≤ ENNReal.ofReal ((B k) ^ 2) := by
  have hs_sub : IsSquareIntegrableSection e ν (fun x ↦ s (k + 1) x - s k x) :=
    (hs (k + 1)).sub he (hs k)
  have hsub : DirectIntegralL2.mk he ν (fun x ↦ s (k + 1) x - s k x) hs_sub =
      u (k + 1) - u k := by
    calc
      DirectIntegralL2.mk he ν (fun x ↦ s (k + 1) x - s k x) hs_sub
          = DirectIntegralL2.mk he ν (s (k + 1)) (hs (k + 1)) -
              DirectIntegralL2.mk he ν (s k) (hs k) :=
            (DirectIntegralL2.mk_sub he ν (s (k + 1)) (s k) (hs (k + 1)) (hs k)).symm
      _ = u (k + 1) - u k := by rw [hmk (k + 1), hmk k]
  have hlt : ‖u (k + 1) - u k‖ < B k := by
    simpa [dist_eq_norm] using hu k (k + 1) k (Nat.le_succ k) le_rfl
  rw [← ofReal_norm_sq_eq_lintegral he ν (fun x ↦ s (k + 1) x - s k x) hs_sub, hsub]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2)

/-- Completeness of `MeasureTheory.DirectIntegralL2` when every fiber Hilbert space `H x` is
complete, without countability or `SigmaFinite` restrictions on `(X, ν)`. -/
theorem completeSpace_directIntegralL2 {X : Type*} [MeasurableSpace X]
    {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    [∀ x, CompleteSpace (H x)] {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) : CompleteSpace (DirectIntegralL2 he ν) := by
  let B : ℕ → ℝ := fun n ↦ ((1 : ℝ) / 2) ^ n
  have hB_pos : ∀ n, 0 < B n := fun n ↦ pow_pos (by norm_num) n
  refine Metric.complete_of_convergent_controlled_sequences B hB_pos fun u hu ↦ ?_
  have hrep : ∀ n, ∃ s_n : ∀ x : X, H x, ∃ hsn : IsSquareIntegrableSection e ν s_n,
      DirectIntegralL2.mk he ν s_n hsn = u n := fun n ↦ by
    obtain ⟨⟨sn, hsn⟩, heq⟩ := Quotient.exists_rep (u n)
    exact ⟨sn, hsn, heq⟩
  choose s hs hmk using hrep
  let d : ℕ → X → ℝ := fun k x ↦ ‖s (k + 1) x - s k x‖
  have hd_meas : ∀ k, Measurable (d k) := fun k ↦
    he.measurable_norm ((hs (k + 1)).1.sub (hs k).1)
  let E : ℕ → Set X := fun k ↦ {x | ((3 : ℝ) / 4) ^ k ≤ d k x}
  have hE_meas : ∀ k, ν (E k) ≤ ENNReal.ofReal (((4 : ℝ) / 9) ^ k) := fun k ↦ by
    have hc_pos : (0 : ℝ) < ((9 : ℝ) / 16) ^ k := pow_pos (by norm_num) k
    have hE_eq : E k = {x | ((9 : ℝ) / 16) ^ k ≤ d k x ^ 2} := by
      ext x; simp only [E, Set.mem_ofPred_eq]
      have hp1 : (((3 : ℝ) / 4) ^ k) ^ 2 = ((9 : ℝ) / 16) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have hsq := pow_le_pow_iff_left₀ (a := ((3 : ℝ) / 4) ^ k) (b := d k x)
        (pow_nonneg (by norm_num) k) (norm_nonneg _) (by norm_num : 2 ≠ 0)
      rw [← hp1]; exact hsq.symm
    have hmark := mul_meas_ge_le_lintegral_ofReal ν ((hd_meas k).pow_const 2) (((9 : ℝ) / 16) ^ k)
    rw [← hE_eq] at hmark
    have hlin := hmark.trans (lintegral_ofReal_diff_le he ν s hs hmk hu k)
    have hc0 : ENNReal.ofReal (((9 : ℝ) / 16) ^ k) ≠ 0 := by positivity
    have hctop : ENNReal.ofReal (((9 : ℝ) / 16) ^ k) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc
      ν (E k) ≤ ENNReal.ofReal ((B k) ^ 2) / ENNReal.ofReal (((9 : ℝ) / 16) ^ k) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop)).mpr (by rwa [mul_comm])
      _ = ENNReal.ofReal (((4 : ℝ) / 9) ^ k) := by
        rw [← ENNReal.ofReal_div_of_pos hc_pos]
        congr 1
        dsimp only [B]
        rw [← pow_mul, mul_comm k 2, pow_mul, ← div_pow]
        congr 1; norm_num
  have htsum_ne_top : (∑' k : ℕ, ν (E k)) ≠ ⊤ := by
    have hsum_real : Summable (fun k : ℕ ↦ ((4 : ℝ) / 9) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hle : (∑' k : ℕ, ν (E k)) ≤ ENNReal.ofReal (∑' k : ℕ, ((4 : ℝ) / 9) ^ k) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (by norm_num) k) hsum_real]
      exact tsum_le_tsum hE_meas
    exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
  have hae_small : ∀ᵐ x ∂ν, ∀ᶠ k in atTop, d k x < ((3 : ℝ) / 4) ^ k :=
    (ae_eventually_notMem htsum_ne_top).mono fun _ h ↦ h.mono fun _ hk ↦ not_le.mp hk
  let fsum : X → ℝ≥0∞ := fun x ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N, ENNReal.ofReal (d k x)
  have hfsum_eq : ∀ x, fsum x = ∑' k : ℕ, ENNReal.ofReal (d k x) :=
    fun x ↦ ENNReal.tsum_eq_iSup_nat.symm
  let S : Set X := {x | fsum x ≠ ⊤}
  have hS_meas : MeasurableSet S := by
    refine (measurableSet_singleton ⊤).compl.preimage (.iSup fun N ↦ ?_)
    exact Finset.measurable_sum (Finset.range N) fun k _ ↦
      ENNReal.continuous_ofReal.measurable.comp (hd_meas k)
  let dNN : ℕ → X → ℝ≥0 := fun k x ↦ ⟨d k x, norm_nonneg _⟩
  have hfsum_coe : ∀ x, fsum x = ∑' k : ℕ, (dNN k x : ℝ≥0∞) := fun x ↦ by
    rw [hfsum_eq x]
    congr 1; ext k; exact ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)
  have hae_S : ∀ᵐ x ∂ν, x ∈ S := by
    refine hae_small.mono fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq, hfsum_coe x, ENNReal.tsum_coe_ne_top_iff_summable_coe]
    obtain ⟨N, hN⟩ := eventually_atTop.mp hx
    refine (summable_nat_add_iff N).mp ?_
    have hgeom : Summable (fun k : ℕ ↦ ((3 : ℝ) / 4) ^ (k + N)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective N)
    refine hgeom.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _) fun k ↦ ?_
    exact (hN (k + N) (Nat.le_add_left N k)).le
  have hS_summable : ∀ x ∈ S, Summable (fun k : ℕ ↦ s (k + 1) x - s k x) := fun x hx ↦ by
    rw [Set.mem_ofPred_eq, hfsum_coe x, ENNReal.tsum_coe_ne_top_iff_summable_coe] at hx
    exact Summable.of_norm hx
  let sLim : ∀ x : X, H x := fun x ↦
    if x ∈ S then s 0 x + ∑' k : ℕ, (s (k + 1) x - s k x) else 0
  have hlim_pt : ∀ x : X,
      Tendsto (fun N : ℕ ↦ if x ∈ S then s N x else 0) atTop (𝓝 (sLim x)) := fun x ↦ by
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte, sLim]
      have hhas := (hS_summable x hx).hasSum.tendsto_sum_nat
      have htel (N : ℕ) : (∑ k ∈ Finset.range N, (s (k + 1) x - s k x)) = s N x - s 0 x :=
        Finset.sum_range_sub (fun k ↦ s k x) N
      simp_rw [htel] at hhas
      simpa only [sub_add_cancel, add_comm (s 0 x)] using hhas.const_add (s 0 x)
    · simp only [hx, ↓reduceIte, sLim]
      exact tendsto_const_nhds
  have hsLim_meas : IsMeasurableSection e sLim := fun m ↦ by
    have hseq : ∀ N : ℕ, Measurable (fun x : X ↦
        S.indicator (fun y ↦ ⟪e m y, s N y⟫_ℂ) x) := fun N ↦
      ((hs N).1 m).indicator hS_meas
    refine measurable_of_tendsto_metrizable hseq (tendsto_pi_nhds.mpr fun x ↦ ?_)
    have hcont : Continuous fun v : H x ↦ ⟪e m x, v⟫_ℂ := continuous_const.inner continuous_id
    have hlim := (hcont.tendsto (sLim x)).comp (hlim_pt x)
    refine hlim.congr fun N ↦ ?_
    by_cases hx : x ∈ S <;> simp [hx]
  have hbound_N (N : ℕ) :
      ∫⁻ x, ENNReal.ofReal (‖s N x - sLim x‖ ^ 2) ∂ν ≤ ENNReal.ofReal ((B N) ^ 2) := by
    have hcongr_lim :
        ∫⁻ x, ENNReal.ofReal (‖s N x - sLim x‖ ^ 2) ∂ν =
          ∫⁻ x, S.indicator (fun y ↦ ENNReal.ofReal (‖s N y - sLim y‖ ^ 2)) x ∂ν := by
      refine lintegral_congr_ae (hae_S.mono fun x hx ↦ ?_)
      simp [hx]
    have hpt_eq :
        (fun x ↦ S.indicator (fun y ↦ ENNReal.ofReal (‖s N y - sLim y‖ ^ 2)) x) =
          fun x ↦ liminf (fun M : ℕ ↦
            S.indicator (fun y ↦ ENNReal.ofReal (‖s N y - s M y‖ ^ 2)) x) atTop := by
      ext x
      symm
      refine Tendsto.liminf_eq ?_
      by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx]
        have hsub : Tendsto (fun M : ℕ ↦ s N x - s M x) atTop (𝓝 (s N x - sLim x)) := by
          have hM := hlim_pt x
          simp only [hx, ↓reduceIte] at hM
          exact tendsto_const_nhds.sub hM
        exact ((ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).tendsto _).comp hsub
      · simp only [Set.indicator_of_notMem hx]
        exact tendsto_const_nhds
    have hmeas_M (M : ℕ) :
        Measurable (fun x ↦ S.indicator (fun y ↦ ENNReal.ofReal (‖s N y - s M y‖ ^ 2)) x) :=
      ((ENNReal.continuous_ofReal.measurable.comp
        ((he.measurable_norm ((hs N).1.sub (hs M).1)).pow_const 2))).indicator hS_meas
    rw [hcongr_lim, hpt_eq]
    refine (lintegral_liminf_le hmeas_M).trans ?_
    refine liminf_le_of_frequently_le' (frequently_atTop.mpr fun M₀ ↦
      ⟨max N M₀, le_max_right _ _, ?_⟩)
    set M := max N M₀
    have hind_le :
        ∫⁻ x, S.indicator (fun y ↦ ENNReal.ofReal (‖s N y - s M y‖ ^ 2)) x ∂ν ≤
          ∫⁻ x, ENNReal.ofReal (‖s N x - s M x‖ ^ 2) ∂ν :=
      lintegral_mono fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
    have hdist : ‖u N - u M‖ < B N := by
      simpa [dist_eq_norm] using hu N N M le_rfl (le_max_left N M₀)
    have hs_sub : IsSquareIntegrableSection e ν (fun x ↦ s N x - s M x) := (hs N).sub he (hs M)
    have hdiff_eq : DirectIntegralL2.mk he ν (fun x ↦ s N x - s M x) hs_sub = u N - u M := by
      calc
        DirectIntegralL2.mk he ν (fun x ↦ s N x - s M x) hs_sub
            = DirectIntegralL2.mk he ν (s N) (hs N) - DirectIntegralL2.mk he ν (s M) (hs M) :=
              (DirectIntegralL2.mk_sub he ν (s N) (s M) (hs N) (hs M)).symm
        _ = u N - u M := by rw [hmk N, hmk M]
    have hlint_M :
        ∫⁻ x, ENNReal.ofReal (‖s N x - s M x‖ ^ 2) ∂ν ≤ ENNReal.ofReal ((B N) ^ 2) := by
      rw [← ofReal_norm_sq_eq_lintegral he ν (fun x ↦ s N x - s M x) hs_sub, hdiff_eq]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hdist.le 2)
    exact hind_le.trans hlint_M
  have hs_diff (N : ℕ) : IsSquareIntegrableSection e ν (fun x ↦ s N x - sLim x) := by
    refine ⟨(hs N).1.sub hsLim_meas, ?_⟩
    have hfin : (∫⁻ x, ‖‖s N x - sLim x‖ ^ 2‖ₑ ∂ν) < ⊤ := by
      have heq : (fun x ↦ ‖‖s N x - sLim x‖ ^ 2‖ₑ) =
          fun x ↦ ENNReal.ofReal (‖s N x - sLim x‖ ^ 2) := by
        ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      rw [heq]
      exact (hbound_N N).trans_lt ENNReal.ofReal_lt_top
    exact ⟨((he.measurable_norm ((hs N).1.sub hsLim_meas)).pow_const 2).stronglyMeasurable
      |>.aestronglyMeasurable, hfin⟩
  have hsLim_sq : IsSquareIntegrableSection e ν sLim := by
    have heq : sLim = fun x ↦ s 0 x - (s 0 x - sLim x) := by ext x; rw [sub_sub_cancel]
    rw [heq]
    exact (hs 0).sub he (hs_diff 0)
  let uLim := DirectIntegralL2.mk he ν sLim hsLim_sq
  refine ⟨uLim, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hB_tend : Tendsto B atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ ?_) hB_tend
  have hsub : DirectIntegralL2.mk he ν (fun x ↦ s N x - sLim x) (hs_diff N) = u N - uLim := by
    calc
      DirectIntegralL2.mk he ν (fun x ↦ s N x - sLim x) (hs_diff N)
          = DirectIntegralL2.mk he ν (s N) (hs N) - uLim :=
            (DirectIntegralL2.mk_sub he ν (s N) sLim (hs N) hsLim_sq).symm
      _ = u N - uLim := by rw [hmk N]
  have hsq : ENNReal.ofReal (dist (u N) uLim ^ 2) ≤ ENNReal.ofReal ((B N) ^ 2) := by
    rw [dist_eq_norm, ← hsub, ofReal_norm_sq_eq_lintegral]
    exact hbound_N N
  have hsq_real : dist (u N) uLim ^ 2 ≤ (B N) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (B N))).mp hsq
  exact (sq_le_sq₀ dist_nonneg (hB_pos N).le).mp hsq_real

/-- Scoped completeness instance on `MeasureTheory.DirectIntegralL2` when all fibers are
complete. -/
scoped instance instCompleteSpaceDirectIntegralL2 {X : Type*} [MeasurableSpace X]
    {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    [∀ x, CompleteSpace (H x)] {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) : CompleteSpace (DirectIntegralL2 he ν) :=
  completeSpace_directIntegralL2 he ν

/-- A complex normed space admitting a countable sequence with dense `ℂ`-linear span is
separable. -/
theorem separableSpace_of_dense_span_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : ℕ → E} (hv : Dense (Submodule.span ℂ (Set.range v) : Set E)) :
    TopologicalSpace.SeparableSpace E := by
  let qC : ℚ × ℚ → ℂ := fun q ↦ (q.1 : ℝ) + (q.2 : ℝ) * Complex.I
  let φ : List (ℕ × ℚ × ℚ) → E := fun xs ↦ (xs.map fun p ↦ qC p.2 • v p.1).sum
  refine ⟨⟨Set.range φ, Set.countable_range φ, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨y, hy_dist, hy_mem⟩ := Metric.dense_iff.mp hv x (ε / 2) (half_pos hε)
  rw [Metric.mem_ball] at hy_dist
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_mem
  have hq : ∀ n : ℕ, ∃ q : ℚ × ℚ,
      ‖l n - qC q‖ * ‖v n‖ < (ε / 2) / (l.support.card + 1) := fun n ↦ by
    have hδ : 0 < (ε / 2) / ((l.support.card + 1) * (‖v n‖ + 1)) := by positivity
    obtain ⟨q₁, hq₁⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (l n).re
      ((ε / 2) / ((l.support.card + 1) * (‖v n‖ + 1)) / 2) (half_pos hδ)
    obtain ⟨q₂, hq₂⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (l n).im
      ((ε / 2) / ((l.support.card + 1) * (‖v n‖ + 1)) / 2) (half_pos hδ)
    refine ⟨(q₁, q₂), ?_⟩
    have hdiff : l n - qC (q₁, q₂) =
        (((l n).re - (q₁ : ℝ) : ℝ) : ℂ) + (((l n).im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [qC]
    have hnorm_diff : ‖l n - qC (q₁, q₂)‖ ≤ |(l n).re - q₁| + |(l n).im - q₂| := by
      rw [hdiff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |(l n).re - (q₁ : ℝ)| < (ε / 2) / ((l.support.card + 1) * (‖v n‖ + 1)) / 2 := by
      simpa only [Real.dist_eq] using hq₁
    have h2 : |(l n).im - (q₂ : ℝ)| < (ε / 2) / ((l.support.card + 1) * (‖v n‖ + 1)) / 2 := by
      simpa only [Real.dist_eq] using hq₂
    have hlt_norm : ‖l n - qC (q₁, q₂)‖ <
        (ε / 2) / ((l.support.card + 1) * (‖v n‖ + 1)) := by linarith
    calc
      ‖l n - qC (q₁, q₂)‖ * ‖v n‖
          ≤ ‖l n - qC (q₁, q₂)‖ * (‖v n‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < ((ε / 2) / ((l.support.card + 1) * (‖v n‖ + 1))) * (‖v n‖ + 1) :=
        mul_lt_mul_of_pos_right hlt_norm (by linarith [norm_nonneg (v n)])
      _ = (ε / 2) / (l.support.card + 1) := by
        have h1 : (‖v n‖ + 1 : ℝ) ≠ 0 := by linarith [norm_nonneg (v n)]
        field_simp [h1]
  choose q hq using hq
  let xs : List (ℕ × ℚ × ℚ) := l.support.toList.map fun n ↦ (n, q n)
  have hxs_sum : φ xs = ∑ n ∈ l.support, qC (q n) • v n := by
    simp only [φ, xs, List.map_map, Function.comp_def]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hy_sum : y = ∑ n ∈ l.support, l n • v n := hl.symm
  have hdist_cy : dist (φ xs) y < ε / 2 := by
    rw [dist_comm, dist_eq_norm, hy_sum, hxs_sum, ← Finset.sum_sub_distrib]
    have hnorm_sum : ‖∑ n ∈ l.support, (l n • v n - qC (q n) • v n)‖ ≤
        ∑ n ∈ l.support, ‖l n - qC (q n)‖ * ‖v n‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← sub_smul, norm_smul]
    refine hnorm_sum.trans_lt ?_
    calc
      ∑ n ∈ l.support, ‖l n - qC (q n)‖ * ‖v n‖
          ≤ ∑ _n ∈ l.support, (ε / 2) / (l.support.card + 1) :=
        Finset.sum_le_sum fun n _ ↦ (hq n).le
      _ = l.support.card * ((ε / 2) / (l.support.card + 1)) := by simp
      _ < ε / 2 := by
        rw [← mul_div_assoc, div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) l.support.card])]
        nlinarith
  refine ⟨φ xs, ?_, Set.mem_range_self xs⟩
  rw [Metric.mem_ball]
  exact (dist_triangle (φ xs) y x).trans_lt (by linarith)

end DirectIntegralComplete

/-! ### Product Bundle Lift, Fiber Subspaces, and Relay Direct Integral Space -/

section ProductBundle

section LiftDefs

variable {Ω Ω₁ : Type*} {K : Ω → Type*}

/-- Lift a fundamental measurable sequence `eK` from `Ω` to the product base `Ω × Ω₁` with
fiber `K p.1`. -/
def liftFiberSeq (eK : ℕ → ∀ w : Ω, K w) : ℕ → ∀ p : Ω × Ω₁, K p.1 :=
  fun n p ↦ eK n p.1

@[simp, grind =]
theorem liftFiberSeq_apply (eK : ℕ → ∀ w : Ω, K w) (n : ℕ) (p : Ω × Ω₁) :
    liftFiberSeq (Ω₁ := Ω₁) eK n p = eK n p.1 := by rfl

end LiftDefs

section LiftMeasurable

variable {Ω Ω₁ : Type*} {K : Ω → Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)]

/-- Lifting a fundamental measurable sequence `eK` across a product base preserves
`IsFundamentalMeasurableSeq`. -/
theorem isFundamentalMeasurableSeq_liftFiberSeq {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) :
    IsFundamentalMeasurableSeq (liftFiberSeq (Ω₁ := Ω₁) eK) :=
  ⟨fun p ↦ heK.1 p.1, fun m n ↦ (heK.2 m n).comp measurable_fst⟩

/-- Lifting an `eK`-measurable section along `Prod.fst` yields a `liftFiberSeq eK`-measurable
section on `Ω × Ω₁`. -/
theorem isMeasurableSection_liftFiberSeq_comp_fst {eK : ℕ → ∀ w : Ω, K w}
    {s : ∀ w : Ω, K w} (hs : IsMeasurableSection eK s) :
    IsMeasurableSection (liftFiberSeq (Ω₁ := Ω₁) eK) (fun p ↦ s p.1) :=
  fun n ↦ (hs n).comp measurable_fst

/-- Evaluating a `liftFiberSeq eK`-measurable operator field on any strongly measurable
`H`-valued map yields a `liftFiberSeq eK`-measurable section on `Ω × Ω₁`. -/
theorem isMeasurableSection_liftFiberSeq_apply {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {eK : ℕ → ∀ w : Ω, K w} {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w}
    (hΛ : ∀ f : H, IsMeasurableSection (liftFiberSeq eK) (fun p : Ω × Ω₁ ↦ Λ p.1 p.2 f))
    {u : Ω × Ω₁ → H} (hu : StronglyMeasurable u) :
    IsMeasurableSection (liftFiberSeq eK) (fun p : Ω × Ω₁ ↦ Λ p.1 p.2 (u p)) := fun m ↦ by
  classical
  induction u, hu using StronglyMeasurable.induction' with
  | const c => exact hΛ c m
  | @pcw f g s _ _ hs ihf ihg =>
    have heq : (fun p : Ω × Ω₁ ↦ ⟪liftFiberSeq eK m p, Λ p.1 p.2 (s.piecewise f g p)⟫_ℂ) =
        s.piecewise (fun p ↦ ⟪liftFiberSeq eK m p, Λ p.1 p.2 (f p)⟫_ℂ)
          (fun p ↦ ⟪liftFiberSeq eK m p, Λ p.1 p.2 (g p)⟫_ℂ) := by
      ext p; by_cases hp : p ∈ s <;> simp [hp]
    rw [heq]
    exact ihf.piecewise hs ihg
  | lim f hf ih hlim =>
    refine measurable_of_tendsto_metrizable ih (tendsto_pi_nhds.mpr fun p ↦ ?_)
    have hcont : Continuous fun y : H ↦ ⟪liftFiberSeq eK m p, Λ p.1 p.2 y⟫_ℂ :=
      continuous_const.inner (Λ p.1 p.2).continuous
    exact (hcont.tendsto _).comp (hlim p)

end LiftMeasurable

section FiberSubspaces

variable {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
  {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)]
  [∀ w, CompleteSpace (K w)]

/-- Joint measurability of orthogonal projections onto a two-parameter family of closed subspaces
`V w v ⊆ K w` with respect to a fundamental measurable sequence `eK`. -/
def StronglyMeasurableFiberSubspace (eK : ℕ → ∀ w : Ω, K w)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) : Prop :=
  ∀ m n : ℕ, Measurable fun p : Ω × Ω₁ ↦
    ⟪eK m p.1, (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (eK n p.1)⟫_ℂ

/-- Definitional characterization of `StronglyMeasurableFiberSubspace`. -/
theorem stronglyMeasurableFiberSubspace_def (eK : ℕ → ∀ w : Ω, K w)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) :
    StronglyMeasurableFiberSubspace eK V =
      ∀ m n : ℕ, Measurable fun p : Ω × Ω₁ ↦
        ⟪eK m p.1, (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (eK n p.1)⟫_ℂ := by
  rfl

@[simp, grind =]
theorem stronglyMeasurableFiberSubspace_iff (eK : ℕ → ∀ w : Ω, K w)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) :
    StronglyMeasurableFiberSubspace eK V ↔
      ∀ m n : ℕ, Measurable fun p : Ω × Ω₁ ↦
        ⟪eK m p.1, (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (eK n p.1)⟫_ℂ := by
  rfl

/-- Orthogonal projection onto `V p.1 p.2` preserves `liftFiberSeq eK`-measurable sections
when `V` is jointly measurable. -/
theorem StronglyMeasurableFiberSubspace.isMeasurableSection_starProjection_lift
    {eK : ℕ → ∀ w : Ω, K w} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    (hV : StronglyMeasurableFiberSubspace eK V) (heK : IsFundamentalMeasurableSeq eK)
    {s : ∀ p : Ω × Ω₁, K p.1} (hs : IsMeasurableSection (liftFiberSeq eK) s) :
    IsMeasurableSection (liftFiberSeq eK)
      (fun p ↦ (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (s p)) := by
  intro m
  let heLift := isFundamentalMeasurableSeq_liftFiberSeq (Ω₁ := Ω₁) heK
  let P_m : ∀ p : Ω × Ω₁, K p.1 :=
    fun p ↦ (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (eK m p.1)
  have hPm_meas : IsMeasurableSection (liftFiberSeq eK) P_m := fun k ↦ by
    simpa only [P_m, liftFiberSeq_apply] using hV k m
  let g : ℕ → ∀ p : Ω × Ω₁, K p.1 :=
    fun k p ↦ InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ liftFiberSeq eK j p) k
  have hg_meas : ∀ k : ℕ, IsMeasurableSection (liftFiberSeq eK) (g k) :=
    fun k ↦ heLift.isMeasurableSection_gramSchmidtNormed k
  have hterm_meas : ∀ k : ℕ, Measurable (fun p : Ω × Ω₁ ↦
      starRingEnd ℂ ⟪g k p, P_m p⟫_ℂ * ⟪g k p, s p⟫_ℂ) := fun k ↦
    (continuous_star.measurable.comp (heLift.measurable_inner (hg_meas k) hPm_meas)).mul
      (heLift.measurable_inner (hg_meas k) hs)
  have hsum_meas : ∀ N : ℕ, Measurable (fun p : Ω × Ω₁ ↦ ∑ k ∈ Finset.range N,
      starRingEnd ℂ ⟪g k p, P_m p⟫_ℂ * ⟪g k p, s p⟫_ℂ) :=
    fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦ hterm_meas k
  have hlim : ∀ p : Ω × Ω₁,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          starRingEnd ℂ ⟪g k p, P_m p⟫_ℂ * ⟪g k p, s p⟫_ℂ)
        atTop (𝓝 ⟪P_m p, s p⟫_ℂ) :=
    fun p ↦ heLift.tendsto_sum_gramSchmidtNormed_inner P_m s p
  have heq : (fun p : Ω × Ω₁ ↦ ⟪liftFiberSeq eK m p,
        (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (s p)⟫_ℂ) =
      fun p ↦ ⟪P_m p, s p⟫_ℂ := by
    ext p
    have hsa := (isSelfAdjoint_starProjection
      (V p.1 p.2 : Submodule ℂ (K p.1))).isSymmetric (eK m p.1) (s p)
    simpa only [P_m, liftFiberSeq_apply, ContinuousLinearMap.coe_coe] using hsa.symm
  rw [heq]
  exact measurable_of_tendsto_metrizable hsum_meas (tendsto_pi_nhds.mpr hlim)

/-- Each fixed-`w` slice `v ↦ V w v` of a jointly measurable family is strongly measurable in
`K w`. -/
theorem StronglyMeasurableFiberSubspace.stronglyMeasurableSubspace
    {eK : ℕ → ∀ w : Ω, K w} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    (hV : StronglyMeasurableFiberSubspace eK V) (heK : IsFundamentalMeasurableSeq eK) (w : Ω) :
    InnerProductSpace.StronglyMeasurableSubspace (V w) := by
  have hsep : TopologicalSpace.SeparableSpace (K w) :=
    separableSpace_of_dense_span_nat (heK.1 w)
  rw [InnerProductSpace.stronglyMeasurableSubspace_iff_weaklyMeasurable_of_separableSpace]
  intro f
  rw [InnerProductSpace.weaklyMeasurable_iff]
  intro g
  have hspan_meas : ∀ a b : K w, a ∈ Submodule.span ℂ (Set.range fun j ↦ eK j w) →
      b ∈ Submodule.span ℂ (Set.range fun j ↦ eK j w) →
      Measurable fun v : Ω₁ ↦ ⟪(V w v : Submodule ℂ (K w)).starProjection a, b⟫_ℂ := by
    intro a b ha hb
    refine Submodule.span_induction (p := fun y _ ↦ Measurable fun v : Ω₁ ↦
        ⟪(V w v : Submodule ℂ (K w)).starProjection a, y⟫_ℂ) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨m, rfl⟩
      refine Submodule.span_induction (p := fun x _ ↦ Measurable fun v : Ω₁ ↦
          ⟪(V w v : Submodule ℂ (K w)).starProjection x, eK m w⟫_ℂ) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨n, rfl⟩
        have hpair : Measurable fun v : Ω₁ ↦
            ⟪eK m w, (V w v : Submodule ℂ (K w)).starProjection (eK n w)⟫_ℂ :=
          (hV m n).comp measurable_prodMk_left
        have heq : (fun v : Ω₁ ↦ ⟪(V w v : Submodule ℂ (K w)).starProjection (eK n w), eK m w⟫_ℂ) =
            fun v : Ω₁ ↦ starRingEnd ℂ
              ⟪eK m w, (V w v : Submodule ℂ (K w)).starProjection (eK n w)⟫_ℂ := by
          ext v; exact (inner_conj_symm _ _).symm
        rw [heq]; exact continuous_star.measurable.comp hpair
      · simp
      · intro x y _ _ hx hy
        simp_rw [map_add, inner_add_left]; exact hx.add hy
      · intro c x _ hx
        simp_rw [map_smul, inner_smul_left]; exact measurable_const.mul hx
    · simp
    · intro x y _ _ hx hy
      simp_rw [inner_add_right]; exact hx.add hy
    · intro c x _ hx
      simp_rw [inner_smul_right]; exact measurable_const.mul hx
  have happrox : ∀ h : K w, ∃ u : ℕ → K w,
      (∀ k, u k ∈ Submodule.span ℂ (Set.range fun j ↦ eK j w)) ∧
      Tendsto u atTop (𝓝 h) := fun h ↦ by
    have hex : ∀ k : ℕ, ∃ z ∈ Submodule.span ℂ (Set.range fun j ↦ eK j w),
        dist h z < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨z, hz_dist, hz_mem⟩ := Metric.dense_iff.mp (heK.1 w) h
        ((1 : ℝ) / ((k : ℝ) + 1)) (div_pos one_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      rw [Metric.mem_ball, dist_comm] at hz_dist
      exact ⟨z, hz_mem, hz_dist⟩
    choose u hu_mem hu_dist using hex
    refine ⟨u, hu_mem, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (by
      rw [dist_comm]; exact (hu_dist k).le)) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨u, hu_mem, hu_lim⟩ := happrox f
  obtain ⟨z, hz_mem, hz_lim⟩ := happrox g
  have hmeas_seq : ∀ k : ℕ, Measurable (fun v : Ω₁ ↦
      ⟪(V w v : Submodule ℂ (K w)).starProjection (u k), z k⟫_ℂ) :=
    fun k ↦ hspan_meas (u k) (z k) (hu_mem k) (hz_mem k)
  refine measurable_of_tendsto_metrizable hmeas_seq (tendsto_pi_nhds.mpr fun v ↦ ?_)
  have hproj_lim : Tendsto (fun k : ℕ ↦
      (V w v : Submodule ℂ (K w)).starProjection (u k)) atTop
      (𝓝 ((V w v : Submodule ℂ (K w)).starProjection f)) :=
    ((V w v : Submodule ℂ (K w)).starProjection.continuous.tendsto f).comp hu_lim
  exact hproj_lim.inner hz_lim

/-- Projected fundamental measurable sequence in the subspace bundle `(w, v) ↦ V w v`. -/
def fiberSubspaceSeq (eK : ℕ → ∀ w : Ω, K w) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) :
    ℕ → ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)) :=
  fun n p ↦ ⟨(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (eK n p.1),
    Submodule.starProjection_apply_mem _ _⟩

omit [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
@[simp, grind =]
theorem coe_fiberSubspaceSeq (eK : ℕ → ∀ w : Ω, K w) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (n : ℕ) (p : Ω × Ω₁) :
    ((fiberSubspaceSeq eK V n p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1) =
      (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (eK n p.1) := by rfl

/-- When `V` is jointly measurable with respect to `eK`, `fiberSubspaceSeq eK V` is a
fundamental measurable sequence for `(V p.1 p.2 : Submodule ℂ (K p.1))`. -/
theorem isFundamentalMeasurableSeq_fiberSubspaceSeq {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    (hV : StronglyMeasurableFiberSubspace eK V) :
    IsFundamentalMeasurableSeq (fiberSubspaceSeq eK V) := by
  refine ⟨fun p ↦ ?_, fun m n ↦ ?_⟩
  · rw [Metric.dense_iff]
    rintro ⟨y, hy⟩ ε hε
    obtain ⟨z, hz_dist, hz_span⟩ := Metric.dense_iff.mp (heK.1 p.1) y ε hε
    rw [Metric.mem_ball] at hz_dist
    let P := (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
    have hmap : (⟨P z, Submodule.starProjection_apply_mem _ _⟩ :
          (V p.1 p.2 : Submodule ℂ (K p.1))) ∈
        (Submodule.span ℂ (Set.range fun n : ℕ ↦ fiberSubspaceSeq eK V n p) :
          Submodule ℂ (V p.1 p.2)) := by
      refine Submodule.span_induction (p := fun w _ ↦
          (⟨P w, Submodule.starProjection_apply_mem _ _⟩ : (V p.1 p.2 : Submodule ℂ (K p.1))) ∈
            Submodule.span ℂ (Set.range fun n : ℕ ↦ fiberSubspaceSeq eK V n p))
        ?_ ?_ ?_ ?_ hz_span
      · rintro _ ⟨n, rfl⟩
        exact Submodule.subset_span ⟨n, rfl⟩
      · have hz0 : (⟨P 0, Submodule.starProjection_apply_mem _ _⟩ :
            (V p.1 p.2 : Submodule ℂ (K p.1))) = 0 := Subtype.ext (map_zero P)
        rw [hz0]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        simpa [map_add] using Submodule.add_mem _ ha hb
      · intro c a _ ha
        simpa [map_smul] using Submodule.smul_mem _ c ha
    refine ⟨⟨P z, Submodule.starProjection_apply_mem _ _⟩, ?_, hmap⟩
    rw [Metric.mem_ball]
    have hPy : P y = y := Submodule.starProjection_eq_self_iff.mpr hy
    have hdist : dist (⟨P z, Submodule.starProjection_apply_mem _ _⟩ :
          (V p.1 p.2 : Submodule ℂ (K p.1))) ⟨y, hy⟩ = dist (P z) y := rfl
    rw [hdist, ← hPy]
    calc
      dist (P z) (P y) = ‖P (z - y)‖ := by rw [dist_eq_norm, ← map_sub]
      _ ≤ ‖z - y‖ := Submodule.norm_starProjection_apply_le _ _
      _ = dist z y := (dist_eq_norm z y).symm
      _ < ε := hz_dist
  · have heq : (fun p : Ω × Ω₁ ↦ ⟪fiberSubspaceSeq eK V m p, fiberSubspaceSeq eK V n p⟫_ℂ) =
        fun p : Ω × Ω₁ ↦
          ⟪eK m p.1, (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (eK n p.1)⟫_ℂ := by
      ext p
      change ⟪(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (eK m p.1),
        (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (eK n p.1)⟫_ℂ = _
      rw [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
    rw [heq]; exact hV m n

/-- Equivalence between `fiberSubspaceSeq eK V`-measurability and ambient `liftFiberSeq eK`-
measurability of the coerced section `p ↦ (s p : K p.1)`. -/
theorem isMeasurableSection_fiberSubspaceSeq_iff {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    (hV : StronglyMeasurableFiberSubspace eK V)
    {s : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1))} :
    IsMeasurableSection (fiberSubspaceSeq eK V) s ↔
      IsMeasurableSection (liftFiberSeq eK) (fun p ↦ (s p : K p.1)) := by
  have hinner : ∀ n : ℕ, (fun p : Ω × Ω₁ ↦ ⟪fiberSubspaceSeq eK V n p, s p⟫_ℂ) =
      fun p : Ω × Ω₁ ↦ ⟪(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (eK n p.1),
        (s p : K p.1)⟫_ℂ := fun _ ↦ rfl
  constructor
  · intro hs
    have hsa : ∀ n p, ⟪(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (eK n p.1),
        (s p : K p.1)⟫_ℂ = ⟪eK n p.1, (s p : K p.1)⟫_ℂ := fun n p ↦ by
      rw [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (s p).2]
    intro n
    have := hs n
    rw [hinner n] at this
    simpa only [liftFiberSeq_apply, hsa] using this
  · intro hs n
    rw [hinner n]
    have hsp : IsMeasurableSection (liftFiberSeq eK)
        (fun p : Ω × Ω₁ ↦ (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (eK n p.1)) :=
      fun k ↦ by simpa only [liftFiberSeq_apply] using hV k n
    exact (isFundamentalMeasurableSeq_liftFiberSeq heK).measurable_inner hsp hs

/-- Ambient product direct-integral Hilbert space `(∫_Ω ∫_{Ω_w} ⊕ K_w)_{l^2}` over `μ ⊗ₘ κ`. -/
abbrev AmbientL2Space {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    (μ : Measure Ω) (κ : Kernel Ω Ω₁) :=
  DirectIntegralL2 (isFundamentalMeasurableSeq_liftFiberSeq (Ω₁ := Ω₁) heK) (μ ⊗ₘ κ)

/-- Relay direct-integral Hilbert space `(∫_Ω ∫_{Ω_w} ⊕ V_{w,v})_{l^2}` over `μ ⊗ₘ κ`. -/
abbrev RelayL2Space {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} (hV : StronglyMeasurableFiberSubspace eK V)
    (μ : Measure Ω) (κ : Kernel Ω Ω₁) :=
  DirectIntegralL2 (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hV) (μ ⊗ₘ κ)

/-- Scoped completeness instance on `DirectIntegralL2` for the subspace bundle
`fiberSubspaceSeq eK V` over any measure `ν` on `Ω × Ω₁`. -/
scoped instance instCompleteSpaceRelayL2Space {eK : ℕ → ∀ w : Ω, K w}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    (he : IsFundamentalMeasurableSeq (fiberSubspaceSeq eK V)) (ν : Measure (Ω × Ω₁)) :
    CompleteSpace (DirectIntegralL2 he ν) :=
  let _ : ∀ p : Ω × Ω₁, CompleteSpace (V p.1 p.2 : Submodule ℂ (K p.1)) := fun p ↦
    IsComplete.completeSpace_coe (by
      simpa [ClosedSubmodule.coe_toSubmodule, ClosedSubmodule.carrier_eq_coe] using
        (V p.1 p.2).isClosed'.isComplete)
  completeSpace_directIntegralL2 he ν

end FiberSubspaces

end ProductBundle

end Papers.arxiv_2212_14708
