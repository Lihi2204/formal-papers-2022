module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2206_00750.Defs
public import Papers.arxiv_2206_00750.ReplacementWeyl
public import Papers.arxiv_2206_00750.HofstadterNarayana
public import Papers.arxiv_2206_00750.HofstadterSignals

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.UrysohnsLemma

/-!
# Absolute Continuity and Bounded Radon--Nikodym Density of Limit Measures

This module formalizes Section 6 (`\label{abscontinuity}`,
lines 800--881) of Rodrigo Angelo's *"A hidden signal in Hofstadter's $H$ sequence"*
(`arXiv:2206.00750v1`):

## Main declarations

- `Papers.arxiv_2206_00750.measure_le_four_mul_haarAddCircle_of_linear_growth_bounded_fibers`,
  `Papers.arxiv_2206_00750.measure_arc_le_of_linear_growth_bounded_fibers`,
  `Papers.arxiv_2206_00750.absolutelyContinuous_of_linear_growth_bounded_fibers`,
  `Papers.arxiv_2206_00750.rnDeriv_le_of_linear_growth_bounded_fibers`: Lemma 6.1 and
  Remark 6.2, proving $\mu \le 4 B C \cdot \mathrm{haarAddCircle}$, absolute continuity, and
  almost-everywhere Radon--Nikodym density bound $\le 4BC$ for linearly growing sequences with
  uniformly bounded fibers.
- `Papers.arxiv_2206_00750.linear_growth_and_bounded_fibers_of_sub_mul_bounded`,
  `Papers.arxiv_2206_00750.absolutelyContinuous_of_tendsto_hofstadterH_of_irrational`,
  `Papers.arxiv_2206_00750.absolutelyContinuous_limitMeasure_hofstadterH_of_irrational`,
  `Papers.arxiv_2206_00750.absolutelyContinuous_limitMeasure_hofstadterH_of_mem_adjoin`,
  `Papers.arxiv_2206_00750.absolutelyContinuous_of_tendsto_hofstadterH_narayanaRoot`,
  `Papers.arxiv_2206_00750.absolutelyContinuous_limitMeasure_hofstadterH_narayanaRoot`:
  repaired Corollary 6.3 for `narayanaRoot` and for irrational multipliers in
  $\mathbb{Z}[\alpha]$ (and more generally any irrational $\beta \in \mathbb{R}$).
- `Papers.arxiv_2206_00750.one_mem_adjoin_narayanaRoot`,
  `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_hofstadterH_one`,
  `Papers.arxiv_2206_00750.not_absolutelyContinuous_dirac_zero_haarAddCircle`: explicit
  counterexample at $\beta = 1 \in \mathbb{Z}[\alpha]$ showing why irrationality of $\beta$ is
  required in Corollary 6.3.
- `Papers.arxiv_2206_00750.absolutelyContinuous_limitMeasure_ulam_conditional`: Remark 6.5, the
  conditional absolute-continuity corollary for the Ulam sequence.

## Source correspondence

Corresponds to `hofstadter_h.ver4.tex`, Section 6 (lines 800--881).

## Formalization Notes

In `arXiv:2206.00750v1` (Section 6, Corollary 6.3, lines 841--845 of `hofstadter_h.ver4.tex`),
the statement asserts that the limit measure of $\beta H(n) \bmod 1$ remains absolutely continuous
when $\alpha$ is replaced by any $\beta \in \mathbb{Z}[\alpha]$. Since $1 \in \mathbb{Z}[\alpha]$
is rational, $1 \cdot H(n) \bmod 1$ is identically $0$ on `UnitAddCircle`, so its empirical
measures equal $\delta_0$ (`Measure.dirac 0`), which is singular with respect to Haar measure.
The conclusion holds once $\beta$ is assumed irrational.
-/

@[expose] public section

open scoped ENNReal
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2206_00750

/-! ### Auxiliary Equidistribution and Circle Measure Lemmas -/

private lemma irrational_intCast_mul {α : ℝ} (hα : Irrational α) {d : ℤ} (hd : d ≠ 0) :
    Irrational ((d : ℝ) * α) := by
  rintro ⟨q, hq⟩; refine hα ⟨q / d, ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, div_eq_iff (Int.cast_ne_zero.mpr hd), mul_comm]; exact hq

private lemma tendsto_empiricalCircleMeasure_irrational_nat {α : ℝ} (hα : Irrational α) :
    Tendsto (empiricalCircleMeasure (fun m : ℕ ↦ α * (m : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) := by
  refine tendsto_haarAddCircle_of_forall_fourier_tendsto_zero _ fun d hd ↦ ?_
  let z : ℂ := fourier 1 (((d : ℝ) * α : ℝ) : UnitAddCircle)
  have hz_ne1 : z ≠ 1 := by
    intro hz1
    rw [show z = fourier 1 (((d : ℝ) * α : ℝ) : UnitAddCircle) from rfl,
      fourier_coe_apply] at hz1
    simp only [Int.cast_one, Complex.ofReal_one, mul_one, div_one] at hz1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
    have hmul : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (((d : ℝ) * α : ℝ) : ℂ) = ((m : ℝ) : ℂ) :=
      mul_left_cancel₀ hmul (by simpa [mul_assoc, mul_comm, mul_left_comm] using hm)
    exact irrational_intCast_mul hα hd ⟨m, (Complex.ofReal_injective h1).symm⟩
  have hnorm_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne1.symm)
  have hbound : ∀ N : ℕ, ‖∫ x, fourier d x ∂(empiricalCircleMeasure
      (fun m : ℕ ↦ α * (m : ℝ)) N : Measure UnitAddCircle)‖ ≤
      if N = 0 then 1 else (1 / (N : ℝ)) * (2 / ‖1 - z‖) := by
    intro N; by_cases hN : N = 0
    · subst hN; simp only [↓reduceIte]
      exact (norm_integral_le_integral_norm _).trans_eq (by simp [fourier_apply])
    · simp only [hN, ↓reduceIte]
      rw [integral_fourier_empiricalCircleMeasure _ d hN, weylSum_of_ne_zero _ hN, norm_mul,
        one_div, norm_inv, Complex.norm_natCast, ← one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hpow_eq : ∑ m ∈ Finset.range N,
          fourier 1 (((d : ℝ) * (α * (m : ℝ)) : ℝ) : UnitAddCircle) =
          ∑ m ∈ Finset.range N, z ^ m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show z = fourier 1 (((d : ℝ) * α : ℝ) : UnitAddCircle) from rfl,
          fourier_coe_apply, fourier_coe_apply]
        simp only [Int.cast_one, Complex.ofReal_one, mul_one, div_one, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hpow_eq, le_div_iff₀ hnorm_pos, mul_comm, norm_sub_rev 1 z, ← norm_mul,
        show (z - 1) * ∑ m ∈ Finset.range N, z ^ m = z ^ N - 1 by
          simpa [mul_comm] using geom_sum_mul z N]
      calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
          have hz_norm : ‖z‖ = 1 := by dsimp [z]; exact Circle.norm_coe _
          rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num
  have hlim : Tendsto (fun N : ℕ ↦ if N = 0 then (1 : ℝ) else (1 / (N : ℝ)) * (2 / ‖1 - z‖))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * (2 / ‖1 - z‖)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 / ‖1 - z‖)
    refine h1.congr' ?_; filter_upwards [eventually_ne_atTop 0] with N hN; simp [hN]
  exact squeeze_zero_norm hbound hlim

private lemma injOn_coe_unitAddCircle_Ioc (c : ℝ) :
    Set.InjOn ((↑) : ℝ → UnitAddCircle) (Set.Ioc c (c + 1)) := by
  intro x hx y hy hxy
  rcases AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hxy) with ⟨z, hz⟩
  simp only [zsmul_eq_mul, mul_one] at hz
  have hlo : (-1 : ℤ) < z := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [hx.1, hy.2, hz])
  have hhi : z < (1 : ℤ) := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [hx.2, hy.1, hz])
  have hz0 : z = 0 := by omega
  subst hz0; simp at hz; linarith

private lemma haarAddCircle_image_Ioc_subset {c : ℝ} {E : Set ℝ} (hE_sub : E ⊆ Set.Ioc c (c + 1))
    (himg_meas : MeasurableSet (((↑) : ℝ → UnitAddCircle) '' E)) :
    AddCircle.haarAddCircle (((↑) : ℝ → UnitAddCircle) '' E) = volume E := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  rw [← hvol]
  have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' ((↑) '' E) ∩ Set.Ioc c (c + 1) = E := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_image]
    refine ⟨?_, fun hx ↦ ⟨⟨x, hx, rfl⟩, hE_sub hx⟩⟩
    rintro ⟨⟨y, hy, hyx⟩, hxI⟩; rwa [← injOn_coe_unitAddCircle_Ioc c (hE_sub hy) hxI hyx]
  rw [← (UnitAddCircle.measurePreserving_mk c).measure_preimage himg_meas.nullMeasurableSet,
    Measure.restrict_apply (himg_meas.preimage (by fun_prop)), hpre]

private lemma isOpen_image_coe_Ioo (a b : ℝ) :
    IsOpen (((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b) :=
  QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_Ioo

private lemma haarAddCircle_image_Ioo {a b : ℝ} (hab1 : b - a ≤ 1) :
    AddCircle.haarAddCircle (((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b) =
      ENNReal.ofReal (b - a) := by
  rw [haarAddCircle_image_Ioc_subset (c := a)
      (fun x (hx : x ∈ Set.Ioo a b) ↦ ⟨hx.1, by linarith [hx.2]⟩)
      (isOpen_image_coe_Ioo a b).measurableSet,
    Real.volume_Ioo]

private lemma haarAddCircle_image_Icc {a b : ℝ} (hab1 : b - a < 1) :
    AddCircle.haarAddCircle (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
  rw [haarAddCircle_image_Ioc_subset (c := a - (1 - (b - a)) / 2)
      (fun x (hx : x ∈ Set.Icc a b) ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (isCompact_Icc.image (by fun_prop)).isClosed.measurableSet,
    Real.volume_Icc]

private lemma measure_image_Icc_le_of_nested_Ioo {a : ℕ → ℕ} {B C : ℕ}
    (ha_growth : ∀ n ≥ 1, a n ≤ B * n)
    (ha_fin : ∀ m : ℕ, {n : ℕ | a n = m}.Finite)
    (ha_fiber : ∀ m : ℕ, {n : ℕ | a n = m}.ncard ≤ C)
    {α : ℝ} (hα : Irrational α) {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ α * (a n : ℝ))) atTop (𝓝 μ))
    {lo hi lo' hi' : ℝ} (hlohi : lo ≤ hi) (hlo' : lo' < lo) (hhi' : hi < hi')
    (hlen' : hi' - lo' < 1) :
    (μ : Measure UnitAddCircle) (((↑) : ℝ → UnitAddCircle) '' Set.Icc lo hi) ≤
      ENNReal.ofReal ((B : ℝ) * (C : ℝ) * (hi' - lo')) := by
  classical
  let K : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Icc lo hi
  let U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo lo' hi'
  have hK_closed : IsClosed K := (isCompact_Icc.image (by fun_prop)).isClosed
  have hKU : K ⊆ U := image_mono fun x hx ↦ ⟨lt_of_lt_of_le hlo' hx.1, lt_of_le_of_lt hx.2 hhi'⟩
  obtain ⟨f, hf0, hf1, hf_Icc⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_image_coe_Ioo lo' hi').isClosed_compl hK_closed
    (Set.disjoint_compl_left_iff_subset.mpr hKU)
  have hμ_int :=
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ)
      (BoundedContinuousFunction.mkOfCompact f)
  have hμ_K_le :
      (μ : Measure UnitAddCircle) K ≤ ENNReal.ofReal (∫ x, f x ∂(μ : Measure UnitAddCircle)) := by
    rw [ofReal_integral_eq_lintegral_ofReal
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (Eventually.of_forall fun x ↦ (hf_Icc x).1),
      ← setLIntegral_one K, ← lintegral_indicator hK_closed.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]; simp [hf1 hxK]
    · rw [Set.indicator_of_notMem hxK]; exact zero_le
  have hB_pos : 1 ≤ B := by
    by_contra hB0; have hB_eq0 : B = 0 := by omega
    exact Set.Ici_infinite (1 : ℕ)
      ((ha_fin 0).subset fun n hn ↦ by have := ha_growth n hn; simpa [hB_eq0] using this)
  have hstep_eps : ∀ ε > 0, hi' - lo' + 2 * ε < 1 →
      ∫ x, f x ∂(μ : Measure UnitAddCircle) ≤ (B : ℝ) * (C : ℝ) * (hi' - lo' + 2 * ε) := by
    intro ε hε hlen''
    let K' : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Icc lo' hi'
    let U'' : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (lo' - ε) (hi' + ε)
    have hK'_closed : IsClosed K' := (isCompact_Icc.image (by fun_prop)).isClosed
    obtain ⟨g, hg0, hg1, hg_Icc⟩ := exists_continuous_zero_one_of_isClosed
      (isOpen_image_coe_Ioo (lo' - ε) (hi' + ε)).isClosed_compl hK'_closed
      (Set.disjoint_compl_left_iff_subset.mpr
        (image_mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have hhaar_g :=
      (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
        (tendsto_empiricalCircleMeasure_irrational_nat hα))
        (BoundedContinuousFunction.mkOfCompact g)
    have hg_int_le : ∫ x, g x ∂AddCircle.haarAddCircle ≤ hi' - lo' + 2 * ε := by
      refine (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp ?_
      rw [ofReal_integral_eq_lintegral_ofReal
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (Eventually.of_forall fun x ↦ (hg_Icc x).1)]
      calc ∫⁻ x, ENNReal.ofReal (g x) ∂AddCircle.haarAddCircle
          ≤ ∫⁻ x in U'', (1 : ℝ≥0∞) ∂AddCircle.haarAddCircle := by
            rw [← lintegral_indicator (isOpen_image_coe_Ioo _ _).measurableSet]
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ U''
            · dsimp only [U''] at hx; rw [Set.indicator_of_mem hx]
              exact ENNReal.ofReal_le_one.mpr (hg_Icc x).2
            · dsimp only [U''] at hx; rw [Set.indicator_of_notMem hx]; simp [hg0 hx]
        _ = AddCircle.haarAddCircle U'' := by simp
        _ = ENNReal.ofReal ((hi' + ε) - (lo' - ε)) := haarAddCircle_image_Ioo (by linarith)
        _ = ENNReal.ofReal (hi' - lo' + 2 * ε) := by congr 1; ring
    have hμn_bound : ∀ n : ℕ, 1 ≤ n →
        ∫ x, f x ∂(empiricalCircleMeasure (fun j ↦ α * (a j : ℝ)) n : Measure UnitAddCircle) ≤
          (1 : ℝ) / (n : ℝ) + (C : ℝ) * (((B * n + 1 : ℕ) : ℝ) / (n : ℝ)) *
            ∫ x, g x ∂(empiricalCircleMeasure (fun m : ℕ ↦ α * (m : ℝ)) (B * n + 1) :
              Measure UnitAddCircle) := by
      intro n hn
      rw [integral_empiricalCircleMeasure_continuous _ (by omega : n ≠ 0) f,
        integral_empiricalCircleMeasure_continuous _ (by omega : B * n + 1 ≠ 0) g]
      let S := (Finset.range n).filter (fun j ↦ ((α * (a j : ℝ) : ℝ) : UnitAddCircle) ∈ U)
      have hsum_f :
          ∑ j ∈ Finset.range n, f ((α * (a j : ℝ) : ℝ) : UnitAddCircle) ≤ (S.card : ℝ) := by
        have h1 : ∑ j ∈ Finset.range n, f ((α * (a j : ℝ) : ℝ) : UnitAddCircle) ≤
            ∑ j ∈ Finset.range n,
              if ((α * (a j : ℝ) : ℝ) : UnitAddCircle) ∈ U then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs with hj
          · exact (hf_Icc _).2
          · simp [hf0 hj]
        simpa [S, Finset.sum_boole] using h1
      let S' := S.erase 0
      have hS_card : S.card ≤ 1 + S'.card := by
        dsimp only [S']
        by_cases h0 : 0 ∈ S
        · rw [← Finset.card_erase_add_one h0]; omega
        · rw [Finset.erase_eq_of_notMem h0]; omega
      let T := (Finset.range (B * n + 1)).filter
        (fun (m : ℕ) ↦ ((α * (m : ℝ) : ℝ) : UnitAddCircle) ∈ K')
      have hS'_card : S'.card ≤ C * T.card := by
        have himg_sub : S'.image a ⊆ T := by
          intro m hm; rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          have hj_ne0 : j ≠ 0 := Finset.ne_of_mem_erase hj
          obtain ⟨hj_range, hjU⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ?_, (image_mono Ioo_subset_Icc_self) hjU⟩
          have := ha_growth j (by omega)
          have := Nat.mul_le_mul_left B (Finset.mem_range.mp hj_range).le; omega
        calc S'.card = ∑ m ∈ S'.image a, (S'.filter (fun j ↦ a j = m)).card :=
              Finset.card_eq_sum_card_image a S'
          _ ≤ ∑ m ∈ T, (S'.filter (fun j ↦ a j = m)).card := Finset.sum_le_sum_of_subset himg_sub
          _ ≤ ∑ _m ∈ T, C := Finset.sum_le_sum fun m _ ↦ by
              have hsub : (↑(S'.filter (fun j ↦ a j = m)) : Set ℕ) ⊆ {j : ℕ | a j = m} :=
                fun j hj ↦ (Finset.mem_filter.mp hj).2
              have hnc := Set.ncard_le_ncard hsub (ha_fin m)
              rw [Set.ncard_coe_finset] at hnc; exact le_trans hnc (ha_fiber m)
          _ = C * T.card := by simp [Nat.mul_comm]
      have hT_le_sum : (T.card : ℝ) ≤
          ∑ m ∈ Finset.range (B * n + 1), g ((α * (m : ℝ) : ℝ) : UnitAddCircle) := by
        have h1 : (T.card : ℝ) = ∑ m ∈ Finset.range (B * n + 1),
            if ((α * (m : ℝ) : ℝ) : UnitAddCircle) ∈ K' then (1 : ℝ) else 0 := by simp [T]
        rw [h1]; refine Finset.sum_le_sum fun m _ ↦ ?_
        split_ifs with hm
        · simp [hg1 hm]
        · exact (hg_Icc _).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hMn_pos : (0 : ℝ) < ((B * n + 1 : ℕ) : ℝ) := by positivity
      have hcard_R : (S.card : ℝ) ≤ 1 + (C : ℝ) * (T.card : ℝ) := by
        exact_mod_cast le_trans hS_card (Nat.add_le_add_left hS'_card 1)
      calc (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, f ((α * (a j : ℝ) : ℝ) : UnitAddCircle)
          ≤ (1 / (n : ℝ)) * (S.card : ℝ) := mul_le_mul_of_nonneg_left hsum_f (by positivity)
        _ ≤ (1 / (n : ℝ)) * (1 + (C : ℝ) * (T.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hcard_R (by positivity)
        _ ≤ (1 / (n : ℝ)) * (1 + (C : ℝ) *
              ∑ m ∈ Finset.range (B * n + 1), g ((α * (m : ℝ) : ℝ) : UnitAddCircle)) := by gcongr
        _ = (1 : ℝ) / (n : ℝ) + (C : ℝ) * (((B * n + 1 : ℕ) : ℝ) / (n : ℝ)) *
              ((1 / ((B * n + 1 : ℕ) : ℝ)) *
                ∑ m ∈ Finset.range (B * n + 1), g ((α * (m : ℝ) : ℝ) : UnitAddCircle)) := by
            field_simp [hn_pos.ne', hMn_pos.ne']
    have h_rhs_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) +
        (C : ℝ) * (((B * n + 1 : ℕ) : ℝ) / (n : ℝ)) *
          ∫ x, g x ∂(empiricalCircleMeasure (fun m : ℕ ↦ α * (m : ℝ)) (B * n + 1) :
            Measure UnitAddCircle)) atTop
        (𝓝 (0 + (C : ℝ) * (B : ℝ) * ∫ x, g x ∂AddCircle.haarAddCircle)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa [one_div, Function.comp_def] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ ↦ ((B * n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (B : ℝ)) := by
        have heq : ∀ᶠ n : ℕ in atTop,
            ((B * n + 1 : ℕ) : ℝ) / (n : ℝ) = (B : ℝ) + 1 / (n : ℝ) := by
          filter_upwards [eventually_ne_atTop 0] with n hn
          have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          push_cast; field_simp [hnpos.ne']
        exact (by simpa using tendsto_const_nhds.add h1 :
          Tendsto (fun n : ℕ ↦ (B : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 (B : ℝ))).congr'
          (heq.mono fun _ h ↦ h.symm)
      have hstep_mono : StrictMono (fun n : ℕ ↦ B * n + 1) :=
        strictMono_nat_of_lt_succ fun n ↦
          Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) hB_pos) 1
      exact h1.add ((tendsto_const_nhds.mul h2).mul (hhaar_g.comp hstep_mono.tendsto_atTop))
    rw [zero_add] at h_rhs_lim
    have h_int_le : ∫ x, f x ∂(μ : Measure UnitAddCircle) ≤
        (C : ℝ) * (B : ℝ) * ∫ x, g x ∂AddCircle.haarAddCircle := by
      refine le_of_tendsto_of_tendsto hμ_int h_rhs_lim ?_
      filter_upwards [eventually_ge_atTop 1] with n hn; exact hμn_bound n hn
    nlinarith [mul_le_mul_of_nonneg_left hg_int_le (show 0 ≤ (C : ℝ) * (B : ℝ) by positivity)]
  have h_int_f_le : ∫ x, f x ∂(μ : Measure UnitAddCircle) ≤ (B : ℝ) * (C : ℝ) * (hi' - lo') := by
    let rem : ℝ := (1 - (hi' - lo')) / 4
    have hrem_pos : 0 < rem := by dsimp [rem]; linarith
    have htend :
        Tendsto (fun k : ℕ ↦ (B : ℝ) * (C : ℝ) * (hi' - lo' + 2 * (rem / ((k : ℝ) + 1))))
          atTop (𝓝 ((B : ℝ) * (C : ℝ) * (hi' - lo' + 2 * 0))) := by
      have h1 : Tendsto (fun k : ℕ ↦ rem / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul rem
      exact tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul h1))
    rw [mul_zero, add_zero] at htend
    refine ge_of_tendsto' htend fun k ↦ hstep_eps (rem / ((k : ℝ) + 1)) (by positivity) ?_
    have : rem / ((k : ℝ) + 1) ≤ rem :=
      div_le_self hrem_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    dsimp [rem] at this ⊢; linarith
  exact le_trans hμ_K_le (ENNReal.ofReal_le_ofReal h_int_f_le)

private lemma measure_singleton_zero_of_linear_growth {a : ℕ → ℕ} {B C : ℕ}
    (ha_growth : ∀ n ≥ 1, a n ≤ B * n) (ha_fin : ∀ m : ℕ, {n : ℕ | a n = m}.Finite)
    (ha_fiber : ∀ m : ℕ, {n : ℕ | a n = m}.ncard ≤ C) {α : ℝ} (hα : Irrational α)
    {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ α * (a n : ℝ))) atTop (𝓝 μ))
    (x : UnitAddCircle) : (μ : Measure UnitAddCircle) {x} = 0 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [show ({(t : UnitAddCircle)} : Set UnitAddCircle) = (↑) '' Set.Icc t t by simp]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * (B : ℝ) * (C : ℝ) + 1) / (ε : ℝ))
  let w : ℝ := 1 / (4 * ((m : ℝ) + 1))
  have hw : 0 < w := by positivity
  have hnest := measure_image_Icc_le_of_nested_Ioo ha_growth ha_fin ha_fiber hα hμ
    (lo := t) (hi := t) (lo' := t - w) (hi' := t + w) le_rfl (by linarith) (by linarith) (by
      dsimp [w]
      have : 1 / (4 * ((m : ℝ) + 1)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      linarith)
  have hbound : ENNReal.ofReal ((B : ℝ) * (C : ℝ) * ((t + w) - (t - w))) ≤ (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg ε)]
    rw [div_lt_iff₀ hεR] at hm
    have heq : (B : ℝ) * (C : ℝ) * ((t + w) - (t - w)) =
        ((B : ℝ) * (C : ℝ)) / (2 * ((m : ℝ) + 1)) := by
      dsimp [w]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
    rw [heq, div_le_iff₀ (by positivity)]; nlinarith
  exact le_trans hnest (by simpa using hbound)

private lemma measure_image_Icc_le_four_mul {a : ℕ → ℕ} {B C : ℕ}
    (ha_growth : ∀ n ≥ 1, a n ≤ B * n) (ha_fin : ∀ m : ℕ, {n : ℕ | a n = m}.Finite)
    (ha_fiber : ∀ m : ℕ, {n : ℕ | a n = m}.ncard ≤ C) {α : ℝ} (hα : Irrational α)
    {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ α * (a n : ℝ))) atTop (𝓝 μ))
    {lo hi : ℝ} (hlohi : lo ≤ hi) (hlen : hi - lo < 1 / 2) :
    (μ : Measure UnitAddCircle) (((↑) : ℝ → UnitAddCircle) '' Set.Icc lo hi) ≤
      4 * (B : ℝ≥0∞) * (C : ℝ≥0∞) *
        AddCircle.haarAddCircle (((↑) : ℝ → UnitAddCircle) '' Set.Icc lo hi) := by
  by_cases heq : lo = hi
  · subst heq
    rw [show ((↑) : ℝ → UnitAddCircle) '' Set.Icc lo lo = {(lo : UnitAddCircle)} by simp,
      measure_singleton_zero_of_linear_growth ha_growth ha_fin ha_fiber hα hμ]; exact bot_le
  · have hlt : lo < hi := lt_of_le_of_ne hlohi heq
    let δ : ℝ := (hi - lo) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hlt)
    have hnest := measure_image_Icc_le_of_nested_Ioo ha_growth ha_fin ha_fiber hα hμ
      (lo := lo) (hi := hi) (lo' := lo - δ) (hi' := hi + δ) hlohi (by linarith) (by linarith)
      (by dsimp [δ]; linarith)
    rw [haarAddCircle_image_Icc (by linarith)]
    have hcast : 4 * (B : ℝ≥0∞) * (C : ℝ≥0∞) * ENNReal.ofReal (hi - lo) =
        ENNReal.ofReal (4 * (B : ℝ) * (C : ℝ) * (hi - lo)) := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_natCast B,
        ← ENNReal.ofReal_natCast C, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [hcast]; refine le_trans hnest (ENNReal.ofReal_le_ofReal ?_)
    have heq2 : (hi + δ) - (lo - δ) = 2 * (hi - lo) := by dsimp [δ]; ring
    rw [heq2]; nlinarith [show 0 ≤ (B : ℝ) * (C : ℝ) by positivity]

private lemma measure_image_Ioo_le_four_mul {a : ℕ → ℕ} {B C : ℕ}
    (ha_growth : ∀ n ≥ 1, a n ≤ B * n) (ha_fin : ∀ m : ℕ, {n : ℕ | a n = m}.Finite)
    (ha_fiber : ∀ m : ℕ, {n : ℕ | a n = m}.ncard ≤ C) {α : ℝ} (hα : Irrational α)
    {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ α * (a n : ℝ))) atTop (𝓝 μ))
    {lo hi : ℝ} (hlohi : lo ≤ hi) (hlen : hi - lo < 1 / 2) :
    (μ : Measure UnitAddCircle) (((↑) : ℝ → UnitAddCircle) '' Set.Ioo lo hi) ≤
      4 * (B : ℝ≥0∞) * (C : ℝ≥0∞) *
        AddCircle.haarAddCircle (((↑) : ℝ → UnitAddCircle) '' Set.Ioo lo hi) := by
  by_cases heq : lo = hi
  · subst heq; simp
  · have hlt : lo < hi := lt_of_le_of_ne hlohi heq
    let d : ℝ := hi - lo
    let lo_n : ℕ → ℝ := fun k ↦ lo + d / ((k : ℝ) + 3)
    let hi_n : ℕ → ℝ := fun k ↦ hi - d / ((k : ℝ) + 3)
    have hmono : Monotone fun k : ℕ ↦ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (lo_n k) (hi_n k) :=
      fun p q hpq ↦ image_mono fun x hx ↦ by
        have hdiv : d / ((q : ℝ) + 3) ≤ d / ((p : ℝ) + 3) :=
          div_le_div_of_nonneg_left (by dsimp [d]; linarith) (by positivity)
            (by exact_mod_cast (by omega : p + 3 ≤ q + 3))
        dsimp [lo_n, hi_n] at hx ⊢; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hunion : (((↑) : ℝ → UnitAddCircle) '' Set.Ioo lo hi) =
        ⋃ k : ℕ, ((↑) : ℝ → UnitAddCircle) '' Set.Icc (lo_n k) (hi_n k) := by
      rw [← image_iUnion]; congr 1; ext x; simp only [mem_Ioo, mem_iUnion, mem_Icc]
      refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun ⟨k, hx1, hx2⟩ ↦ ?_⟩
      · obtain ⟨k, hk⟩ := exists_nat_gt (d / min (x - lo) (hi - x))
        have hmin_pos : 0 < min (x - lo) (hi - x) := lt_min (by linarith) (by linarith)
        have hdiv_lt : d / ((k : ℝ) + 3) < min (x - lo) (hi - x) := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 := lt_of_lt_of_le hk (Nat.cast_le.mpr (by omega : k ≤ k + 3))
          rw [div_lt_iff₀ hmin_pos] at h1; push_cast at h1; nlinarith
        exact ⟨k, by dsimp [lo_n]; linarith [min_le_left (x - lo) (hi - x)],
          by dsimp [hi_n]; linarith [min_le_right (x - lo) (hi - x)]⟩
      · have : 0 < d / ((k : ℝ) + 3) := by dsimp [d]; positivity
        dsimp [lo_n, hi_n] at hx1 hx2; exact ⟨by linarith, by linarith⟩
    rw [hunion, hmono.measure_iUnion]; refine iSup_le fun k ↦ ?_
    have hk_le : lo_n k ≤ hi_n k := by
      have : d / ((k : ℝ) + 3) ≤ d / 3 :=
        div_le_div_of_nonneg_left (by dsimp [d]; linarith) (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      dsimp [lo_n, hi_n, d] at this ⊢; linarith
    have hk_len : hi_n k - lo_n k < 1 / 2 := by
      have : 0 < d / ((k : ℝ) + 3) := by dsimp [d]; positivity
      dsimp [lo_n, hi_n]; linarith
    refine le_trans (measure_image_Icc_le_four_mul ha_growth ha_fin ha_fiber hα hμ hk_le hk_len) ?_
    gcongr; exact le_iSup (fun j ↦ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (lo_n j) (hi_n j)) k

private lemma exists_countable_disjoint_Ioo_of_isOpen_Ioo {V : Set ℝ} (hV_open : IsOpen V)
    (hV_sub : V ⊆ Set.Ioo (0 : ℝ) 1) :
    ∃ (ι : Type) (_ : Countable ι) (a b : ι → ℝ) (N : Set ℝ),
      N.Countable ∧ N ⊆ V ∧
      (∀ i, a i ≤ b i ∧ b i - a i < 1 / 2 ∧ Set.Ioo (a i) (b i) ⊆ V) ∧
      Pairwise (Function.onFun Disjoint (fun i ↦ Set.Ioo (a i) (b i))) ∧
      V = (⋃ i, Set.Ioo (a i) (b i)) ∪ N := by
  let Q : Set ℚ := {q : ℚ | (q : ℝ) ∈ V}
  let l : Q → ℝ := fun q ↦ sInf {s : ℝ | s ≤ (q.1 : ℝ) ∧ Set.Icc s (q.1 : ℝ) ⊆ V}
  let r : Q → ℝ := fun q ↦ sSup {t : ℝ | (q.1 : ℝ) ≤ t ∧ Set.Icc (q.1 : ℝ) t ⊆ V}
  have hl_mem : ∀ q : Q, (q.1 : ℝ) ∈ {s : ℝ | s ≤ (q.1 : ℝ) ∧ Set.Icc s (q.1 : ℝ) ⊆ V} :=
    fun q ↦ ⟨le_rfl, by rw [Set.Icc_self]; exact Set.singleton_subset_iff.mpr q.2⟩
  have hr_mem : ∀ q : Q, (q.1 : ℝ) ∈ {t : ℝ | (q.1 : ℝ) ≤ t ∧ Set.Icc (q.1 : ℝ) t ⊆ V} :=
    fun q ↦ ⟨le_rfl, by rw [Set.Icc_self]; exact Set.singleton_subset_iff.mpr q.2⟩
  have hl_bdd : ∀ q : Q, BddBelow {s : ℝ | s ≤ (q.1 : ℝ) ∧ Set.Icc s (q.1 : ℝ) ⊆ V} := fun q ↦
    ⟨0, fun s hs ↦ (hV_sub (hs.2 ⟨le_rfl, hs.1⟩)).1.le⟩
  have hr_bdd : ∀ q : Q, BddAbove {t : ℝ | (q.1 : ℝ) ≤ t ∧ Set.Icc (q.1 : ℝ) t ⊆ V} := fun q ↦
    ⟨1, fun t ht ↦ (hV_sub (ht.2 ⟨ht.1, le_rfl⟩)).2.le⟩
  have hl_lt_q : ∀ q : Q, l q < (q.1 : ℝ) := fun q ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (q.1 : ℝ) q.2
    have hmem : (q.1 : ℝ) - ε / 2 ∈ {s : ℝ | s ≤ (q.1 : ℝ) ∧ Set.Icc s (q.1 : ℝ) ⊆ V} :=
      ⟨by linarith, fun x hx ↦ hball (Metric.mem_ball.mpr
        (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]))⟩
    exact lt_of_le_of_lt (csInf_le (hl_bdd q) hmem) (by linarith)
  have hq_lt_r : ∀ q : Q, (q.1 : ℝ) < r q := fun q ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (q.1 : ℝ) q.2
    have hmem : (q.1 : ℝ) + ε / 2 ∈ {t : ℝ | (q.1 : ℝ) ≤ t ∧ Set.Icc (q.1 : ℝ) t ⊆ V} :=
      ⟨by linarith, fun x hx ↦ hball (Metric.mem_ball.mpr
        (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]))⟩
    exact lt_of_lt_of_le (by linarith) (le_csSup (hr_bdd q) hmem)
  have hIoo_sub : ∀ q : Q, Set.Ioo (l q) (r q) ⊆ V := fun q x hx ↦ by
    rcases le_total x (q.1 : ℝ) with hxq | hqx
    · obtain ⟨s, hs, hsl⟩ := exists_lt_of_csInf_lt ⟨(q.1 : ℝ), hl_mem q⟩ hx.1
      exact hs.2 ⟨hsl.le, hxq⟩
    · obtain ⟨t, ht, hrt⟩ := exists_lt_of_lt_csSup ⟨(q.1 : ℝ), hr_mem q⟩ hx.2
      exact ht.2 ⟨hqx, hrt.le⟩
  have hl_notMem : ∀ q : Q, l q ∉ V := fun q hlV ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (l q) hlV
    have hmem : l q - ε / 2 ∈ {s : ℝ | s ≤ (q.1 : ℝ) ∧ Set.Icc s (q.1 : ℝ) ⊆ V} := by
      refine ⟨by linarith [hl_lt_q q], fun x hx ↦ ?_⟩
      rcases le_total x (l q + ε / 2) with hxl | hxr
      · exact hball (Metric.mem_ball.mpr
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hxl]))
      · exact hIoo_sub q ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 (hq_lt_r q)⟩
    linarith [csInf_le (hl_bdd q) hmem]
  have hr_notMem : ∀ q : Q, r q ∉ V := fun q hrV ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (r q) hrV
    have hmem : r q + ε / 2 ∈ {t : ℝ | (q.1 : ℝ) ≤ t ∧ Set.Icc (q.1 : ℝ) t ⊆ V} := by
      refine ⟨by linarith [hq_lt_r q], fun x hx ↦ ?_⟩
      rcases le_total (r q - ε / 2) x with hxr | hxl
      · exact hball (Metric.mem_ball.mpr
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.2, hxr]))
      · exact hIoo_sub q ⟨lt_of_lt_of_le (hl_lt_q q) hx.1, by linarith⟩
    linarith [le_csSup (hr_bdd q) hmem]
  have hIoo_eq_or_disj : ∀ q₁ q₂ : Q,
      Set.Ioo (l q₁) (r q₁) = Set.Ioo (l q₂) (r q₂) ∨
        Disjoint (Set.Ioo (l q₁) (r q₁)) (Set.Ioo (l q₂) (r q₂)) := fun q₁ q₂ ↦ by
    by_cases hdisj : Disjoint (Set.Ioo (l q₁) (r q₁)) (Set.Ioo (l q₂) (r q₂))
    · exact Or.inr hdisj
    · left; obtain ⟨z, hz1, hz2⟩ := Set.not_disjoint_iff.mp hdisj
      have hl_eq : l q₁ = l q₂ := by
        rcases lt_trichotomy (l q₁) (l q₂) with hlt | heql | hgt
        · exact absurd (hIoo_sub q₁ ⟨hlt, lt_trans hz2.1 hz1.2⟩) (hl_notMem q₂)
        · exact heql
        · exact absurd (hIoo_sub q₂ ⟨hgt, lt_trans hz1.1 hz2.2⟩) (hl_notMem q₁)
      have hr_eq : r q₁ = r q₂ := by
        rcases lt_trichotomy (r q₁) (r q₂) with hlt | heqr | hgt
        · exact absurd (hIoo_sub q₂ ⟨lt_trans hz2.1 hz1.2, hlt⟩) (hr_notMem q₁)
        · exact heqr
        · exact absurd (hIoo_sub q₁ ⟨lt_trans hz1.1 hz2.2, hgt⟩) (hr_notMem q₂)
      rw [hl_eq, hr_eq]
  let Pairs := Set.range (fun q : Q ↦ (l q, r q))
  have hPairs_cnt : Pairs.Countable := Set.countable_range _
  have : Countable Pairs := hPairs_cnt.to_subtype
  let ι := Pairs × Fin 3
  let a : ι → ℝ := fun ⟨p, k⟩ ↦ p.1.1 + (k : ℝ) * (p.1.2 - p.1.1) / 3
  let b : ι → ℝ := fun ⟨p, k⟩ ↦ p.1.1 + ((k : ℝ) + 1) * (p.1.2 - p.1.1) / 3
  let N : Set ℝ :=
    Set.range (fun p : Pairs ↦ p.1.1 + (p.1.2 - p.1.1) / 3) ∪
      Set.range (fun p : Pairs ↦ p.1.1 + 2 * (p.1.2 - p.1.1) / 3)
  have hsub_of : ∀ (p : Pairs) (q : Q) (k : Fin 3), (l q, r q) = p.1 →
      Set.Ioo (a ⟨p, k⟩) (b ⟨p, k⟩) ⊆ Set.Ioo (l q) (r q) := by
    intro p q k hq x hx; dsimp [a, b] at hx; rw [← hq] at hx
    have hlt : l q < r q := lt_trans (hl_lt_q q) (hq_lt_r q)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k.1 ≤ 2)
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hN_sub : N ⊆ V := by
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩) <;> obtain ⟨q, hq⟩ := p.2 <;> dsimp only <;> rw [← hq] <;>
      exact hIoo_sub q ⟨by linarith [hl_lt_q q, hq_lt_r q], by linarith [hl_lt_q q, hq_lt_r q]⟩
  refine ⟨ι, inferInstance, a, b, N,
    (Set.countable_range _).union (Set.countable_range _), hN_sub, ?_, ?_, ?_⟩
  · rintro ⟨p, k⟩; obtain ⟨q, hq⟩ := p.2
    have h0 : 0 ≤ l q :=
      le_csInf ⟨(q.1 : ℝ), hl_mem q⟩ fun s hs ↦ (hV_sub (hs.2 ⟨le_rfl, hs.1⟩)).1.le
    have h1 : r q ≤ 1 :=
      csSup_le ⟨(q.1 : ℝ), hr_mem q⟩ fun t ht ↦ (hV_sub (ht.2 ⟨ht.1, le_rfl⟩)).2.le
    have hl_eq : p.1.1 = l q := by rw [← hq]
    have hr_eq : p.1.2 = r q := by rw [← hq]
    have hlt : p.1.1 < p.1.2 := by rw [hl_eq, hr_eq]; exact lt_trans (hl_lt_q q) (hq_lt_r q)
    have hlen : p.1.2 - p.1.1 ≤ 1 := by linarith
    have hsub_eq : b ⟨p, k⟩ - a ⟨p, k⟩ = (p.1.2 - p.1.1) / 3 := by dsimp [a, b]; ring
    exact ⟨by dsimp [a, b]; linarith, by rw [hsub_eq]; linarith,
      (hsub_of p q k hq).trans (hIoo_sub q)⟩
  · rintro ⟨p₁, k₁⟩ ⟨p₂, k₂⟩ hne
    by_cases hp : p₁ = p₂
    · subst hp; have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
      obtain ⟨q, hq⟩ := p₁.2
      have hlt : 0 < p₁.1.2 - p₁.1.1 := by
        rw [← hq]; exact sub_pos.mpr (lt_trans (hl_lt_q q) (hq_lt_r q))
      rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2; dsimp [a, b] at hx1 hx2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt_k | hgt_k
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast (by omega : k₁.1 + 1 ≤ k₂.1)
        nlinarith [hx1.2, hx2.1]
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast (by omega : k₂.1 + 1 ≤ k₁.1)
        nlinarith [hx1.1, hx2.2]
    · obtain ⟨q₁, hq₁⟩ := p₁.2; obtain ⟨q₂, hq₂⟩ := p₂.2
      have hne_pair : (l q₁, r q₁) ≠ (l q₂, r q₂) := fun h ↦
        hp (Subtype.ext (hq₁.symm.trans (h.trans hq₂)))
      have hdisj_q : Disjoint (Set.Ioo (l q₁) (r q₁)) (Set.Ioo (l q₂) (r q₂)) := by
        rcases hIoo_eq_or_disj q₁ q₂ with heq | hdisj
        · exfalso; apply hne_pair
          have hl1 := lt_trans (hl_lt_q q₁) (hq_lt_r q₁)
          have hl2 := lt_trans (hl_lt_q q₂) (hq_lt_r q₂)
          have h1 := congrArg sInf heq; have h2 := congrArg sSup heq
          rw [csInf_Ioo hl1, csInf_Ioo hl2] at h1; rw [csSup_Ioo hl1, csSup_Ioo hl2] at h2
          exact Prod.ext h1 h2
        · exact hdisj
      exact hdisj_q.mono (hsub_of p₁ q₁ k₁ hq₁) (hsub_of p₂ q₂ k₂ hq₂)
  · ext x; simp only [mem_union, mem_iUnion]
    refine ⟨fun hxV ↦ ?_, ?_⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open x hxV
      obtain ⟨q_rat, hq_rat⟩ :=
        Rat.denseRange_cast.exists_mem_open (s := Set.Ioo x (x + ε / 2)) isOpen_Ioo
          ⟨x + ε / 4, by linarith, by linarith⟩
      let q : Q := ⟨q_rat, hball (Metric.mem_ball.mpr
        (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq_rat.1, hq_rat.2]))⟩
      have hs_mem : x - ε / 2 ∈ {s : ℝ | s ≤ (q.1 : ℝ) ∧ Set.Icc s (q.1 : ℝ) ⊆ V} :=
        ⟨by linarith [hq_rat.1], fun y hy ↦ hball (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hq_rat.2]))⟩
      have hx_in_q : x ∈ Set.Ioo (l q) (r q) :=
        ⟨lt_of_le_of_lt (csInf_le (hl_bdd q) hs_mem) (by linarith), lt_trans hq_rat.1 (hq_lt_r q)⟩
      let p : Pairs := ⟨(l q, r q), ⟨q, rfl⟩⟩
      have hp1 : p.1.1 = l q := rfl; have hp2 : p.1.2 = r q := rfl
      rcases lt_trichotomy x (p.1.1 + (p.1.2 - p.1.1) / 3) with h1 | h1 | h1
      · refine Or.inl ⟨⟨p, 0⟩, ?_⟩
        dsimp [a, b]; norm_num; exact ⟨by linarith [hx_in_q.1, hp1], by linarith⟩
      · exact Or.inr (Or.inl ⟨p, h1.symm⟩)
      · rcases lt_trichotomy x (p.1.1 + 2 * (p.1.2 - p.1.1) / 3) with h2 | h2 | h2
        · refine Or.inl ⟨⟨p, 1⟩, ?_⟩; dsimp [a, b]; norm_num; exact ⟨by linarith, by linarith⟩
        · exact Or.inr (Or.inr ⟨p, h2.symm⟩)
        · refine Or.inl ⟨⟨p, 2⟩, ?_⟩
          dsimp [a, b]; norm_num; exact ⟨by linarith, by linarith [hx_in_q.2, hp2]⟩
    · rintro (⟨⟨p, k⟩, hx⟩ | hxN)
      · obtain ⟨q, hq⟩ := p.2; exact hIoo_sub q (hsub_of p q k hq hx)
      · exact hN_sub hxN

/-! ### Lemma 6.1 and Remark 6.2: General Absolute Continuity and $L^\infty$ Density -/

/-- **Global measure domination (Lemma 6.1 / Remark 6.2)**: If $a : \mathbb{N} \to \mathbb{N}$
satisfies $a_n \le B n$ for all $n \ge 1$ and each natural number $m$ has a finite fiber
$\{n \in \mathbb{N} \mid a_n = m\}$ of cardinality at most $C$, $\alpha \in \mathbb{R}$ is
irrational, and the empirical distributions of $\alpha a_n \bmod 1$ converge weakly to $\mu$,
then $\mu \le 4 B C \cdot \mathrm{haarAddCircle}$ as Borel measures on `UnitAddCircle`. -/
theorem measure_le_four_mul_haarAddCircle_of_linear_growth_bounded_fibers
    {a : ℕ → ℕ} {B C : ℕ} (ha_growth : ∀ n ≥ 1, a n ≤ B * n)
    (ha_fin : ∀ m : ℕ, {n : ℕ | a n = m}.Finite)
    (ha_fiber : ∀ m : ℕ, {n : ℕ | a n = m}.ncard ≤ C)
    {α : ℝ} (hα : Irrational α) {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ α * (a n : ℝ))) atTop (𝓝 μ)) :
    (μ : Measure UnitAddCircle) ≤ (4 * (B : ℝ≥0∞) * (C : ℝ≥0∞)) • AddCircle.haarAddCircle := by
  have hopen : ∀ W : Set UnitAddCircle, IsOpen W →
      (μ : Measure UnitAddCircle) W ≤ 4 * (B : ℝ≥0∞) * (C : ℝ≥0∞) * AddCircle.haarAddCircle W := by
    intro W hW
    let V : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' W ∩ Set.Ioo (0 : ℝ) 1
    have hV_open : IsOpen V := (hW.preimage (by fun_prop)).inter isOpen_Ioo
    obtain ⟨ι, hι_cnt, lo, hi, N, hN_cnt, hN_sub, hIoo_props, hIoo_disj, hV_eq⟩ :=
      exists_countable_disjoint_Ioo_of_isOpen_Ioo hV_open Set.inter_subset_right
    have hW_cover : W ⊆ (⋃ i : ι, ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (lo i) (hi i)) ∪
        (((↑) : ℝ → UnitAddCircle) '' N ∪ {(0 : UnitAddCircle)}) := by
      intro x hxW; by_cases hx0 : x = 0
      · exact Or.inr (Or.inr hx0)
      · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
        let f := Int.fract t
        have hf_eq : (f : UnitAddCircle) = (t : UnitAddCircle) := by
          rw [QuotientAddGroup.eq_iff_sub_mem]
          exact ⟨-⌊t⌋, by simp only [zsmul_eq_mul, mul_one, f, Int.fract, Int.cast_neg]; ring⟩
        have hf_pos : 0 < f := lt_of_le_of_ne (Int.fract_nonneg t) fun hf0 ↦
          hx0 (by rw [← hf_eq, ← hf0, QuotientAddGroup.mk_zero])
        have hfV : f ∈ V := ⟨by simp [hf_eq, hxW], ⟨hf_pos, Int.fract_lt_one t⟩⟩
        rw [hV_eq] at hfV; rw [← hf_eq]
        rcases hfV with hU | hN
        · obtain ⟨i, hi_mem⟩ := mem_iUnion.mp hU
          exact Or.inl (mem_iUnion.mpr ⟨i, ⟨f, hi_mem, rfl⟩⟩)
        · exact Or.inr (Or.inl ⟨f, hN, rfl⟩)
    have hnull_N : (μ : Measure UnitAddCircle)
        (((↑) : ℝ → UnitAddCircle) '' N ∪ {(0 : UnitAddCircle)}) = 0 := by
      rw [← Set.biUnion_of_singleton (((↑) : ℝ → UnitAddCircle) '' N ∪ {(0 : UnitAddCircle)}),
        MeasureTheory.measure_biUnion_null_iff ((hN_cnt.image _).union (Set.countable_singleton _))]
      exact fun x _ ↦ measure_singleton_zero_of_linear_growth ha_growth ha_fin ha_fiber hα hμ x
    have hIoo_meas :
        ∀ i : ι, MeasurableSet (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (lo i) (hi i)) :=
      fun i ↦ (isOpen_image_coe_Ioo (lo i) (hi i)).measurableSet
    have hIoo_disj_img : Pairwise (Function.onFun Disjoint
        (fun i : ι ↦ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (lo i) (hi i))) := by
      intro i j hij; rw [Function.onFun, Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      have hxI : x ∈ Set.Ioc (0 : ℝ) (0 + 1) :=
        ⟨((hIoo_props i).2.2 hx).2.1, by linarith [((hIoo_props i).2.2 hx).2.2]⟩
      have hyI : y ∈ Set.Ioc (0 : ℝ) (0 + 1) :=
        ⟨((hIoo_props j).2.2 hy).2.1, by linarith [((hIoo_props j).2.2 hy).2.2]⟩
      have hxy := injOn_coe_unitAddCircle_Ioc 0 hyI hxI hyx; subst hxy
      exact Set.disjoint_left.mp (hIoo_disj hij) hx hy
    calc (μ : Measure UnitAddCircle) W
        ≤ (μ : Measure UnitAddCircle)
            ((⋃ i : ι, ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (lo i) (hi i)) ∪
              (((↑) : ℝ → UnitAddCircle) '' N ∪ {(0 : UnitAddCircle)})) := measure_mono hW_cover
      _ ≤ (μ : Measure UnitAddCircle)
              (⋃ i : ι, ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (lo i) (hi i)) +
            (μ : Measure UnitAddCircle) (((↑) : ℝ → UnitAddCircle) '' N ∪ {(0 : UnitAddCircle)}) :=
          measure_union_le _ _
      _ = ∑' i : ι,
            (μ : Measure UnitAddCircle) (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (lo i) (hi i)) := by
          rw [hnull_N, add_zero, measure_iUnion hIoo_disj_img hIoo_meas]
      _ ≤ ∑' i : ι, (4 * (B : ℝ≥0∞) * (C : ℝ≥0∞) *
            AddCircle.haarAddCircle (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (lo i) (hi i))) :=
          tsum_le_tsum fun i ↦ measure_image_Ioo_le_four_mul ha_growth ha_fin ha_fiber
            hα hμ (hIoo_props i).1 (hIoo_props i).2.1
      _ = 4 * (B : ℝ≥0∞) * (C : ℝ≥0∞) * ∑' i : ι,
            AddCircle.haarAddCircle (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (lo i) (hi i)) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ 4 * (B : ℝ≥0∞) * (C : ℝ≥0∞) * AddCircle.haarAddCircle W := by
          gcongr; rw [← measure_iUnion hIoo_disj_img hIoo_meas]
          exact measure_mono (iUnion_subset fun i _ ⟨x, hx, hx_eq⟩ ↦
            hx_eq ▸ ((hIoo_props i).2.2 hx).1)
  have : Measure.OuterRegular
      ((4 * (B : ℝ≥0∞) * (C : ℝ≥0∞)) • (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
    Measure.OuterRegular.smul (AddCircle.haarAddCircle : Measure UnitAddCircle) (by finiteness)
  intro S
  rw [Set.measure_eq_iInf_isOpen S (μ : Measure UnitAddCircle),
    Set.measure_eq_iInf_isOpen S ((4 * (B : ℝ≥0∞) * (C : ℝ≥0∞)) • AddCircle.haarAddCircle)]
  refine iInf₂_mono fun W _ ↦ iInf_mono fun hW ↦ ?_
  simpa [smul_apply, smul_eq_mul] using hopen W hW

/-- **Arc bound (Lemma 6.1)**: Under the hypotheses of Lemma 6.1, for every set
`I : Set UnitAddCircle`, $\mu(I) \le 4 B C \cdot \mathrm{haarAddCircle}(I)$. -/
theorem measure_arc_le_of_linear_growth_bounded_fibers
    {a : ℕ → ℕ} {B C : ℕ} (ha_growth : ∀ n ≥ 1, a n ≤ B * n)
    (ha_fin : ∀ m : ℕ, {n : ℕ | a n = m}.Finite)
    (ha_fiber : ∀ m : ℕ, {n : ℕ | a n = m}.ncard ≤ C)
    {α : ℝ} (hα : Irrational α) {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ α * (a n : ℝ))) atTop (𝓝 μ))
    (I : Set UnitAddCircle) :
    (μ : Measure UnitAddCircle) I ≤
      4 * (B : ℝ≥0∞) * (C : ℝ≥0∞) * AddCircle.haarAddCircle I :=
  measure_le_four_mul_haarAddCircle_of_linear_growth_bounded_fibers
    ha_growth ha_fin ha_fiber hα hμ I

/-- **Lemma 6.1**: If $a_1, a_2, \dots \in \mathbb{N}$ satisfies
$a_n \le B n$ for all $n \ge 1$ and each natural number $m$ appears finitely many times with
multiplicity at most $C$, $\alpha$ is irrational, and $\alpha a_n \bmod 1$ converges in distribution
to $\mu$, then $\mu$ is absolutely continuous with respect to Haar measure on `UnitAddCircle`. -/
theorem absolutelyContinuous_of_linear_growth_bounded_fibers
    {a : ℕ → ℕ} {B C : ℕ} (ha_growth : ∀ n ≥ 1, a n ≤ B * n)
    (ha_fin : ∀ m : ℕ, {n : ℕ | a n = m}.Finite)
    (ha_fiber : ∀ m : ℕ, {n : ℕ | a n = m}.ncard ≤ C)
    {α : ℝ} (hα : Irrational α) {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ α * (a n : ℝ))) atTop (𝓝 μ)) :
    (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle :=
  (Measure.absolutelyContinuous_of_le
    (measure_le_four_mul_haarAddCircle_of_linear_growth_bounded_fibers
      ha_growth ha_fin ha_fiber hα hμ)).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)

/-- **Remark 6.2**: Under the hypotheses of Lemma 6.1, the Radon--Nikodym derivative
$\frac{d\mu}{d\,\mathrm{haarAddCircle}}$ is bounded almost everywhere by $4BC$. -/
theorem rnDeriv_le_of_linear_growth_bounded_fibers
    {a : ℕ → ℕ} {B C : ℕ} (ha_growth : ∀ n ≥ 1, a n ≤ B * n)
    (ha_fin : ∀ m : ℕ, {n : ℕ | a n = m}.Finite)
    (ha_fiber : ∀ m : ℕ, {n : ℕ | a n = m}.ncard ≤ C)
    {α : ℝ} (hα : Irrational α) {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ α * (a n : ℝ))) atTop (𝓝 μ)) :
    ∀ᵐ x ∂AddCircle.haarAddCircle,
      (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x ≤
        4 * (B : ℝ≥0∞) * (C : ℝ≥0∞) := by
  have hle := measure_le_four_mul_haarAddCircle_of_linear_growth_bounded_fibers
    ha_growth ha_fin ha_fiber hα hμ
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    ((μ : Measure UnitAddCircle).measurable_rnDeriv AddCircle.haarAddCircle) fun s _ _ ↦ ?_
  calc ∫⁻ x in s, (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x
        ∂AddCircle.haarAddCircle
      ≤ (μ : Measure UnitAddCircle) s := Measure.setLIntegral_rnDeriv_le s
    _ ≤ ((4 * (B : ℝ≥0∞) * (C : ℝ≥0∞)) • AddCircle.haarAddCircle) s := hle s
    _ = ∫⁻ _ in s, (4 * (B : ℝ≥0∞) * (C : ℝ≥0∞)) ∂AddCircle.haarAddCircle := by
        simp [mul_comm]

/-! ### Corollary 6.3 (Repaired) and Counterexample at $\beta = 1 \in \mathbb{Z}[\alpha]$ -/

/-- If a sequence $a : \mathbb{N} \to \mathbb{N}$ satisfies $|a_n - \alpha n| \le C$ for some
$\alpha > 0$ and $C \in \mathbb{R}$, then $a$ has at most linear growth ($a_n \le B n$ for all
$n \ge 1$) and finite fibers of uniformly bounded cardinality ($\#\{n \mid a_n = m\} \le C'$). -/
theorem linear_growth_and_bounded_fibers_of_sub_mul_bounded
    {a : ℕ → ℕ} {α : ℝ} (hα : 0 < α) {C : ℝ}
    (ha : ∀ n : ℕ, |(a n : ℝ) - α * (n : ℝ)| ≤ C) :
    ∃ B C' : ℕ, (∀ n ≥ 1, a n ≤ B * n) ∧
      (∀ m : ℕ, {n : ℕ | a n = m}.Finite ∧ {n : ℕ | a n = m}.ncard ≤ C') := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (ha 0)
  obtain ⟨B, hB⟩ := exists_nat_ge (α + C)
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * C / α)
  refine ⟨B, K + 1, fun n hn ↦ ?_, fun m ↦ ?_⟩
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (a n : ℝ) ≤ α * (n : ℝ) + C := by linarith [(abs_le.mp (ha n)).2]
    have h2 : α * (n : ℝ) + C ≤ (B : ℝ) * (n : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) by linarith]
    exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_mul]; exact le_trans h1 h2)
  · by_cases hne : ({n : ℕ | a n = m} : Set ℕ).Nonempty
    · set S : Set ℕ := {n : ℕ | a n = m}
      set n₀ : ℕ := sInf S
      have hn₀_mem : n₀ ∈ S := Nat.sInf_mem hne
      have hsub : S ⊆ (Finset.Icc n₀ (n₀ + K) : Set ℕ) := by
        intro n hn
        have hn₀_le : n₀ ≤ n := Nat.sInf_le hn
        have han : a n = m := hn; have han₀ : a n₀ = m := hn₀_mem
        have hdiff : α * ((n : ℝ) - (n₀ : ℝ)) ≤ 2 * C := by
          have h1 := abs_le.mp (ha n); have h2 := abs_le.mp (ha n₀)
          rw [han] at h1; rw [han₀] at h2; linarith [h1.1, h2.2]
        have hle_K : (n : ℝ) - (n₀ : ℝ) ≤ (K : ℝ) :=
          le_trans ((le_div_iff₀ hα).mpr (by linarith)) hK
        have hnat : n ≤ n₀ + K := Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hn₀_le, hnat⟩)
      refine ⟨(Finset.Icc n₀ (n₀ + K)).finite_toSet.subset hsub, ?_⟩
      calc S.ncard
          ≤ (Finset.Icc n₀ (n₀ + K) : Set ℕ).ncard :=
            Set.ncard_le_ncard hsub (Finset.Icc n₀ (n₀ + K)).finite_toSet
        _ = (Finset.Icc n₀ (n₀ + K)).card := Set.ncard_coe_finset _
        _ = K + 1 := by rw [Nat.card_Icc]; omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact ⟨Set.finite_empty, by simp⟩

/-- **Corollary 6.3 (repaired, conditional on a given limit measure)**: For any irrational
$\beta \in \mathbb{R}$, any weak limit measure $\mu$ of the empirical distributions of
$\beta H(n) \bmod 1$ is absolutely continuous with respect to Haar measure on `UnitAddCircle`
and has an almost-everywhere bounded Radon--Nikodym derivative. -/
theorem absolutelyContinuous_of_tendsto_hofstadterH_of_irrational
    {β : ℝ} (hβ : Irrational β) {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterH n : ℝ))) atTop (𝓝 μ)) :
    (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle ∧
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᵐ x ∂AddCircle.haarAddCircle,
        (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x ≤ M := by
  obtain ⟨C, hC⟩ := hofstadterH_sub_narayanaRoot_mul_bounded
  obtain ⟨B, C', hgrowth, hfib⟩ :=
    linear_growth_and_bounded_fibers_of_sub_mul_bounded narayanaRoot_pos hC
  refine ⟨absolutelyContinuous_of_linear_growth_bounded_fibers hgrowth
      (fun m ↦ (hfib m).1) (fun m ↦ (hfib m).2) hβ hμ,
    4 * (B : ℝ≥0∞) * (C' : ℝ≥0∞), by finiteness,
    rnDeriv_le_of_linear_growth_bounded_fibers hgrowth
      (fun m ↦ (hfib m).1) (fun m ↦ (hfib m).2) hβ hμ⟩

/-- **Corollary 6.3 (repaired, existence form for irrational multipliers)**: For every irrational
$\beta \in \mathbb{R}$, the empirical distributions of $\beta H(n) \bmod 1$ converge weakly to a
probability measure $\mu$ on `UnitAddCircle` that is absolutely continuous with respect to Haar
measure and has an almost-everywhere bounded Radon--Nikodym derivative. -/
theorem absolutelyContinuous_limitMeasure_hofstadterH_of_irrational
    {β : ℝ} (hβ : Irrational β) :
    ∃ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterH n : ℝ))) atTop (𝓝 μ) ∧
      (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle ∧
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᵐ x ∂AddCircle.haarAddCircle,
        (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x ≤ M := by
  obtain ⟨μ, hμ⟩ := tendsto_empiricalCircleMeasure_hofstadterH β
  exact ⟨μ, hμ, absolutelyContinuous_of_tendsto_hofstadterH_of_irrational hβ hμ⟩

/-- **Corollary 6.3 (repaired, $\mathbb{Z}[\alpha]$ signal form)**: For every irrational
$\beta \in \mathbb{Z}[\alpha]$, the empirical distributions of $\beta H(n) \bmod 1$ converge
weakly to a probability measure $\mu$ on `UnitAddCircle` that is absolutely continuous with
respect to Haar measure and has an almost-everywhere bounded Radon--Nikodym derivative. -/
theorem absolutelyContinuous_limitMeasure_hofstadterH_of_mem_adjoin
    {β : ℝ} (hβ_mem : β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ))
    (hβ : Irrational β) :
    ∃ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterH n : ℝ))) atTop (𝓝 μ) ∧
      (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle ∧
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᵐ x ∂AddCircle.haarAddCircle,
        (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x ≤ M := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterH n : ℝ))) atTop (𝓝 μ) := by
    refine (tendsto_probabilityMeasure_of_forall_fourier_tendsto _ fun d ↦ ?_).imp fun _ h ↦ h.1
    by_cases hd : d = 0
    · subst hd; refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n _; simp
    · obtain ⟨L, hL⟩ :=
        tendsto_weylSum_hofstadterH_of_mem (mul_mem (algebraMap_mem _ d) hβ_mem)
      refine ⟨L, hL.congr' ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [integral_fourier_empiricalCircleMeasure _ _ (by omega : n ≠ 0)]
      congr 1; ext j; simp only [eq_intCast]; ring
  exact ⟨μ, hμ, absolutelyContinuous_of_tendsto_hofstadterH_of_irrational hβ hμ⟩

/-- **Corollary 6.3 (base case $\beta = \alpha$, conditional on a given limit measure)**: Any weak
limit measure $\mu$ of the empirical distributions of $\alpha H(n) \bmod 1$, where
$\alpha = \mathrm{narayanaRoot}$, is absolutely continuous with respect to Haar measure on
`UnitAddCircle` with almost-everywhere bounded Radon--Nikodym derivative. -/
theorem absolutelyContinuous_of_tendsto_hofstadterH_narayanaRoot
    {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ narayanaRoot * (hofstadterH n : ℝ)))
      atTop (𝓝 μ)) :
    (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle ∧
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᵐ x ∂AddCircle.haarAddCircle,
        (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x ≤ M :=
  absolutelyContinuous_of_tendsto_hofstadterH_of_irrational irrational_narayanaRoot hμ

/-- **Corollary 6.3 (base case $\beta = \alpha$, existence form)**: The empirical distributions
of $\alpha H(n) \bmod 1$ converge weakly to a probability measure $\mu$ on `UnitAddCircle` that
is absolutely continuous with respect to Haar measure and has an almost-everywhere bounded
Radon--Nikodym derivative. -/
theorem absolutelyContinuous_limitMeasure_hofstadterH_narayanaRoot :
    ∃ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (empiricalCircleMeasure (fun n ↦ narayanaRoot * (hofstadterH n : ℝ)))
        atTop (𝓝 μ) ∧
      (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle ∧
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᵐ x ∂AddCircle.haarAddCircle,
        (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x ≤ M :=
  absolutelyContinuous_limitMeasure_hofstadterH_of_irrational irrational_narayanaRoot

/-- `1` belongs to $\mathbb{Z}[\alpha]$, showing that the irrationality assumption cannot be
dropped from the $\mathbb{Z}[\alpha]$ extension of Corollary 6.3. -/
theorem one_mem_adjoin_narayanaRoot :
    (1 : ℝ) ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) :=
  one_mem _

/-- For $\beta = 1 \in \mathbb{Z}[\alpha]$, the empirical circle measures of
$1 \cdot H(n) \bmod 1$ converge weakly to `(Measure.dirac (0 : UnitAddCircle)).toProbabilityMeasure`
(in fact they equal $\delta_0$ for all $n$). -/
theorem tendsto_empiricalCircleMeasure_hofstadterH_one :
    Tendsto (empiricalCircleMeasure (fun n ↦ (1 : ℝ) * (hofstadterH n : ℝ))) atTop
      (𝓝 (Measure.dirac (0 : UnitAddCircle)).toProbabilityMeasure) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto]
  intro d
  rw [show ∫ x, (fourier d x : ℂ) ∂((Measure.dirac (0 : UnitAddCircle)).toProbabilityMeasure :
      Measure UnitAddCircle) = 1 by simp]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [integral_fourier_empiricalCircleMeasure _ _ (by omega : n ≠ 0),
    weylSum_of_ne_zero _ (by omega : n ≠ 0)]
  have hz : ∀ j : ℕ, (((d : ℝ) * ((1 : ℝ) * (hofstadterH j : ℝ)) : ℝ) : UnitAddCircle) = 0 := by
    intro j; rw [QuotientAddGroup.eq_zero_iff]; exact ⟨d * (hofstadterH j : ℤ), by simp⟩
  simp_rw [hz]
  simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

/-- The Dirac mass $\delta_0$ on `UnitAddCircle` is not absolutely continuous with respect to
`AddCircle.haarAddCircle`. -/
theorem not_absolutelyContinuous_dirac_zero_haarAddCircle :
    ¬ ((Measure.dirac (0 : UnitAddCircle) : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle) := by
  intro hac
  have hhaar0 : AddCircle.haarAddCircle ({0} : Set UnitAddCircle) = 0 := by
    simp
  exact absurd (hac hhaar0) (by simp)

/-! ### Remark 6.5: Conditional Ulam Corollary -/

/-- **Remark 6.5 (Conditional Ulam Corollary)**: For any strictly increasing sequence
$u : \mathbb{N} \to \mathbb{N}$ with at most linear growth $u_n \le B n$ ($n \ge 1$) and any
irrational $\alpha \in \mathbb{R}$, if $\alpha u_n \bmod 1$ converges in distribution to $\mu$,
then $\mu$ is absolutely continuous with respect to Haar measure on `UnitAddCircle`. -/
theorem absolutelyContinuous_limitMeasure_ulam_conditional
    {u : ℕ → ℕ} (hu_mono : StrictMono u) {B : ℕ} (hu_growth : ∀ n ≥ 1, u n ≤ B * n)
    {α : ℝ} (hα : Irrational α) {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ α * (u n : ℝ))) atTop (𝓝 μ)) :
    (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle := by
  have hsub : ∀ m : ℕ, {n : ℕ | u n = m}.Subsingleton := fun m n₁ hn₁ n₂ hn₂ ↦
    hu_mono.injective (hn₁.trans hn₂.symm)
  exact absolutelyContinuous_of_linear_growth_bounded_fibers (C := 1) hu_growth
    (fun m ↦ (hsub m).finite) (fun m ↦ (Set.ncard_le_one (hsub m).finite).mpr (hsub m)) hα hμ

end Papers.arxiv_2206_00750
