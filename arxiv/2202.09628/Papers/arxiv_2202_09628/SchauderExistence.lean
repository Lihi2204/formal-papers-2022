module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bailleul, H. Eulry, T. Robert,
   "Variational methods for some singular stochastic elliptic PDEs", arXiv:2202.09628v2,
   https://arxiv.org/abs/2202.09628. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09628.Defs
public import TauCeti.Analysis.Convex.SchauderFixedPoint

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Schauder Fixed-Point Existence for the Semilinear Anderson Equation (`arXiv:2202.09628v2`)

Formalization of Section 2.1 (Proposition 1 and the sublinear fixed-point remark) of
I. Bailleul, H. Eulry, and T. Robert, *Variational methods for some singular stochastic elliptic
PDEs* (`arXiv:2202.09628v2`).

## Main declarations

- `Papers.arxiv_2202_09628.nemytskiiRhs`, `Papers.arxiv_2202_09628.norm_nemytskiiRhs_le`,
  `Papers.arxiv_2202_09628.continuous_nemytskiiRhs`: the $L^2(\mathcal{S})$ Nemytskii operator
  $u \mapsto a u + f(\cdot, u)$, its $L^2$ growth bound, and its continuity.
- `Papers.arxiv_2202_09628.exists_solution_schauder_of_mul_lt_one`: quantitative existence of a
  solution $u \in \mathfrak{D}(H)$ to $-H u = a u + f(\cdot, u)$ whenever
  $\|a\|_\infty \|H^{-1}\|_{L^2 \to L^2} < 1$.
- `Papers.arxiv_2202_09628.exists_solution_schauder`: Proposition 1.
- `Papers.arxiv_2202_09628.sublinearRhs`,
  `Papers.arxiv_2202_09628.exists_solution_schauder_sublinear`: Schauder fixed-point existence
  for $-H u = f(\cdot, u)$ under sublinear growth $|f(x, z)| \le C (1 + |z|^{\ell - 1})$ with
  $1 \le \ell < 2$.

## Source correspondence

- `main.tex` (`arXiv:2202.09628v2`), Section 2.1:
  - Proposition 1 (, lines 551–563):
    `exists_solution_schauder_of_mul_lt_one`, `exists_solution_schauder`.
  - Sublinear Schauder remark (lines 571–575): `exists_solution_schauder_sublinear`.

## Formalization notes

None.
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2202_09628

section GeneralMeasure

private theorem aestronglyMeasurable_comp_of_continuous {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {f : X → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {u : X → ℝ} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x ↦ f x (u x)) μ := by
  let u' : X → ℝ := hu.mk u
  have hu' : StronglyMeasurable u' := hu.stronglyMeasurable_mk
  have hsimple : ∀ s : SimpleFunc X ℝ, Measurable (fun x ↦ f x (s x)) := fun s ↦ by
    have hfun : (fun x ↦ f x (s x)) =
        fun x ↦ ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun y ↦ f y c) x := by
      funext x
      rw [Finset.sum_eq_single (s x)]
      · simp
      · intro c _ hne
        simp [Set.indicator_of_notMem, hne.symm]
      · intro hnot
        exact absurd (s.mem_range_self x) hnot
    rw [hfun]
    refine Finset.measurable_sum _ fun c _ ↦ ?_
    have hcont : Continuous (fun y : X ↦ f y c) :=
      hf.comp (continuous_id.prodMk continuous_const)
    exact hcont.measurable.indicator (s.measurableSet_preimage {c})
  have hmeas : Measurable (fun x ↦ f x (u' x)) := by
    refine measurable_of_tendsto_metrizable (f := fun n x ↦ f x (hu'.approx n x))
      (fun n ↦ hsimple (hu'.approx n)) (tendsto_pi_nhds.mpr fun x ↦ ?_)
    have hfx : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
    exact hfx.continuousAt.tendsto.comp (hu'.tendsto_approx x)
  exact hmeas.aestronglyMeasurable.congr
    (hu.ae_eq_mk.symm.mono fun x hx ↦ congrArg (f x) hx)

private theorem eLpNorm_mul_le_of_memLp_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a u : X → ℝ} (ha : MemLp a ∞ μ) (hu : MemLp u 2 μ) :
    eLpNorm (fun x ↦ a x * u x) 2 μ ≤ eLpNorm a ∞ μ * eLpNorm u 2 μ := by
  have ha_ae : ∀ᵐ x ∂μ, ‖a x‖ₑ ≤ eLpNorm a ∞ μ := by
    rw [eLpNorm_exponent_top ha.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hmeas : AEStronglyMeasurable (fun x ↦ a x * u x) μ :=
    ha.aestronglyMeasurable.mul hu.aestronglyMeasurable
  calc eLpNorm (fun x ↦ a x * u x) 2 μ
      ≤ eLpNorm (fun x ↦ (eLpNorm a ∞ μ).toReal * ‖u x‖) 2 μ := by
        refine eLpNorm_mono_ae_real hmeas ?_
        filter_upwards [ha_ae] with x hx
        have ha_le : ‖a x‖ ≤ (eLpNorm a ∞ μ).toReal := by
          have := ENNReal.toReal_mono ha.eLpNorm_ne_top hx
          simpa only [toReal_eNorm] using this
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ha_le (norm_nonneg _)
    _ = ‖(eLpNorm a ∞ μ).toReal‖ₑ * eLpNorm (fun x ↦ ‖u x‖) 2 μ :=
        eLpNorm_const_smul (eLpNorm a ∞ μ).toReal (fun x ↦ ‖u x‖) 2 μ
    _ = eLpNorm a ∞ μ * eLpNorm u 2 μ := by
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal ha.eLpNorm_ne_top, eLpNorm_norm u hu.aestronglyMeasurable]

private theorem memLp_mul_of_memLp_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a u : X → ℝ} (ha : MemLp a ∞ μ) (hu : MemLp u 2 μ) :
    MemLp (fun x ↦ a x * u x) 2 μ :=
  lt_of_le_of_lt (eLpNorm_mul_le_of_memLp_top ha hu)
    (ENNReal.mul_lt_top ha.eLpNorm_lt_top hu.eLpNorm_lt_top)

private theorem norm_toLp_eq_sqrt_integral_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ = Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hsq : ‖hg.toLp g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem eLpNorm_finset_sum_le_two {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (g : ι → X → ℝ) :
    eLpNorm (fun x ↦ ∑ i ∈ s, g i x) 2 μ ≤ ∑ i ∈ s, eLpNorm (g i) 2 μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, g i x) = g a + fun x ↦ ∑ i ∈ s, g i x := by
      funext x
      simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add_right ih _)

private theorem exists_subseq_tendsto_ae_and_l2_envelope {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : Lp ℝ 2 μ} {v : ℕ → Lp ℝ 2 μ} (hv : Tendsto v atTop (𝓝 u)) :
    ∃ (φ : ℕ → ℕ) (G : X → ℝ), StrictMono φ ∧ MemLp G 2 μ ∧ (∀ x, 0 ≤ G x) ∧
      (∀ᵐ x ∂μ, Tendsto (fun k ↦ v (φ k) x) atTop (𝓝 (u x))) ∧
      (∀ᵐ x ∂μ, |u x| ≤ G x ∧ ∀ k, |v (φ k) x| ≤ G x) := by
  have hnorm : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ‖v n - u‖ < (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hlim : Tendsto (fun n ↦ ‖v n - u‖) atTop (𝓝 0) := by
      simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hv
    exact (Metric.tendsto_atTop.mp hlim ((1 / 2 : ℝ) ^ k) (by positivity)).imp fun N hN n hn ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn
  choose N hN using hnorm
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun k prev ↦ max (prev + 1) (N (k + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_bound : ∀ k : ℕ, ‖v (φ k) - u‖ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    cases k with
    | zero => exact (hN 0 (N 0) le_rfl).le
    | succ k => exact (hN (k + 1) _ (le_max_right _ _)).le
  have hdiff_meas : ∀ k : ℕ, AEStronglyMeasurable (fun x ↦ |v (φ k) x - u x|) μ := fun k ↦ by
    have hsub : AEStronglyMeasurable (fun x ↦ v (φ k) x - u x) μ :=
      (Lp.aestronglyMeasurable (v (φ k))).sub (Lp.aestronglyMeasurable u)
    simpa only [Real.norm_eq_abs] using hsub.norm
  let H : X → ℝ≥0∞ := fun x ↦ ∑' k : ℕ, ENNReal.ofReal |v (φ k) x - u x|
  have hH_meas : AEMeasurable H μ := AEMeasurable.tsum fun k ↦
    (hdiff_meas k).aemeasurable.ennreal_ofReal
  have hS_bound : ∀ M : ℕ,
      ∫⁻ x, (∑ k ∈ Finset.range M, ENNReal.ofReal |v (φ k) x - u x|) ^ (2 : ℝ) ∂μ ≤ 4 := by
    intro M
    let fM : X → ℝ := fun x ↦ ∑ k ∈ Finset.range M, |v (φ k) x - u x|
    have hfM_meas : AEStronglyMeasurable fM μ :=
      Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hdiff_meas k
    have hfM_nonneg : ∀ x, 0 ≤ fM x := fun x ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    have hfM_eq : ∀ x, ENNReal.ofReal (fM x) =
        ∑ k ∈ Finset.range M, ENNReal.ofReal |v (φ k) x - u x| := fun x ↦
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ abs_nonneg _
    have hlp_le : eLpNorm fM 2 μ ≤ 2 := by
      calc eLpNorm fM 2 μ
          ≤ ∑ k ∈ Finset.range M, eLpNorm (fun x ↦ |v (φ k) x - u x|) 2 μ :=
            eLpNorm_finset_sum_le_two (Finset.range M) (fun k x ↦ |v (φ k) x - u x|)
        _ = ∑ k ∈ Finset.range M, ENNReal.ofReal ‖v (φ k) - u‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hae : (fun x ↦ |v (φ k) x - u x|) =ᵐ[μ]
                (fun x ↦ ‖(v (φ k) - u : Lp ℝ 2 μ) x‖) :=
              (Lp.coeFn_sub (v (φ k)) u).symm.mono fun x hx ↦ by
                dsimp only
                rw [Real.norm_eq_abs, ← hx, Pi.sub_apply]
            rw [eLpNorm_congr_ae hae, eLpNorm_norm _ (Lp.aestronglyMeasurable (v (φ k) - u)),
              Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        _ ≤ ∑ k ∈ Finset.range M, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
            Finset.sum_le_sum fun k _ ↦ ENNReal.ofReal_le_ofReal (hφ_bound k)
        _ = ENNReal.ofReal (∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity).symm
        _ ≤ ENNReal.ofReal 2 := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
            have hgeom : ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ M) := by
              ring
            linarith
        _ = 2 := by norm_num
    have hsq : eLpNorm fM 2 μ ^ (2 : ℝ) ≤ 4 := by
      calc eLpNorm fM 2 μ ^ (2 : ℝ)
          ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hlp_le (by norm_num)
        _ = 4 := by norm_num
    have heLp : eLpNorm fM 2 μ ^ (2 : ℝ) =
        ∫⁻ x, (∑ k ∈ Finset.range M, ENNReal.ofReal |v (φ k) x - u x|) ^ (2 : ℝ) ∂μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hfM_meas]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
      refine lintegral_congr fun x ↦ ?_
      rw [← hfM_eq x, Real.eNorm_eq_ofReal (hfM_nonneg x)]
    rwa [← heLp]
  have hH_sq_le : ∫⁻ x, H x ^ (2 : ℝ) ∂μ ≤ 4 := by
    have hsup : ∀ x, H x ^ (2 : ℝ) =
        ⨆ M : ℕ, (∑ k ∈ Finset.range M, ENNReal.ofReal |v (φ k) x - u x|) ^ (2 : ℝ) := fun x ↦ by
      have htend : Tendsto (fun M ↦ ∑ k ∈ Finset.range M, ENNReal.ofReal |v (φ k) x - u x|)
          atTop (𝓝 (H x)) := ENNReal.tendsto_nat_tsum _
      have hmono : Monotone (fun M ↦ ∑ k ∈ Finset.range M, ENNReal.ofReal |v (φ k) x - u x|) :=
        fun a b hab ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hab)
      have hrpow : Tendsto
          (fun M ↦ (∑ k ∈ Finset.range M, ENNReal.ofReal |v (φ k) x - u x|) ^ (2 : ℝ))
          atTop (𝓝 (H x ^ (2 : ℝ))) :=
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp htend
      have hmono2 : Monotone
          (fun M ↦ (∑ k ∈ Finset.range M, ENNReal.ofReal |v (φ k) x - u x|) ^ (2 : ℝ)) :=
        fun a b hab ↦ ENNReal.rpow_le_rpow (hmono hab) (by norm_num)
      exact tendsto_nhds_unique hrpow (tendsto_atTop_iSup hmono2)
    have hmeas_M : ∀ M : ℕ,
        AEMeasurable (fun x ↦ (∑ k ∈ Finset.range M, ENNReal.ofReal |v (φ k) x - u x|) ^ (2 : ℝ))
          μ := fun M ↦ by
      have hsum_meas : AEMeasurable
          (fun x ↦ ∑ k ∈ Finset.range M, ENNReal.ofReal |v (φ k) x - u x|) μ :=
        Finset.aemeasurable_fun_sum (Finset.range M) fun k _ ↦
          (hdiff_meas k).aemeasurable.ennreal_ofReal
      exact hsum_meas.pow_const _
    have hmono_ae : ∀ᵐ x ∂μ, Monotone
        (fun M ↦ (∑ k ∈ Finset.range M, ENNReal.ofReal |v (φ k) x - u x|) ^ (2 : ℝ)) :=
      ae_of_all _ fun x a b hab ↦ ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset (Finset.range_mono hab)) (by norm_num)
    simp_rw [hsup]
    rw [lintegral_iSup' hmeas_M hmono_ae]
    exact iSup_le hS_bound
  have hH_lt_top : ∀ᵐ x ∂μ, H x < ⊤ := by
    have hsq_lt : ∀ᵐ x ∂μ, H x ^ (2 : ℝ) < ⊤ :=
      ae_lt_top' (hH_meas.pow_const _) (lt_of_le_of_lt hH_sq_le (by norm_num)).ne
    filter_upwards [hsq_lt] with x hx
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hx
    exact lt_irrefl ⊤ hx
  let G : X → ℝ := fun x ↦ |u x| + (H x).toReal
  have hG_nonneg : ∀ x, 0 ≤ G x := fun x ↦ add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hH_memLp : MemLp (fun x ↦ (H x).toReal) 2 μ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by simp)
      hH_meas.ennreal_toReal.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (lt_of_le_of_lt hH_sq_le (by norm_num))
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by norm_num)
  have hG_memLp : MemLp G 2 μ := (Lp.memLp u).abs.add hH_memLp
  refine ⟨φ, G, hφ_strict, hG_memLp, hG_nonneg, ?_, ?_⟩
  · filter_upwards [hH_lt_top] with x hx
    have hsum_enn : (∑' k : ℕ, ENNReal.ofReal |v (φ k) x - u x|) ≠ ⊤ := hx.ne
    have hsum : Summable (fun k : ℕ ↦ |v (φ k) x - u x|) := by
      have := ENNReal.summable_toReal hsum_enn
      simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using this
    have hzero : Tendsto (fun k : ℕ ↦ |v (φ k) x - u x|) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hzero)
  · filter_upwards [hH_lt_top] with x hx
    refine ⟨le_add_of_nonneg_right ENNReal.toReal_nonneg, fun k ↦ ?_⟩
    have hle_H : ENNReal.ofReal |v (φ k) x - u x| ≤ H x :=
      le_tsum (fun j ↦ ENNReal.ofReal |v (φ j) x - u x|) k
    have hle_real : |v (φ k) x - u x| ≤ (H x).toReal := by
      rw [← ENNReal.toReal_ofReal (abs_nonneg (v (φ k) x - u x))]
      exact ENNReal.toReal_mono hx.ne hle_H
    have htri : |v (φ k) x| ≤ |u x| + |v (φ k) x - u x| := by
      have := abs_add_le (u x) (v (φ k) x - u x)
      simpa using this
    linarith

private theorem rpow_le_mul_add_const {θ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → t ^ θ ≤ ε * t + K := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let M : ℝ := (1 / ε) ^ (1 / (1 - θ))
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (one_div_pos.mpr hε) _
  refine ⟨M ^ θ, Real.rpow_nonneg hM_pos.le θ, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ M
  · have h1 : t ^ θ ≤ M ^ θ := Real.rpow_le_rpow ht hle hθ0
    have h2 : 0 ≤ ε * t := mul_nonneg hε.le ht
    linarith
  · push Not at hle
    have ht_pos : 0 < t := hM_pos.trans hle
    have hpow : 1 / ε ≤ t ^ (1 - θ) := by
      have hMpow : M ^ (1 - θ) = 1 / ε := by
        dsimp only [M]
        rw [← Real.rpow_mul (one_div_pos.mpr hε).le, one_div_mul_cancel h1θ.ne', Real.rpow_one]
      rw [← hMpow]
      exact Real.rpow_le_rpow hM_pos.le hle.le h1θ.le
    have hmul : t ^ θ ≤ ε * t := by
      have h1 : (1 / ε) * (ε * t ^ θ) ≤ t ^ (1 - θ) * (ε * t ^ θ) :=
        mul_le_mul_of_nonneg_right hpow (mul_nonneg hε.le (Real.rpow_nonneg ht θ))
      have hL : (1 / ε) * (ε * t ^ θ) = t ^ θ := by field_simp [hε.ne']
      have hR : t ^ (1 - θ) * (ε * t ^ θ) = ε * t := by
        rw [show t ^ (1 - θ) * (ε * t ^ θ) = ε * (t ^ (1 - θ) * t ^ θ) by ring,
          ← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
      linarith
    have hK : 0 ≤ M ^ θ := Real.rpow_nonneg hM_pos.le θ
    linarith

private theorem rpow_le_one_add {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    t ^ θ ≤ 1 + t := by
  by_cases hle : t ≤ 1
  · have h1 : t ^ θ ≤ 1 ^ θ := Real.rpow_le_rpow ht hle hθ0
    rw [Real.one_rpow] at h1
    linarith
  · push Not at hle
    have h1 : t ^ θ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hle.le hθ1
    rw [Real.rpow_one] at h1
    linarith

end GeneralMeasure

section SchauderSection

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [TopologicalSpace S] [ChartedSpace MH S] [IsManifold I 1 S]
  [MeasurableSpace S] [BorelSpace S] [LindelofSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

/-- Membership in $L^2(\mathcal{S})$ of the right-hand side $x \mapsto a(x) u(x) + f(x, u(x))$
for $a \in L^\infty(\mathcal{S})$, $f \in C^0(\mathcal{S} \times \mathbb{R})$ with
$|f(x, z)| \le h(x)$, and $h, u \in L^2(\mathcal{S})$. -/
theorem memLp_nemytskii {a : S → ℝ} (ha : MemLp a ∞ (TauCeti.riemannianVolume I S))
    {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {h : S → ℝ} (hh : MemLp h 2 (TauCeti.riemannianVolume I S))
    (hbound : ∀ x z, |f x z| ≤ h x) (u : Lp ℝ 2 (TauCeti.riemannianVolume I S)) :
    MemLp (fun x ↦ a x * u x + f x (u x)) 2 (TauCeti.riemannianVolume I S) := by
  have hau : MemLp (fun x ↦ a x * u x) 2 (TauCeti.riemannianVolume I S) :=
    memLp_mul_of_memLp_top ha (Lp.memLp u)
  have hfu_meas : AEStronglyMeasurable (fun x ↦ f x (u x)) (TauCeti.riemannianVolume I S) :=
    aestronglyMeasurable_comp_of_continuous hf (Lp.aestronglyMeasurable u)
  have hfu : MemLp (fun x ↦ f x (u x)) 2 (TauCeti.riemannianVolume I S) :=
    hh.mono' hfu_meas (ae_of_all _ fun x ↦ by
      simpa only [Real.norm_eq_abs] using hbound x (u x))
  exact hau.add hfu

/-- The $L^2(\mathcal{S})$ Nemytskii right-hand side $u \mapsto a u + f(\cdot, u)$ associated with
Equation `\eqref{EqSchrodingerAnderson}`. -/
noncomputable def nemytskiiRhs {a : S → ℝ} (ha : MemLp a ∞ (TauCeti.riemannianVolume I S))
    {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {h : S → ℝ} (hh : MemLp h 2 (TauCeti.riemannianVolume I S))
    (hbound : ∀ x z, |f x z| ≤ h x) (u : Lp ℝ 2 (TauCeti.riemannianVolume I S)) :
    Lp ℝ 2 (TauCeti.riemannianVolume I S) :=
  (memLp_nemytskii ha hf hh hbound u).toLp (fun x ↦ a x * u x + f x (u x))

/-- Definitional characterization of `nemytskiiRhs`. -/
theorem nemytskiiRhs_def {a : S → ℝ} (ha : MemLp a ∞ (TauCeti.riemannianVolume I S))
    {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {h : S → ℝ} (hh : MemLp h 2 (TauCeti.riemannianVolume I S))
    (hbound : ∀ x z, |f x z| ≤ h x) (u : Lp ℝ 2 (TauCeti.riemannianVolume I S)) :
    nemytskiiRhs ha hf hh hbound u =
      (memLp_nemytskii ha hf hh hbound u).toLp (fun x ↦ a x * u x + f x (u x)) := by
  rfl

/-- Almost-everywhere pointwise characterization of `nemytskiiRhs`. -/
theorem nemytskiiRhs_ae_eq {a : S → ℝ} (ha : MemLp a ∞ (TauCeti.riemannianVolume I S))
    {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {h : S → ℝ} (hh : MemLp h 2 (TauCeti.riemannianVolume I S))
    (hbound : ∀ x z, |f x z| ≤ h x) (u : Lp ℝ 2 (TauCeti.riemannianVolume I S)) :
    (nemytskiiRhs ha hf hh hbound u : S → ℝ) =ᵐ[TauCeti.riemannianVolume I S]
      fun x ↦ a x * u x + f x (u x) :=
  (memLp_nemytskii ha hf hh hbound u).coeFn_toLp

/-- $L^2$ growth bound $\|a u + f(\cdot, u)\|_{L^2} \le \|a\|_\infty \|u\|_{L^2} + \|h\|_{L^2}$
(Section 2.1, proof of Proposition 1). -/
theorem norm_nemytskiiRhs_le {a : S → ℝ} (ha : MemLp a ∞ (TauCeti.riemannianVolume I S))
    {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {h : S → ℝ} (hh : MemLp h 2 (TauCeti.riemannianVolume I S))
    (hbound : ∀ x z, |f x z| ≤ h x) (u : Lp ℝ 2 (TauCeti.riemannianVolume I S)) :
    ‖nemytskiiRhs ha hf hh hbound u‖ ≤
      (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal * ‖u‖ + ‖hh.toLp h‖ := by
  have hau : MemLp (fun x ↦ a x * u x) 2 (TauCeti.riemannianVolume I S) :=
    memLp_mul_of_memLp_top ha (Lp.memLp u)
  have hfu_meas : AEStronglyMeasurable (fun x ↦ f x (u x)) (TauCeti.riemannianVolume I S) :=
    aestronglyMeasurable_comp_of_continuous hf (Lp.aestronglyMeasurable u)
  have hfu : MemLp (fun x ↦ f x (u x)) 2 (TauCeti.riemannianVolume I S) :=
    hh.mono' hfu_meas (ae_of_all _ fun x ↦ by
      simpa only [Real.norm_eq_abs] using hbound x (u x))
  have hsplit : nemytskiiRhs ha hf hh hbound u =
      hau.toLp (fun x ↦ a x * u x) + hfu.toLp (fun x ↦ f x (u x)) := by
    refine Lp.ext ?_
    filter_upwards [nemytskiiRhs_ae_eq ha hf hh hbound u, Lp.coeFn_add (hau.toLp _) (hfu.toLp _),
      hau.coeFn_toLp, hfu.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ha.eLpNorm_ne_top (Lp.eLpNorm_ne_top u))
      (eLpNorm_mul_le_of_memLp_top ha (Lp.memLp u))
  · rw [Lp.norm_toLp, Lp.norm_toLp]
    refine ENNReal.toReal_mono hh.eLpNorm_ne_top ?_
    refine eLpNorm_mono_ae hfu_meas (ae_of_all _ fun x ↦ ?_)
    have hle := hbound x (u x)
    have hh0 : 0 ≤ h x := (abs_nonneg _).trans hle
    simpa only [Real.norm_eq_abs, abs_of_nonneg hh0] using hle

/-- Continuity of the Nemytskii operator $u \mapsto a u + f(\cdot, u)$ on $L^2(\mathcal{S})$. -/
theorem continuous_nemytskiiRhs {a : S → ℝ} (ha : MemLp a ∞ (TauCeti.riemannianVolume I S))
    {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {h : S → ℝ} (hh : MemLp h 2 (TauCeti.riemannianVolume I S))
    (hbound : ∀ x z, |f x z| ≤ h x) :
    Continuous (nemytskiiRhs ha hf hh hbound) := by
  refine continuous_iff_seqContinuous.mpr fun v u hv ↦ ?_
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hv' : Tendsto (v ∘ ns) atTop (𝓝 u) := hv.comp hns
  obtain ⟨φ, -, hφ_strict, -, -, hae_lim, -⟩ := exists_subseq_tendsto_ae_and_l2_envelope hv'
  refine ⟨φ, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist_le : ∀ k, dist (nemytskiiRhs ha hf hh hbound (v (ns (φ k))))
      (nemytskiiRhs ha hf hh hbound u) ≤
      (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal * ‖v (ns (φ k)) - u‖ +
        Real.sqrt (∫ x, (f x (v (ns (φ k)) x) - f x (u x)) ^ 2
          ∂(TauCeti.riemannianVolume I S)) := by
    intro k
    rw [dist_eq_norm]
    have hsub_ae : ((nemytskiiRhs ha hf hh hbound (v (ns (φ k))) -
        nemytskiiRhs ha hf hh hbound u :
          Lp ℝ 2 (TauCeti.riemannianVolume I S)) : S → ℝ) =ᵐ[TauCeti.riemannianVolume I S]
        fun x ↦ a x * (v (ns (φ k)) - u : Lp ℝ 2 (TauCeti.riemannianVolume I S)) x +
          (f x (v (ns (φ k)) x) - f x (u x)) := by
      filter_upwards [Lp.coeFn_sub (nemytskiiRhs ha hf hh hbound (v (ns (φ k))))
          (nemytskiiRhs ha hf hh hbound u),
        nemytskiiRhs_ae_eq ha hf hh hbound (v (ns (φ k))),
        nemytskiiRhs_ae_eq ha hf hh hbound u,
        Lp.coeFn_sub (v (ns (φ k))) u] with x h1 h2 h3 h4
      simp only [h1, Pi.sub_apply, h2, h3, h4]
      ring
    have hlin_mem : MemLp (fun x ↦ a x *
        (v (ns (φ k)) - u : Lp ℝ 2 (TauCeti.riemannianVolume I S)) x)
        2 (TauCeti.riemannianVolume I S) :=
      memLp_mul_of_memLp_top ha (Lp.memLp _)
    have hnonlin_meas : AEStronglyMeasurable
        (fun x ↦ f x (v (ns (φ k)) x) - f x (u x)) (TauCeti.riemannianVolume I S) :=
      (aestronglyMeasurable_comp_of_continuous hf (Lp.aestronglyMeasurable _)).sub
        (aestronglyMeasurable_comp_of_continuous hf (Lp.aestronglyMeasurable _))
    have hnonlin_mem : MemLp (fun x ↦ f x (v (ns (φ k)) x) - f x (u x)) 2
        (TauCeti.riemannianVolume I S) :=
      (hh.const_mul 2).mono' hnonlin_meas (ae_of_all _ fun x ↦ by
        have h1 := hbound x (v (ns (φ k)) x)
        have h2 := hbound x (u x)
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith))
    have hsplit : nemytskiiRhs ha hf hh hbound (v (ns (φ k))) - nemytskiiRhs ha hf hh hbound u =
        hlin_mem.toLp _ + hnonlin_mem.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [hsub_ae, Lp.coeFn_add (hlin_mem.toLp _) (hnonlin_mem.toLp _),
        hlin_mem.coeFn_toLp, hnonlin_mem.coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ha.eLpNorm_ne_top (Lp.eLpNorm_ne_top _))
        (eLpNorm_mul_le_of_memLp_top ha (Lp.memLp _))
    · exact le_of_eq (norm_toLp_eq_sqrt_integral_sq hnonlin_mem)
  have hterm1 : Tendsto
      (fun k ↦ (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal * ‖v (ns (φ k)) - u‖)
      atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun k ↦ ‖v (ns (φ k)) - u‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, dist_eq_norm] using
        tendsto_iff_dist_tendsto_zero.mp (hv'.comp hφ_strict.tendsto_atTop)
    simpa only [mul_zero] using hnorm0.const_mul (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal
  have hterm2 : Tendsto
      (fun k ↦ Real.sqrt (∫ x, (f x (v (ns (φ k)) x) - f x (u x)) ^ 2
        ∂(TauCeti.riemannianVolume I S))) atTop (𝓝 0) := by
    have hint : Tendsto
        (fun k ↦ ∫ x, (f x (v (ns (φ k)) x) - f x (u x)) ^ 2 ∂(TauCeti.riemannianVolume I S))
        atTop (𝓝 (∫ _x, (0 : ℝ) ∂(TauCeti.riemannianVolume I S))) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * h x) ^ 2)
        (fun k ↦ ((aestronglyMeasurable_comp_of_continuous hf (Lp.aestronglyMeasurable _)).sub
          (aestronglyMeasurable_comp_of_continuous hf (Lp.aestronglyMeasurable _))).pow 2)
        (hh.const_mul 2).integrable_sq
        (fun k ↦ ae_of_all _ fun x ↦ by
          have h1 := hbound x (v (ns (φ k)) x)
          have h2 := hbound x (u x)
          have habs : |f x (v (ns (φ k)) x) - f x (u x)| ≤ 2 * h x :=
            (abs_sub _ _).trans (by linarith)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2) ?_
      filter_upwards [hae_lim] with x hx
      have hfx : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
      have hx' : Tendsto (fun k ↦ v (ns (φ k)) x) atTop (𝓝 (u x)) := hx
      have hlim : Tendsto (fun k ↦ f x (v (ns (φ k)) x)) atTop (𝓝 (f x (u x))) :=
        hfx.continuousAt.tendsto.comp hx'
      simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using (hlim.sub_const (f x (u x))).pow 2
    simp only [integral_zero] at hint
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hint
  refine squeeze_zero (fun _ ↦ dist_nonneg) hdist_le ?_
  simpa only [add_zero] using hterm1.add hterm2

/-- **Quantitative Proposition 1**: if
$\|a\|_\infty \|H^{-1}\|_{L^2 \to L^2} < 1$ and $|f(x, z)| \le h(x)$ with $h \in L^2(\mathcal{S})$,
then $-H u = a u + f(\cdot, u)$ admits a solution $u \in \mathfrak{D}(H)$. -/
theorem exists_solution_schauder_of_mul_lt_one (op : InvertibleCompactOperator I S)
    {a : S → ℝ} (ha : MemLp a ∞ (TauCeti.riemannianVolume I S))
    {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {h : S → ℝ} (hh : MemLp h 2 (TauCeti.riemannianVolume I S))
    (hbound : ∀ x z, |f x z| ≤ h x)
    (hsmall : (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal * ‖op.invOp‖ < 1) :
    ∃ u : Lp ℝ 2 (TauCeti.riemannianVolume I S), u ∈ op.domain ∧
      op.SolvesNegEq u (nemytskiiRhs ha hf hh hbound u) := by
  let α : ℝ := (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal * ‖op.invOp‖
  have h1α : 0 < 1 - α := sub_pos.mpr hsmall
  let R : ℝ := ‖op.invOp‖ * ‖hh.toLp h‖ / (1 - α) + 1
  have hR_pos : 0 < R := by
    have hnum : 0 ≤ ‖op.invOp‖ * ‖hh.toLp h‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hdiv : 0 ≤ ‖op.invOp‖ * ‖hh.toLp h‖ / (1 - α) := div_nonneg hnum h1α.le
    linarith
  let N : Lp ℝ 2 (TauCeti.riemannianVolume I S) → Lp ℝ 2 (TauCeti.riemannianVolume I S) :=
    nemytskiiRhs ha hf hh hbound
  let T : Lp ℝ 2 (TauCeti.riemannianVolume I S) → Lp ℝ 2 (TauCeti.riemannianVolume I S) :=
    fun u ↦ op.invOp (-N u)
  have hT_cont : Continuous T :=
    op.invOp.continuous.comp (continuous_neg.comp (continuous_nemytskiiRhs ha hf hh hbound))
  have hT_maps : MapsTo T (closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) R)
      (closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) R) := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu ⊢
    have hN : ‖N u‖ ≤ (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal * ‖u‖ + ‖hh.toLp h‖ :=
      norm_nemytskiiRhs_le ha hf hh hbound u
    have hTu : ‖T u‖ ≤ α * R + ‖op.invOp‖ * ‖hh.toLp h‖ := by
      calc ‖op.invOp (-N u)‖
          ≤ ‖op.invOp‖ * ‖-N u‖ := op.invOp.le_opNorm (-N u)
        _ = ‖op.invOp‖ * ‖N u‖ := by rw [norm_neg]
        _ ≤ ‖op.invOp‖ *
              ((eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal * ‖u‖ + ‖hh.toLp h‖) :=
            mul_le_mul_of_nonneg_left hN (norm_nonneg _)
        _ = α * ‖u‖ + ‖op.invOp‖ * ‖hh.toLp h‖ := by dsimp only [α]; ring
        _ ≤ α * R + ‖op.invOp‖ * ‖hh.toLp h‖ := by gcongr
    have hR_eq : α * R + ‖op.invOp‖ * ‖hh.toLp h‖ = R - (1 - α) := by
      dsimp only [R]
      field_simp [h1α.ne']
      ring
    linarith
  have hnegN_bdd : Bornology.IsBounded
      ((fun u ↦ -N u) '' closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) R) := by
    refine (isBounded_closedBall (x := (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)))
      (r := (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal * R + ‖hh.toLp h‖)).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_iff] at hu ⊢
    rw [norm_neg]
    have hN := norm_nemytskiiRhs_le ha hf hh hbound u
    have hmul : (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal * ‖u‖ ≤
        (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal * R :=
      mul_le_mul_of_nonneg_left hu ENNReal.toReal_nonneg
    linarith
  have hT_comp : IsCompact
      (closure (T '' closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) R)) := by
    have himg : T '' closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) R =
        op.invOp.toLinearMap ''
          ((fun u ↦ -N u) '' closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) R) := by
      rw [← Set.image_comp]
      rfl
    rw [himg]
    exact op.invOp_compact.isCompact_closure_image_of_bounded hnegN_bdd
  obtain ⟨u, -, hu_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    isClosed_closedBall (convex_closedBall 0 R) (nonempty_closedBall.mpr hR_pos.le)
    hT_cont.continuousOn hT_maps hT_comp
  have hsol : op.SolvesNegEq u (nemytskiiRhs ha hf hh hbound u) :=
    op.solvesNegEq_iff _ _ |>.mpr hu_fix
  exact ⟨u, hsol.mem_domain, hsol⟩

/-- **Proposition 1**: assume $f \in C^0(\mathcal{S} \times \mathbb{R})$
satisfies $|f(x, z)| \le h(x)$ uniformly in $z \in \mathbb{R}$ for some $h \in L^2(\mathcal{S})$.
Then there exists $\varepsilon > 0$ such that for every $a \in L^\infty(\mathcal{S})$ with
$\|a\|_\infty < \varepsilon$, the semilinear equation $-H u = a u + f(\cdot, u)$ admits a solution
$u \in \mathfrak{D}(H)$. -/
theorem exists_solution_schauder (op : InvertibleCompactOperator I S)
    {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {h : S → ℝ} (hh : MemLp h 2 (TauCeti.riemannianVolume I S))
    (hbound : ∀ x z, |f x z| ≤ h x) :
    ∃ ε > 0, ∀ (a : S → ℝ) (ha : MemLp a ∞ (TauCeti.riemannianVolume I S)),
      (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal < ε →
      ∃ u : Lp ℝ 2 (TauCeti.riemannianVolume I S), u ∈ op.domain ∧
        op.SolvesNegEq u (nemytskiiRhs ha hf hh hbound u) := by
  refine ⟨(‖op.invOp‖ + 1)⁻¹, inv_pos.mpr (by positivity), fun a ha hlt ↦ ?_⟩
  have hpos : 0 < ‖op.invOp‖ + 1 := by positivity
  have hsmall : (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal * ‖op.invOp‖ < 1 := by
    calc (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal * ‖op.invOp‖
        ≤ (eLpNorm a ∞ (TauCeti.riemannianVolume I S)).toReal * (‖op.invOp‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
      _ < (‖op.invOp‖ + 1)⁻¹ * (‖op.invOp‖ + 1) := mul_lt_mul_of_pos_right hlt hpos
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  exact exists_solution_schauder_of_mul_lt_one op ha hf hh hbound hsmall

section Sublinear

variable [IsFiniteMeasure (TauCeti.riemannianVolume I S)]

variable (I) in
/-- Membership in $L^2(\mathcal{S})$ of $x \mapsto f(x, u(x))$ under sublinear growth
$|f(x, z)| \le C (1 + |z|^{\ell - 1})$ with $1 \le \ell < 2$. -/
theorem memLp_sublinear_comp {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {ℓ C : ℝ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ < 2) (hC : 0 ≤ C)
    (hbound : ∀ x z, |f x z| ≤ C * (1 + |z| ^ (ℓ - 1)))
    (u : Lp ℝ 2 (TauCeti.riemannianVolume I S)) :
    MemLp (fun x ↦ f x (u x)) 2 (TauCeti.riemannianVolume I S) := by
  have hdom : MemLp (fun x ↦ C * (2 + |u x|)) 2 (TauCeti.riemannianVolume I S) :=
    ((memLp_const (2 : ℝ)).add (Lp.memLp u).abs).const_mul C
  refine hdom.mono' (aestronglyMeasurable_comp_of_continuous hf (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun x ↦ ?_)
  have h1 : |u x| ^ (ℓ - 1) ≤ 1 + |u x| :=
    rpow_le_one_add (sub_nonneg.mpr hℓ1) (by linarith) (abs_nonneg _)
  have h2 : |f x (u x)| ≤ C * (2 + |u x|) := by
    calc |f x (u x)| ≤ C * (1 + |u x| ^ (ℓ - 1)) := hbound x (u x)
      _ ≤ C * (1 + (1 + |u x|)) := by gcongr
      _ = C * (2 + |u x|) := by ring
  have hnn : 0 ≤ C * (2 + |u x|) := mul_nonneg hC (by positivity)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using h2

variable (I) in
/-- The $L^2(\mathcal{S})$ Nemytskii operator $u \mapsto f(\cdot, u)$ under sublinear growth
$|f(x, z)| \le C (1 + |z|^{\ell - 1})$ with $1 \le \ell < 2$. -/
noncomputable def sublinearRhs {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {ℓ C : ℝ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ < 2) (hC : 0 ≤ C)
    (hbound : ∀ x z, |f x z| ≤ C * (1 + |z| ^ (ℓ - 1)))
    (u : Lp ℝ 2 (TauCeti.riemannianVolume I S)) :
    Lp ℝ 2 (TauCeti.riemannianVolume I S) :=
  (memLp_sublinear_comp I hf hℓ1 hℓ2 hC hbound u).toLp (fun x ↦ f x (u x))

variable (I) in
/-- Definitional characterization of `sublinearRhs`. -/
theorem sublinearRhs_def {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {ℓ C : ℝ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ < 2) (hC : 0 ≤ C)
    (hbound : ∀ x z, |f x z| ≤ C * (1 + |z| ^ (ℓ - 1)))
    (u : Lp ℝ 2 (TauCeti.riemannianVolume I S)) :
    sublinearRhs I hf hℓ1 hℓ2 hC hbound u =
      (memLp_sublinear_comp I hf hℓ1 hℓ2 hC hbound u).toLp (fun x ↦ f x (u x)) := by
  rfl

variable (I) in
/-- Almost-everywhere pointwise characterization of `sublinearRhs`. -/
theorem sublinearRhs_ae_eq {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {ℓ C : ℝ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ < 2) (hC : 0 ≤ C)
    (hbound : ∀ x z, |f x z| ≤ C * (1 + |z| ^ (ℓ - 1)))
    (u : Lp ℝ 2 (TauCeti.riemannianVolume I S)) :
    (sublinearRhs I hf hℓ1 hℓ2 hC hbound u : S → ℝ) =ᵐ[TauCeti.riemannianVolume I S]
      fun x ↦ f x (u x) :=
  (memLp_sublinear_comp I hf hℓ1 hℓ2 hC hbound u).coeFn_toLp

variable (I) in
/-- Continuity of the sublinear Nemytskii operator $u \mapsto f(\cdot, u)$ on $L^2(\mathcal{S})$. -/
theorem continuous_sublinearRhs {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {ℓ C : ℝ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ < 2) (hC : 0 ≤ C)
    (hbound : ∀ x z, |f x z| ≤ C * (1 + |z| ^ (ℓ - 1))) :
    Continuous (sublinearRhs I hf hℓ1 hℓ2 hC hbound) := by
  refine continuous_iff_seqContinuous.mpr fun v u hv ↦ ?_
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hv' : Tendsto (v ∘ ns) atTop (𝓝 u) := hv.comp hns
  obtain ⟨φ, G, -, hG_mem, -, hae_lim, hae_dom⟩ :=
    exists_subseq_tendsto_ae_and_l2_envelope hv'
  refine ⟨φ, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  let M : S → ℝ := fun x ↦ 2 * C * (2 + G x)
  have hM_mem : MemLp M 2 (TauCeti.riemannianVolume I S) :=
    ((memLp_const (2 : ℝ)).add hG_mem).const_mul (2 * C)
  have hbound_pt : ∀ k, ∀ᵐ x ∂(TauCeti.riemannianVolume I S),
      ‖(f x (v (ns (φ k)) x) - f x (u x)) ^ 2‖ ≤ M x ^ 2 := by
    intro k
    filter_upwards [hae_dom] with x ⟨huG, hvG⟩
    have hf1 : |f x (v (ns (φ k)) x)| ≤ C * (2 + G x) := by
      have h1 : |v (ns (φ k)) x| ^ (ℓ - 1) ≤ 1 + |v (ns (φ k)) x| :=
        rpow_le_one_add (sub_nonneg.mpr hℓ1) (by linarith) (abs_nonneg _)
      have h2 := hbound x (v (ns (φ k)) x)
      have h3 : |v (ns (φ k)) x| ≤ G x := hvG k
      nlinarith
    have hf2 : |f x (u x)| ≤ C * (2 + G x) := by
      have h1 : |u x| ^ (ℓ - 1) ≤ 1 + |u x| :=
        rpow_le_one_add (sub_nonneg.mpr hℓ1) (by linarith) (abs_nonneg _)
      have h2 := hbound x (u x)
      nlinarith
    have habs : |f x (v (ns (φ k)) x) - f x (u x)| ≤ M x := by
      dsimp only [M]
      exact (abs_sub _ _).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hint : Tendsto
      (fun k ↦ ∫ x, (f x (v (ns (φ k)) x) - f x (u x)) ^ 2 ∂(TauCeti.riemannianVolume I S))
      atTop (𝓝 (∫ _x, (0 : ℝ) ∂(TauCeti.riemannianVolume I S))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ M x ^ 2)
      (fun k ↦ ((aestronglyMeasurable_comp_of_continuous hf (Lp.aestronglyMeasurable _)).sub
        (aestronglyMeasurable_comp_of_continuous hf (Lp.aestronglyMeasurable _))).pow 2)
      hM_mem.integrable_sq hbound_pt ?_
    filter_upwards [hae_lim] with x hx
    have hfx : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
    have hx' : Tendsto (fun k ↦ v (ns (φ k)) x) atTop (𝓝 (u x)) := hx
    have hlim : Tendsto (fun k ↦ f x (v (ns (φ k)) x)) atTop (𝓝 (f x (u x))) :=
      hfx.continuousAt.tendsto.comp hx'
    simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using (hlim.sub_const (f x (u x))).pow 2
  simp only [integral_zero] at hint
  have hdist_eq : ∀ k, dist (sublinearRhs I hf hℓ1 hℓ2 hC hbound (v (ns (φ k))))
      (sublinearRhs I hf hℓ1 hℓ2 hC hbound u) =
      Real.sqrt (∫ x, (f x (v (ns (φ k)) x) - f x (u x)) ^ 2
        ∂(TauCeti.riemannianVolume I S)) := by
    intro k
    have hsub_mem : MemLp (fun x ↦ f x (v (ns (φ k)) x) - f x (u x)) 2
        (TauCeti.riemannianVolume I S) :=
      (memLp_sublinear_comp I hf hℓ1 hℓ2 hC hbound (v (ns (φ k)))).sub
        (memLp_sublinear_comp I hf hℓ1 hℓ2 hC hbound u)
    have hsub_eq : sublinearRhs I hf hℓ1 hℓ2 hC hbound (v (ns (φ k))) -
        sublinearRhs I hf hℓ1 hℓ2 hC hbound u = hsub_mem.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (sublinearRhs I hf hℓ1 hℓ2 hC hbound (v (ns (φ k))))
          (sublinearRhs I hf hℓ1 hℓ2 hC hbound u),
        sublinearRhs_ae_eq I hf hℓ1 hℓ2 hC hbound (v (ns (φ k))),
        sublinearRhs_ae_eq I hf hℓ1 hℓ2 hC hbound u,
        hsub_mem.coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
    rw [dist_eq_norm, hsub_eq, norm_toLp_eq_sqrt_integral_sq hsub_mem]
  have hsqrt : Tendsto
      (fun k ↦ Real.sqrt (∫ x, (f x (v (ns (φ k)) x) - f x (u x)) ^ 2
        ∂(TauCeti.riemannianVolume I S))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hint
  exact hsqrt.congr fun k ↦ (hdist_eq k).symm

/-- **Sublinear Schauder existence** (Section 2.1 remark, `main.tex:571-575`): on a finite-measure
Riemannian manifold, if $f \in C^0(\mathcal{S} \times \mathbb{R})$ satisfies the sublinear growth
bound $|f(x, z)| \le C (1 + |z|^{\ell - 1})$ with $1 \le \ell < 2$, then $-H u = f(\cdot, u)$
admits a solution $u \in \mathfrak{D}(H)$. -/
theorem exists_solution_schauder_sublinear (op : InvertibleCompactOperator I S)
    {f : S → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {ℓ C : ℝ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ < 2) (hC : 0 ≤ C)
    (hbound : ∀ x z, |f x z| ≤ C * (1 + |z| ^ (ℓ - 1))) :
    ∃ u : Lp ℝ 2 (TauCeti.riemannianVolume I S), u ∈ op.domain ∧
      op.SolvesNegEq u (sublinearRhs I hf hℓ1 hℓ2 hC hbound u) := by
  let ε : ℝ := (2 * (‖op.invOp‖ + 1) * (C + 1))⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  obtain ⟨K, hK0, hK⟩ := rpow_le_mul_add_const (sub_nonneg.mpr hℓ1) (by linarith : ℓ - 1 < 1) hε
  let c₀ : ℝ := C * (1 + K)
  have hconst_mem : MemLp (fun _ : S ↦ c₀) 2 (TauCeti.riemannianVolume I S) := memLp_const c₀
  let B : ℝ := ‖op.invOp‖ * ‖hconst_mem.toLp (fun _ : S ↦ c₀)‖
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let R : ℝ := 2 * B + 1
  have hR_pos : 0 < R := by linarith
  have hCε_le : ‖op.invOp‖ * (C * ε) ≤ 1 / 2 := by
    have hden : 0 < 2 * (‖op.invOp‖ + 1) * (C + 1) := by positivity
    calc ‖op.invOp‖ * (C * ε)
        ≤ (‖op.invOp‖ + 1) * ((C + 1) * ε) := by gcongr <;> linarith
      _ = ((‖op.invOp‖ + 1) * (C + 1)) * (2 * (‖op.invOp‖ + 1) * (C + 1))⁻¹ := by
          dsimp only [ε]; ring
      _ = 1 / 2 := by field_simp [hden.ne']
  have hN_bound : ∀ u : Lp ℝ 2 (TauCeti.riemannianVolume I S),
      ‖sublinearRhs I hf hℓ1 hℓ2 hC hbound u‖ ≤
        (C * ε) * ‖u‖ + ‖hconst_mem.toLp (fun _ : S ↦ c₀)‖ := by
    intro u
    have habs_mem : MemLp (fun x ↦ (C * ε) * |u x|) 2 (TauCeti.riemannianVolume I S) :=
      (Lp.memLp u).abs.const_mul (C * ε)
    have hlin_mem : MemLp (fun x ↦ (C * ε) * |u x| + c₀) 2 (TauCeti.riemannianVolume I S) :=
      habs_mem.add hconst_mem
    have hpt : ∀ x, |f x (u x)| ≤ (C * ε) * |u x| + c₀ := fun x ↦ by
      calc |f x (u x)|
          ≤ C * (1 + |u x| ^ (ℓ - 1)) := hbound x (u x)
        _ ≤ C * (1 + (ε * |u x| + K)) := by gcongr; exact hK |u x| (abs_nonneg _)
        _ = (C * ε) * |u x| + c₀ := by dsimp only [c₀]; ring
    have hle1 : ‖sublinearRhs I hf hℓ1 hℓ2 hC hbound u‖ ≤
        ‖hlin_mem.toLp (fun x ↦ (C * ε) * |u x| + c₀)‖ := by
      rw [sublinearRhs, Lp.norm_toLp, Lp.norm_toLp]
      refine ENNReal.toReal_mono hlin_mem.eLpNorm_ne_top
        (eLpNorm_mono_ae (memLp_sublinear_comp I hf hℓ1 hℓ2 hC hbound u).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_))
      have hnn : 0 ≤ (C * ε) * |u x| + c₀ := by positivity
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using hpt x
    have hsplit : hlin_mem.toLp (fun x ↦ (C * ε) * |u x| + c₀) =
        habs_mem.toLp (fun x ↦ (C * ε) * |u x|) + hconst_mem.toLp (fun _ : S ↦ c₀) := by
      refine Lp.ext ?_
      filter_upwards [hlin_mem.coeFn_toLp,
        Lp.coeFn_add (habs_mem.toLp (fun x ↦ (C * ε) * |u x|)) (hconst_mem.toLp (fun _ : S ↦ c₀)),
        habs_mem.coeFn_toLp, hconst_mem.coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
    have hle2 : ‖habs_mem.toLp (fun x ↦ (C * ε) * |u x|)‖ ≤ (C * ε) * ‖u‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      have hsmul : eLpNorm (fun x ↦ (C * ε) * |u x|) 2 (TauCeti.riemannianVolume I S) =
          ENNReal.ofReal (C * ε) * eLpNorm u 2 (TauCeti.riemannianVolume I S) := by
        calc eLpNorm (fun x ↦ (C * ε) * |u x|) 2 (TauCeti.riemannianVolume I S)
            = ‖C * ε‖ₑ * eLpNorm (fun x ↦ |u x|) 2 (TauCeti.riemannianVolume I S) :=
              eLpNorm_const_smul (C * ε) (fun x ↦ |u x|) 2 (TauCeti.riemannianVolume I S)
          _ = ENNReal.ofReal (C * ε) * eLpNorm u 2 (TauCeti.riemannianVolume I S) := by
              rw [Real.eNorm_eq_ofReal (by positivity)]
              have hnorm_eq : eLpNorm (fun x ↦ |u x|) 2 (TauCeti.riemannianVolume I S) =
                  eLpNorm u 2 (TauCeti.riemannianVolume I S) := by
                simpa only [Real.norm_eq_abs] using
                  eLpNorm_norm (u : S → ℝ) (Lp.aestronglyMeasurable u) (p := 2)
              rw [hnorm_eq]
      rw [hsmul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have htri := norm_add_le (habs_mem.toLp (fun x ↦ (C * ε) * |u x|))
      (hconst_mem.toLp (fun _ : S ↦ c₀))
    rw [← hsplit] at htri
    linarith
  let N : Lp ℝ 2 (TauCeti.riemannianVolume I S) → Lp ℝ 2 (TauCeti.riemannianVolume I S) :=
    sublinearRhs I hf hℓ1 hℓ2 hC hbound
  let T : Lp ℝ 2 (TauCeti.riemannianVolume I S) → Lp ℝ 2 (TauCeti.riemannianVolume I S) :=
    fun u ↦ op.invOp (-N u)
  have hT_cont : Continuous T :=
    op.invOp.continuous.comp (continuous_neg.comp (continuous_sublinearRhs I hf hℓ1 hℓ2 hC hbound))
  have hT_maps : MapsTo T (closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) R)
      (closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) R) := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu ⊢
    have h1 : ‖op.invOp (-N u)‖ ≤ (‖op.invOp‖ * (C * ε)) * ‖u‖ + B := by
      calc ‖op.invOp (-N u)‖
          ≤ ‖op.invOp‖ * ‖-N u‖ := op.invOp.le_opNorm (-N u)
        _ = ‖op.invOp‖ * ‖N u‖ := by rw [norm_neg]
        _ ≤ ‖op.invOp‖ * ((C * ε) * ‖u‖ + ‖hconst_mem.toLp (fun _ : S ↦ c₀)‖) :=
            mul_le_mul_of_nonneg_left (hN_bound u) (norm_nonneg _)
        _ = (‖op.invOp‖ * (C * ε)) * ‖u‖ + B := by dsimp only [B]; ring
    have h2 : (‖op.invOp‖ * (C * ε)) * ‖u‖ ≤ (1 / 2) * R := by
      calc (‖op.invOp‖ * (C * ε)) * ‖u‖
          ≤ (1 / 2) * ‖u‖ := mul_le_mul_of_nonneg_right hCε_le (norm_nonneg _)
        _ ≤ (1 / 2) * R := mul_le_mul_of_nonneg_left hu (by norm_num)
    linarith
  have hnegN_bdd : Bornology.IsBounded
      ((fun u ↦ -N u) '' closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) R) := by
    refine (isBounded_closedBall (x := (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)))
      (r := (C * ε) * R + ‖hconst_mem.toLp (fun _ : S ↦ c₀)‖)).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_iff] at hu ⊢
    rw [norm_neg]
    have hNu := hN_bound u
    have hmul : (C * ε) * ‖u‖ ≤ (C * ε) * R := mul_le_mul_of_nonneg_left hu (mul_nonneg hC hε.le)
    linarith
  have hT_comp : IsCompact
      (closure (T '' closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) R)) := by
    have himg : T '' closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) R =
        op.invOp.toLinearMap ''
          ((fun u ↦ -N u) '' closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) R) := by
      rw [← Set.image_comp]
      rfl
    rw [himg]
    exact op.invOp_compact.isCompact_closure_image_of_bounded hnegN_bdd
  obtain ⟨u, -, hu_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    isClosed_closedBall (convex_closedBall 0 R) (nonempty_closedBall.mpr hR_pos.le)
    hT_cont.continuousOn hT_maps hT_comp
  have hsol : op.SolvesNegEq u (sublinearRhs I hf hℓ1 hℓ2 hC hbound u) :=
    op.solvesNegEq_iff _ _ |>.mpr hu_fix
  exact ⟨u, hsol.mem_domain, hsol⟩

end Sublinear

end SchauderSection

end Papers.arxiv_2202_09628
