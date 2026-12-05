module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "From Schwartz space to Mellin transform", arXiv:2207.10706 (v1),
https://arxiv.org/abs/2207.10706. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2207_10706.Basic

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Completeness and Integrability of the Positive-Real Schwartz Space

This module proves $L^p$-integrability estimates on von Neumann bounded subsets of
$\mathcal{S}(\mathbb{R}_+)$, a uniform convergence theorem for $C^1$ functions on $(0, \infty)$,
and the completeness and Fréchet space structure of `Papers.arxiv_2207_10706.SchwartzPos`.

## Main declarations

* `Papers.arxiv_2207_10706.integrableOn_and_integral_lt_of_isVonNBounded`: uniform
  $L^p((0, \infty))$ integrability and integral bound on von Neumann bounded subsets of
  `SchwartzPos` for `1 ≤ p`.
* `Papers.arxiv_2207_10706.SchwartzPos.integrableOn_abs_zpow_mul_iteratedDeriv_rpow`,
  `Papers.arxiv_2207_10706.SchwartzPos.integrableOn_zpow_mul_iteratedDeriv`,
  `Papers.arxiv_2207_10706.SchwartzPos.integrableOn_rpow_mul_iteratedDeriv`: individual
  `L^p`, integer-power, and real-power weighted derivative integrability on `(0, ∞)` for
  elements of `SchwartzPos`.
* `Papers.arxiv_2207_10706.contDiffOn_one_and_hasDerivAt_of_tendstoUniformlyOn`: uniform
  convergence of a sequence in $C^1((0, \infty))$ together with uniform convergence of
  derivatives yields a $C^1$ limit whose derivative is the limit of the derivatives.
* `Papers.arxiv_2207_10706.instCompleteSpace`,
  `Papers.arxiv_2207_10706.instIsFrechetSpace`: completeness of the metric space
  `SchwartzPos` and its `IsFrechetSpace ℝ SchwartzPos` structure.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.10706`, lines 173–229):

* Section 2 (`\label{Schwartzfunctionintegrable}`, lines 173–194):
  `Papers.arxiv_2207_10706.integrableOn_and_integral_lt_of_isVonNBounded`.
* Section 2 (`\label{uniformconvergencewithderivative}`, lines 198–216):
  `Papers.arxiv_2207_10706.contDiffOn_one_and_hasDerivAt_of_tendstoUniformlyOn`.
* Section 2 (lines 218–229):
  `Papers.arxiv_2207_10706.instCompleteSpace`, `Papers.arxiv_2207_10706.instIsFrechetSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_10706

open Filter Set Topology
open scoped ContDiff NNReal Topology

/-! ### Bounded sets and $L^p$ integrability on $(0, \infty)$ -/

/-- Every von Neumann bounded subset `B ⊆ SchwartzPos` admits a uniform $L^p((0, \infty))$ bound
on `|x ^ α * iteratedDeriv β f x| ^ p` for every `α : ℤ`, `β : ℕ`, and `1 ≤ p`, together with
explicit `IntegrableOn` witnesses for every `f ∈ B`. -/
theorem integrableOn_and_integral_lt_of_isVonNBounded (B : Set SchwartzPos)
    (hB : Bornology.IsVonNBounded ℝ B) (α : ℤ) (β : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ M > 0, ∀ f ∈ B,
      MeasureTheory.IntegrableOn (fun x : ℝ ↦ |x ^ α * iteratedDeriv β f x| ^ p) (Set.Ioi 0) ∧
        (∫ x : ℝ in Set.Ioi 0, |x ^ α * iteratedDeriv β f x| ^ p) < 2 * M ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hBsem := withSeminorms_schwartzSeminormFamily.isVonNBounded_iff_seminorm_bounded.mp hB
  obtain ⟨r₁, hr₁, hB₁⟩ := hBsem (α, β)
  obtain ⟨r₂, hr₂, hB₂⟩ := hBsem (α + 2, β)
  refine ⟨max r₁ r₂, lt_max_of_lt_left hr₁, fun f hf ↦ ?_⟩
  have hf₁ : seminorm α β f < max r₁ r₂ := by
    simpa only [schwartzSeminormFamily_apply] using (hB₁ f hf).trans_le (le_max_left r₁ r₂)
  have hf₂ : seminorm (α + 2) β f < max r₁ r₂ := by
    simpa only [schwartzSeminormFamily_apply] using (hB₂ f hf).trans_le (le_max_right r₁ r₂)
  let c : ℝ := max (seminorm α β f) (seminorm (α + 2) β f)
  have hc_nonneg : 0 ≤ c := (seminorm_nonneg α β f).trans (le_max_left _ _)
  have hc_lt : c < max r₁ r₂ := max_lt hf₁ hf₂
  have hc_pow_lt : c ^ p < (max r₁ r₂) ^ p := Real.rpow_lt_rpow hc_nonneg hc_lt hp0
  let g : ℝ → ℝ := fun x ↦ |x ^ α * iteratedDeriv β f x| ^ p
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    have hzpow : ContinuousOn (fun x : ℝ ↦ x ^ α) (Set.Ioi 0) :=
      continuousOn_id.zpow₀ α fun x hx ↦ Or.inl hx.ne'
    have hprod : ContinuousOn (fun x : ℝ ↦ |x ^ α * iteratedDeriv β f x|) (Set.Ioi 0) :=
      (hzpow.mul (f.continuousOn_iteratedDeriv β)).abs
    exact (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_continuousOn hprod
  have hg_Ioc_le : ∀ x ∈ Set.Ioc (0 : ℝ) 1, g x ≤ c ^ p := fun x hx ↦ by
    have hle : |x ^ α * iteratedDeriv β f x| ≤ c :=
      (le_seminorm α β f hx.1).trans (le_max_left _ _)
    exact Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
  have hg_Ioi1_le : ∀ x ∈ Set.Ioi (1 : ℝ), g x ≤ c ^ p * x ^ (-2 * p) := fun x hx ↦ by
    have hx0 : x ∈ Set.Ioi (0 : ℝ) := zero_lt_one.trans hx
    have hfac : x ^ α * iteratedDeriv β f x =
        x ^ (-(2 : ℤ)) * (x ^ (α + 2) * iteratedDeriv β f x) := by
      rw [← mul_assoc, ← zpow_add₀ hx0.ne']
      congr 2
      ring
    have hle1 : |x ^ α * iteratedDeriv β f x| ≤ c * x ^ (-2 : ℝ) := by
      rw [hfac, abs_mul, abs_of_pos (zpow_pos hx0 _), mul_comm]
      have hz : x ^ (-(2 : ℤ)) = x ^ (-2 : ℝ) := by simp
      rw [hz]
      exact mul_le_mul_of_nonneg_right
        ((le_seminorm (α + 2) β f hx0).trans (le_max_right _ _))
        (Real.rpow_nonneg hx0.le _)
    have hle2 : g x ≤ (c * x ^ (-2 : ℝ)) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) hle1 hp0.le
    rw [Real.mul_rpow hc_nonneg (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le] at hle2
    exact hle2
  have hIoc_const : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ c ^ p) (Set.Ioc 0 1) :=
    MeasureTheory.integrableOn_const
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hg_Ioc : MeasureTheory.IntegrableOn g (Set.Ioc 0 1) := by
    refine hIoc_const.mono'
      ((hg_cont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hg_Ioc_le x hx
  have hp_lt : -2 * p < -1 := by linarith
  have hrpow_Ioi1 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ c ^ p * x ^ (-2 * p)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hp_lt zero_lt_one).const_mul (c ^ p)
  have hg_Ioi1 : MeasureTheory.IntegrableOn g (Set.Ioi 1) := by
    refine hrpow_Ioi1.mono'
      ((hg_cont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hg_Ioi1_le x hx
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hg_Ioc.union hg_Ioi1
  refine ⟨hg_int, ?_⟩
  have hsplit : ∫ x : ℝ in Set.Ioi 0, g x =
      (∫ x : ℝ in Set.Ioc 0 1, g x) + ∫ x : ℝ in Set.Ioi 1, g x := by
    have hsplit' := MeasureTheory.setIntegral_union
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hg_Ioc hg_Ioi1
    simpa only [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] using hsplit'
  have hIoc_le : (∫ x : ℝ in Set.Ioc 0 1, g x) ≤ c ^ p := by
    have hmono := MeasureTheory.setIntegral_mono_on hg_Ioc hIoc_const measurableSet_Ioc hg_Ioc_le
    have hconst : (∫ _ : ℝ in Set.Ioc 0 1, c ^ p) = c ^ p := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
    exact hmono.trans_eq hconst
  have hIoi1_le : (∫ x : ℝ in Set.Ioi 1, g x) ≤ c ^ p := by
    have hmono := MeasureTheory.setIntegral_mono_on hg_Ioi1 hrpow_Ioi1 measurableSet_Ioi hg_Ioi1_le
    have hval : (∫ x : ℝ in Set.Ioi 1, c ^ p * x ^ (-2 * p)) ≤ c ^ p := by
      rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt hp_lt zero_lt_one,
        Real.one_rpow]
      have hfrac : -(1 : ℝ) / (-2 * p + 1) ≤ 1 := by
        rw [div_le_iff_of_neg (by linarith)]
        linarith
      exact mul_le_of_le_one_right (Real.rpow_nonneg hc_nonneg _) hfrac
    exact hmono.trans hval
  calc
    ∫ x : ℝ in Set.Ioi 0, g x = (∫ x : ℝ in Set.Ioc 0 1, g x) + ∫ x : ℝ in Set.Ioi 1, g x :=
      hsplit
    _ ≤ c ^ p + c ^ p := add_le_add hIoc_le hIoi1_le
    _ = 2 * c ^ p := (two_mul _).symm
    _ < 2 * (max r₁ r₂) ^ p := by linarith

namespace SchwartzPos

/-- For every `f : SchwartzPos`, `α : ℤ`, `β : ℕ`, and `1 ≤ p`, the function
`x ↦ |x ^ α * iteratedDeriv β f x| ^ p` is integrable on `(0, ∞)`. -/
theorem integrableOn_abs_zpow_mul_iteratedDeriv_rpow (f : SchwartzPos) (α : ℤ) (β : ℕ)
    {p : ℝ} (hp : 1 ≤ p) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ |x ^ α * iteratedDeriv β f x| ^ p) (Set.Ioi 0) := by
  obtain ⟨_, _, hf⟩ :=
    integrableOn_and_integral_lt_of_isVonNBounded {f} (Bornology.isVonNBounded_singleton f) α β hp
  exact (hf f (Set.mem_singleton f)).1

/-- For every `f : SchwartzPos`, `α : ℤ`, and `β : ℕ`, the weighted derivative
`x ↦ x ^ α * iteratedDeriv β f x` is integrable on `(0, ∞)`. -/
theorem integrableOn_zpow_mul_iteratedDeriv (f : SchwartzPos) (α : ℤ) (β : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ α * iteratedDeriv β f x) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ α * iteratedDeriv β f x) (Set.Ioi 0) :=
    (continuousOn_id.zpow₀ α fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').mul
      (f.continuousOn_iteratedDeriv β)
  have h1 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ |x ^ α * iteratedDeriv β f x|) (Set.Ioi 0) :=
    (f.integrableOn_abs_zpow_mul_iteratedDeriv_rpow α β le_rfl).congr_fun
      (fun x _ ↦ Real.rpow_one _) measurableSet_Ioi
  exact (MeasureTheory.integrable_norm_iff
    (hcont.aestronglyMeasurable measurableSet_Ioi)).mp
    (h1.congr_fun (fun x _ ↦ (Real.norm_eq_abs _).symm) measurableSet_Ioi)

/-- For every `f : SchwartzPos`, `s : ℝ`, and `β : ℕ`, the real-power weighted derivative
`x ↦ x ^ s * iteratedDeriv β f x` is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_iteratedDeriv (f : SchwartzPos) (s : ℝ) (β : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ s * iteratedDeriv β f x) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ s * iteratedDeriv β f x) (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').mul
      (f.continuousOn_iteratedDeriv β)
  have hIoc : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ s * iteratedDeriv β f x)
      (Set.Ioc 0 1) := by
    refine MeasureTheory.Integrable.mono
      ((f.integrableOn_zpow_mul_iteratedDeriv ⌊s⌋ β).mono_set Set.Ioc_subset_Ioi_self)
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
    have hle : x ^ s ≤ x ^ (⌊s⌋ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (Int.floor_le s)
    rw [Real.rpow_intCast] at hle
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hx.1.le s), abs_of_pos (zpow_pos hx.1 _)]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hIoi1 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ s * iteratedDeriv β f x)
      (Set.Ioi 1) := by
    refine MeasureTheory.Integrable.mono
      ((f.integrableOn_zpow_mul_iteratedDeriv ⌈s⌉ β).mono_set (Set.Ioi_subset_Ioi zero_le_one))
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hle : x ^ s ≤ x ^ (⌈s⌉ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx.le (Int.le_ceil s)
    rw [Real.rpow_intCast] at hle
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hx0.le s), abs_of_pos (zpow_pos hx0 _)]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi1

end SchwartzPos

/-! ### Uniform convergence of $C^1$ sequences on $(0, \infty)$ -/

/-- If a sequence `F : ℕ → ℝ → ℝ` of `C^1` functions on `(0, ∞)` converges uniformly on `(0, ∞)`
to `f`, and `deriv (F n)` converges uniformly on `(0, ∞)` to `g`, then `f` is `C^1` on `(0, ∞)`
and has derivative `g` everywhere on `(0, ∞)`. -/
theorem contDiffOn_one_and_hasDerivAt_of_tendstoUniformlyOn {F : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hF : ∀ n, ContDiffOn ℝ 1 (F n) (Set.Ioi 0))
    (hFf : TendstoUniformlyOn F f atTop (Set.Ioi 0))
    (hFg : TendstoUniformlyOn (fun n ↦ deriv (F n)) g atTop (Set.Ioi 0)) :
    ContDiffOn ℝ 1 f (Set.Ioi 0) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (g x) x) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), deriv f x = g x) := by
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    hFg.continuousOn (Frequently.of_forall fun n ↦
      (hF n).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
  have hhasDeriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (g x) x := fun x hx ↦ by
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi hFg
      (Eventually.of_forall fun n y hy ↦ ?_) (fun y hy ↦ hFf.tendsto_at hy) hx
    exact (((hF n).differentiableOn_one y hy).differentiableAt
      (isOpen_Ioi.mem_nhds hy)).hasDerivAt
  have hderiv_eq : ∀ x ∈ Set.Ioi (0 : ℝ), deriv f x = g x :=
    fun x hx ↦ (hhasDeriv x hx).deriv
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi 0) :=
    fun x hx ↦ (hhasDeriv x hx).differentiableAt.differentiableWithinAt
  have hf_contDiff : ContDiffOn ℝ 1 f (Set.Ioi 0) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hf_diff, fun h ↦ absurd h (by simp), ?_⟩
    rw [contDiffOn_zero]
    exact hg_cont.congr fun x hx ↦ hderiv_eq x hx
  exact ⟨hf_contDiff, hhasDeriv, hderiv_eq⟩

/-! ### Completeness and Fréchet space structure of `SchwartzPos` -/

private theorem cauchySeq_seminorm {u : ℕ → SchwartzPos} (hu : CauchySeq u)
    (α : ℤ) (β : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, seminorm α β (u m - u n) < ε := by
  let δ : ℝ := schwartzWeight (α, β) * (ε / (1 + ε))
  have hδ : 0 < δ := mul_pos (schwartzWeight_pos (α, β)) (div_pos hε (by linarith))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu δ hδ
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hsub0 : ∀ j : ℤ × ℕ, j ≠ (α, β) →
      0 ≤ schwartzWeight j *
        (seminorm j.1 j.2 (u m - u n) / (1 + seminorm j.1 j.2 (u m - u n))) :=
    fun j _ ↦ mul_nonneg (schwartzWeight_pos j).le
      (div_nonneg (seminorm_nonneg _ _ _) (by linarith [seminorm_nonneg j.1 j.2 (u m - u n)]))
  have hle : schwartzWeight (α, β) *
      (seminorm α β (u m - u n) / (1 + seminorm α β (u m - u n))) ≤
        schwartzDist (u m) (u n) := by
    rw [schwartzDist_def]
    exact (summable_schwartzDistTerm (u m) (u n)).le_tsum (α, β) hsub0
  have hlt : schwartzWeight (α, β) *
      (seminorm α β (u m - u n) / (1 + seminorm α β (u m - u n))) <
        schwartzWeight (α, β) * (ε / (1 + ε)) :=
    hle.trans_lt (by simpa only [Papers.arxiv_2207_10706.dist_eq] using hN m hm n hn)
  have hfrac : seminorm α β (u m - u n) / (1 + seminorm α β (u m - u n)) < ε / (1 + ε) :=
    lt_of_mul_lt_mul_left hlt (schwartzWeight_pos (α, β)).le
  have hs_nn : 0 ≤ seminorm α β (u m - u n) := seminorm_nonneg α β (u m - u n)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at hfrac
  nlinarith

/-- `SchwartzPos` is a complete metric space under the translation-invariant Fréchet metric. -/
instance instCompleteSpace : CompleteSpace SchwartzPos := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hUC_deriv : ∀ β : ℕ,
      UniformCauchySeqOn (fun n x ↦ iteratedDeriv β (u n) x) atTop (Set.Ioi 0) := by
    intro β
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := cauchySeq_seminorm hu 0 β hε
    refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
    rw [Real.dist_eq, ← SchwartzPos.iteratedDeriv_sub_apply (u m) (u n) β hx]
    have hle : |iteratedDeriv β (u m - u n) x| ≤ seminorm 0 β (u m - u n) := by
      simpa only [zpow_zero, one_mul] using le_seminorm 0 β (u m - u n) hx
    exact hle.trans_lt (hN m hm n hn)
  let gLim : ℕ → ℝ → ℝ := fun β x ↦ limUnder atTop (fun n ↦ iteratedDeriv β (u n) x)
  have htend_pt : ∀ (β : ℕ) {x : ℝ}, x ∈ Set.Ioi (0 : ℝ) →
      Tendsto (fun n ↦ iteratedDeriv β (u n) x) atTop (𝓝 (gLim β x)) := fun β x hx ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ((hUC_deriv β).cauchySeq hx))
  have htend_unif : ∀ β : ℕ,
      TendstoUniformlyOn (fun n ↦ iteratedDeriv β (u n)) (gLim β) atTop (Set.Ioi 0) :=
    fun β ↦ (hUC_deriv β).tendstoUniformlyOn_of_tendsto (fun _ hx ↦ htend_pt β hx)
  have hC1 : ∀ β : ℕ,
      ContDiffOn ℝ 1 (gLim β) (Set.Ioi 0) ∧
        (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (gLim β) (gLim (β + 1) x) x) ∧
        (∀ x ∈ Set.Ioi (0 : ℝ), deriv (gLim β) x = gLim (β + 1) x) := by
    intro β
    have hF1 : ∀ n, ContDiffOn ℝ 1 (iteratedDeriv β (u n)) (Set.Ioi 0) := by
      intro n
      rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      have hdiff : DifferentiableOn ℝ (iteratedDeriv β (u n)) (Set.Ioi 0) := fun x hx ↦
        ((u n).hasDerivAt_iteratedDeriv β hx).differentiableAt.differentiableWithinAt
      have hcont : ContinuousOn (deriv (iteratedDeriv β (u n))) (Set.Ioi 0) :=
        ((u n).continuousOn_iteratedDeriv (β + 1)).congr fun x hx ↦
          ((u n).hasDerivAt_iteratedDeriv β hx).deriv
      refine ⟨hdiff, fun h ↦ absurd h (by simp), ?_⟩
      rwa [contDiffOn_zero]
    have hFg : TendstoUniformlyOn (fun n ↦ deriv (iteratedDeriv β (u n)))
        (gLim (β + 1)) atTop (Set.Ioi 0) := by
      refine (htend_unif (β + 1)).congr (Eventually.of_forall fun n x hx ↦ ?_)
      exact ((u n).hasDerivAt_iteratedDeriv β hx).deriv.symm
    exact contDiffOn_one_and_hasDerivAt_of_tendstoUniformlyOn hF1 (htend_unif β) hFg
  let fFun : ℝ → ℝ := fun x ↦ if 0 < x then gLim 0 x else 0
  have hiter_eq : ∀ (β : ℕ) {x : ℝ}, x ∈ Set.Ioi (0 : ℝ) →
      iteratedDeriv β fFun x = gLim β x := by
    intro β
    induction β with
    | zero =>
      intro x hx
      rw [iteratedDeriv_zero]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hx) h
    | succ β ih =>
      intro x hx
      have hev : iteratedDeriv β fFun =ᶠ[𝓝 x] gLim β :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ ih hy
      rw [iteratedDeriv_succ, hev.deriv_eq, (hC1 β).2.2 x hx]
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) fFun (Set.Ioi 0) := by
    rw [contDiffOn_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Ioi 0)]
    refine ⟨fun m _ ↦ ?_, fun m _ ↦ ?_⟩
    · refine (hC1 m).1.continuousOn.congr fun x hx ↦ ?_
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hx, hiter_eq m hx]
    · refine (hC1 m).1.differentiableOn_one.congr fun x hx ↦ ?_
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hx, hiter_eq m hx]
  have hunif_bound : ∀ (α : ℤ) (β : ℕ) {ε : ℝ}, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Ioi (0 : ℝ),
        |x ^ α * (iteratedDeriv β (u n) x - iteratedDeriv β fFun x)| ≤ ε := by
    intro α β ε hε
    obtain ⟨N, hN⟩ := cauchySeq_seminorm hu α β hε
    refine ⟨N, fun n hn x hx ↦ ?_⟩
    have htend : Tendsto
        (fun m ↦ |x ^ α * (iteratedDeriv β (u n) x - iteratedDeriv β (u m) x)|)
        atTop (𝓝 |x ^ α * (iteratedDeriv β (u n) x - iteratedDeriv β fFun x)|) := by
      have ht := (htend_pt β hx).congr (fun _ ↦ rfl)
      rw [← hiter_eq β hx] at ht
      exact ((tendsto_const_nhds.sub ht).const_mul (x ^ α)).abs
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    rw [← SchwartzPos.iteratedDeriv_sub_apply (u n) (u m) β hx]
    exact (le_seminorm α β (u n - u m) hx).trans (hN n hn m hm).le
  have hdecay : ∀ (α : ℤ) (β : ℕ), ∃ C : ℝ,
      ∀ x ∈ Set.Ioi (0 : ℝ), |x ^ α * iteratedDeriv β fFun x| ≤ C := by
    intro α β
    obtain ⟨N, hN⟩ := hunif_bound α β zero_lt_one
    refine ⟨seminorm α β (u N) + 1, fun x hx ↦ ?_⟩
    have hsplit : x ^ α * iteratedDeriv β fFun x =
        x ^ α * iteratedDeriv β (u N) x -
          x ^ α * (iteratedDeriv β (u N) x - iteratedDeriv β fFun x) := by ring
    rw [hsplit]
    have htri := abs_sub_le (x ^ α * iteratedDeriv β (u N) x) 0
      (x ^ α * (iteratedDeriv β (u N) x - iteratedDeriv β fFun x))
    rw [sub_zero, zero_sub, abs_neg] at htri
    exact htri.trans (add_le_add (le_seminorm α β (u N) hx) (hN N le_rfl x hx))
  let f : SchwartzPos :=
    { toFun := fFun
      eq_zero_of_nonpos' := fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)
      smoothOn' := hsmooth
      decay' := hdecay }
  refine ⟨f, (tendsto_iff_forall_seminorm_tendsto u f).mpr fun α β ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif_bound α β (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (seminorm_nonneg α β (u n - f))]
  have hle : seminorm α β (u n - f) ≤ ε / 2 := by
    rw [seminorm_le_iff]
    intro x hx
    rw [SchwartzPos.iteratedDeriv_sub_apply (u n) f β hx]
    exact hN n hn x hx
  exact hle.trans_lt (half_lt_self hε)

/-- `SchwartzPos` is a Fréchet space over `ℝ`. -/
instance instIsFrechetSpace : IsFrechetSpace ℝ SchwartzPos :=
  IsFrechetSpace.of_withSeminorms withSeminorms_schwartzSeminormFamily

end Papers.arxiv_2207_10706
