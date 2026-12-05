module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano, "Limiting distribution of extremal eigenvalues of
d-dimensional random Schrödinger operator", arXiv:2204.13947, https://arxiv.org/abs/2204.13947
(published in Rev. Math. Phys. 35(2), 2023, 2250041, DOI: 10.1142/S0129055X22500416). Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_13947.PotentialPointProcess

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# Poisson Point Process Limit for Rescaled Extremal Eigenvalues (Second Lemma 2 & Theorem 2)

This module formalizes the second half of Section 3 (`main.tex` lines 527–557 and 1893–2490) of
Kawaai, Maruyama, and Nakano (`arXiv:2204.13947`), transferring the Poisson point process limit
from the rescaled diagonal potential values `ξ_L^V` (`PotentialPointProcess.lean`) to the rescaled
positive extremal eigenvalues `ξ_L` of the full finite-box random Schrödinger operator
`H_L = H_0|_{Λ_L} + V|_{Λ_L}` via Weyl's `±2d` eigenvalue perturbation bound and the asymptotic
smallness `f' = o(f)` of Assumption 1.

## Main declarations

* `hamiltonianPointProcess_tendsto_poisson_of_potential`: transfer of vague convergence in
  distribution to `poissonPointProcessNu` from `potentialPointProcess` to `hamiltonianPointProcess`
  (Second Lemma 2).
* `theorem2_hamiltonianPointProcess_tendsto_poisson`: main Poisson point process limit theorem for
  rescaled positive extremal eigenvalues under Assumptions 1 and 2 (Theorem 2).

## Source correspondence

* Section 1 (`main.tex` lines 527–557): `theorem2_hamiltonianPointProcess_tendsto_poisson`.
* Section 3 (`main.tex` lines 1893–2490): `hamiltonianPointProcess_tendsto_poisson_of_potential`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_13947

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

/-! ### Second Lemma 2 and Theorem 2 -/

section SecondLemma2AndTheorem2

private def extendZeroIoi (g : C_c(Set.Ioi (0 : ℝ), ℝ)) (y : ℝ) : ℝ :=
  if hy : 0 < y then g ⟨y, hy⟩ else 0

private def evalRescaled (f : ℝ → ℝ) (γ : ℝ) (g : C_c(Set.Ioi (0 : ℝ), ℝ)) (e : ℝ) : ℝ :=
  if 0 < e then extendZeroIoi g (f e / γ) else 0

private lemma evalRescaled_eq_of_pos {f : ℝ → ℝ} {γ : ℝ} {g : C_c(Set.Ioi (0 : ℝ), ℝ)}
    {e : ℝ} (he : 0 < e) (hf : 0 < f e / γ) :
    evalRescaled f γ g e = g ⟨f e / γ, hf⟩ := by
  simp [evalRescaled, extendZeroIoi, he, hf]

private lemma exists_Ioo_tsupport_subset (g : C_c(Set.Ioi (0 : ℝ), ℝ)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ t : Set.Ioi (0 : ℝ), t ∈ tsupport g → a < (t : ℝ) ∧ (t : ℝ) < b := by
  let K : Set ℝ := (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' tsupport g
  by_cases hKne : K.Nonempty
  · have hKc : IsCompact K := g.hasCompactSupport.image continuous_subtype_val
    obtain ⟨xmin, hxmin_mem, hxmin⟩ := hKc.exists_isMinOn hKne continuousOn_id
    obtain ⟨xmax, hxmax_mem, hxmax⟩ := hKc.exists_isMaxOn hKne continuousOn_id
    obtain ⟨tmin, _, rfl⟩ := hxmin_mem
    have htmin_pos : (0 : ℝ) < tmin := tmin.2
    have hmin_le_max : (tmin : ℝ) ≤ xmax := hxmin hxmax_mem
    refine ⟨(tmin : ℝ) / 2, max xmax 1 + 1, half_pos htmin_pos,
      by linarith [le_max_left xmax 1], fun t ht ↦ ?_⟩
    have htK : (t : ℝ) ∈ K := ⟨t, ht, rfl⟩
    have ht_ge : (tmin : ℝ) ≤ (t : ℝ) := hxmin htK
    have ht_le : (t : ℝ) ≤ xmax := hxmax htK
    exact ⟨(half_lt_self htmin_pos).trans_le ht_ge,
      ht_le.trans_lt (by linarith [le_max_left xmax 1])⟩
  · exact ⟨1, 2, zero_lt_one, one_lt_two, fun t ht ↦ False.elim (hKne ⟨(t : ℝ), t, ht, rfl⟩)⟩

private lemma integral_rescaledEigPointProcess_lcsc {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {ι : Type*} [Fintype ι]
    (μ : ι → LocallyFiniteMeasure X) (g : C_c(X, ℝ)) :
    ∫ t, g t ∂((∑ i : ι, μ i : LocallyFiniteMeasure X) : Measure X) =
      ∑ i : ι, ∫ t, g t ∂(μ i : Measure X) := by
  classical
  rw [LocallyFiniteMeasure.toMeasure_sum]
  have hint : ∀ t : Finset ι,
      Integrable g (∑ i ∈ t, (μ i : Measure X)) ∧
        ∫ x, g x ∂(∑ i ∈ t, (μ i : Measure X)) = ∑ i ∈ t, ∫ x, g x ∂(μ i : Measure X) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [integrable_zero_measure]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨g.integrable.add_measure ih.1,
        by rw [integral_add_measure g.integrable ih.1, ih.2]⟩
  exact (hint Finset.univ).2

private lemma integral_rescaledEigPointProcess {ι : Type*} [Fintype ι] (E : ι → ℝ)
    (f : ℝ → ℝ) (γ : ℝ) (g : C_c(Set.Ioi (0 : ℝ), ℝ)) :
    ∫ t, g t ∂(rescaledEigPointProcess E f γ : Measure (Set.Ioi (0 : ℝ))) =
      ∑ i : ι, evalRescaled f γ g (E i) := by
  classical
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  rw [rescaledEigPointProcess_def, integral_rescaledEigPointProcess_lcsc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : 0 < E i
  · by_cases h2 : 0 < f (E i) / γ
    · simp only [evalRescaled, extendZeroIoi, h1, h2, ↓reduceDIte, ↓reduceIte,
        and_self, LocallyFiniteMeasure.toMeasure_dirac,
        integral_dirac' (g : Set.Ioi (0 : ℝ) → ℝ) _ g.continuous.stronglyMeasurable]
    · simp [evalRescaled, extendZeroIoi, h1, h2]
  · simp [evalRescaled, h1]

private def trapCutoff (u₁ u₂ u₃ u₄ x : ℝ) : ℝ :=
  min (max ((x - u₁) / (u₂ - u₁)) 0) (min 1 (max ((u₄ - x) / (u₄ - u₃)) 0))

private lemma continuous_trapCutoff (u₁ u₂ u₃ u₄ : ℝ) : Continuous (trapCutoff u₁ u₂ u₃ u₄) :=
  ((continuous_id.sub continuous_const).div_const _ |>.max continuous_const).min
    (continuous_const.min (((continuous_const.sub continuous_id).div_const _).max
      continuous_const))

private lemma trapCutoff_nonneg (u₁ u₂ u₃ u₄ x : ℝ) : 0 ≤ trapCutoff u₁ u₂ u₃ u₄ x :=
  le_min (le_max_right _ _) (le_min zero_le_one (le_max_right _ _))

private lemma trapCutoff_le_one (u₁ u₂ u₃ u₄ x : ℝ) : trapCutoff u₁ u₂ u₃ u₄ x ≤ 1 :=
  (min_le_right _ _).trans (min_le_left _ _)

private lemma trapCutoff_eq_one {u₁ u₂ u₃ u₄ x : ℝ} (h12 : u₁ < u₂) (h34 : u₃ < u₄)
    (hx2 : u₂ ≤ x) (hx3 : x ≤ u₃) : trapCutoff u₁ u₂ u₃ u₄ x = 1 := by
  have h1 : 1 ≤ (x - u₁) / (u₂ - u₁) := (one_le_div (by linarith)).mpr (by linarith)
  have h2 : 1 ≤ (u₄ - x) / (u₄ - u₃) := (one_le_div (by linarith)).mpr (by linarith)
  dsimp only [trapCutoff]
  rw [max_eq_left (zero_le_one.trans h1), max_eq_left (zero_le_one.trans h2), min_eq_left h2,
    min_eq_right h1]

private lemma trapCutoff_eq_zero_of_le {u₁ u₂ u₃ u₄ x : ℝ} (h12 : u₁ < u₂) (hx : x ≤ u₁) :
    trapCutoff u₁ u₂ u₃ u₄ x = 0 := by
  dsimp only [trapCutoff]
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  exact min_eq_left (le_min zero_le_one (le_max_right _ _))

private lemma trapCutoff_eq_zero_of_ge {u₁ u₂ u₃ u₄ x : ℝ} (h34 : u₃ < u₄) (hx : u₄ ≤ x) :
    trapCutoff u₁ u₂ u₃ u₄ x = 0 := by
  have hmax : max ((u₄ - x) / (u₄ - u₃)) 0 = 0 :=
    max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  dsimp only [trapCutoff]
  rw [hmax, min_eq_right zero_le_one]
  exact min_eq_right (le_max_right _ _)

private lemma abs_exp_neg_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  have hstep : ∀ x y : ℝ, 0 ≤ x → x ≤ y → Real.exp (-x) - Real.exp (-y) ≤ y - x :=
    fun x y hx hxy ↦ by
      rw [show Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (- (y - x))) by
        rw [mul_sub, mul_one, ← Real.exp_add, show -x + -(y - x) = -y by ring]]
      have he1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
      have he2 : 1 - Real.exp (- (y - x)) ≤ y - x := by
        linarith [Real.add_one_le_exp (- (y - x))]
      have he3 : 0 ≤ 1 - Real.exp (- (y - x)) := by
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hxy))]
      nlinarith
  rcases le_total u v with hle | hge
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hle))),
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact hstep u v hu hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hge))),
      abs_of_nonneg (sub_nonneg.mpr hge)]
    exact hstep v u hv hge

private lemma exists_deriv_eq_sub_of_pos {f : ℝ → ℝ} (hf_diff : ContDiffOn ℝ 1 f (Set.Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ ξ ∈ Set.Icc (min x y) (max x y), f x - f y = deriv f ξ * (x - y) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxy
      (hf_diff.continuousOn.mono fun z (hz : z ∈ Set.Icc x y) ↦ hx.trans_le hz.1)
      fun z hz ↦ ((hf_diff.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioi.mem_nhds (hx.trans hz.1))).hasDerivAt
    refine ⟨ξ, ⟨(min_le_left _ _).trans hξ_mem.1.le, hξ_mem.2.le.trans (le_max_right _ _)⟩, ?_⟩
    rw [hξ]; field_simp [sub_ne_zero.mpr hxy.ne']; ring
  · exact ⟨x, Set.mem_Icc.mpr ⟨by simp, by simp⟩, by simp⟩
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope f (deriv f) hyx
      (hf_diff.continuousOn.mono fun z (hz : z ∈ Set.Icc y x) ↦ hy.trans_le hz.1)
      fun z hz ↦ ((hf_diff.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioi.mem_nhds (hy.trans hz.1))).hasDerivAt
    refine ⟨ξ, ⟨(min_le_right _ _).trans hξ_mem.1.le, hξ_mem.2.le.trans (le_max_left _ _)⟩, ?_⟩
    rw [hξ]; field_simp [sub_ne_zero.mpr hyx.ne]

private lemma rescaled_close_of_weyl {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_diff : ContDiffOn ℝ 1 f (Set.Ioi 0)) {d : ℕ} {C M B γ b δ : ℝ}
    (hC_pos : 0 < C) (hM_gt : 2 * (d : ℝ) + 1 < M) (hδ_pos : 0 < δ) (hb_pos : 0 < b)
    (hγ_pos : 0 < γ)
    (hderiv : ∀ x ≥ M, |deriv f x| ≤ (δ / (C * (2 * (d : ℝ) + 1) * (b + 2))) * f x)
    (hshift : ∀ x ≥ M, ∀ y, |x - y| ≤ 2 * (d : ℝ) → |f y| ≤ C * |f x|)
    (hbdd : ∀ x ∈ Set.Ioc 0 (M + 2 * (d : ℝ) + 1), f x ≤ B)
    {e₁ e₂ : ℝ} (hweyl : |e₁ - e₂| ≤ 2 * (d : ℝ))
    (he₁ : 0 < e₁) (hB_lt : B / γ < f e₁ / γ) (hle_b : f e₁ / γ ≤ b + 2) :
    0 < e₂ ∧ 0 < f e₂ / γ ∧ |f e₁ / γ - f e₂ / γ| ≤ δ := by
  let η₀ : ℝ := δ / (C * (2 * (d : ℝ) + 1) * (b + 2))
  have hη₀_pos : 0 < η₀ := by positivity
  have he₁_large : M + 2 * (d : ℝ) + 1 < e₁ := by
    by_contra hle; push Not at hle
    have : f e₁ / γ ≤ B / γ := div_le_div_of_nonneg_right (hbdd e₁ ⟨he₁, hle⟩) hγ_pos.le
    linarith
  have he₂_large : M + 1 < e₂ := by rw [abs_le] at hweyl; linarith
  have he₂_pos : 0 < e₂ := by linarith
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_sub_of_pos hf_diff he₁ he₂_pos
  have hξ_ge_M : M ≤ ξ := (le_min (by linarith) (by linarith)).trans hξ_mem.1
  have hξ_e₁ : |e₁ - ξ| ≤ 2 * (d : ℝ) := by
    have h1 := hξ_mem.1; have h2 := hξ_mem.2
    rcases le_total e₁ e₂ with hle | hge
    · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
      rw [abs_le] at hweyl ⊢; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hge] at h1; rw [max_eq_left hge] at h2
      rw [abs_le] at hweyl ⊢; exact ⟨by linarith, by linarith⟩
  have hfξ_le : f ξ ≤ C * f e₁ := by
    have hs := hshift e₁ (by linarith) ξ hξ_e₁
    rwa [abs_of_pos (hf_pos ξ (by linarith)), abs_of_pos (hf_pos e₁ he₁)] at hs
  have hder_bound : |deriv f ξ| ≤ η₀ * (C * f e₁) :=
    (hderiv ξ hξ_ge_M).trans (mul_le_mul_of_nonneg_left hfξ_le hη₀_pos.le)
  have hder_nn : 0 ≤ η₀ * (C * f e₁) :=
    mul_nonneg hη₀_pos.le (mul_nonneg hC_pos.le (hf_pos e₁ he₁).le)
  have hres_diff : |f e₁ / γ - f e₂ / γ| ≤ δ := by
    rw [← sub_div, abs_div, abs_of_pos hγ_pos, hξ_eq, abs_mul]
    calc |deriv f ξ| * |e₁ - e₂| / γ
        ≤ (η₀ * (C * f e₁)) * (2 * (d : ℝ)) / γ := by gcongr
      _ = (C * η₀ * (2 * (d : ℝ))) * (f e₁ / γ) := by ring
      _ ≤ (C * η₀ * (2 * (d : ℝ))) * (b + 2) := mul_le_mul_of_nonneg_left hle_b (by positivity)
      _ ≤ δ := by
          dsimp only [η₀]; have hpos1 : 0 < C * (2 * (d : ℝ) + 1) * (b + 2) := by positivity
          rw [show C * (δ / (C * (2 * (d : ℝ) + 1) * (b + 2))) * (2 * (d : ℝ)) * (b + 2) =
              δ * ((2 * (d : ℝ)) / (2 * (d : ℝ) + 1)) by field_simp [hpos1.ne']]
          exact mul_le_of_le_one_right hδ_pos.le ((div_le_one (by positivity)).mpr (by linarith))
  exact ⟨he₂_pos, div_pos (hf_pos e₂ he₂_pos) hγ_pos, hres_diff⟩

private lemma integrable_exp_neg_pointProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → LocallyFiniteMeasure (Set.Ioi (0 : ℝ))}
    (hξ : Measurable ξ) {g : C_c(Set.Ioi (0 : ℝ), ℝ)} (hg : ∀ t, 0 ≤ g t) :
    Integrable (fun ω ↦ Real.exp (- ∫ t, g t ∂(ξ ω : Measure (Set.Ioi (0 : ℝ))))) P := by
  refine Integrable.of_bound
    ((LocallyFiniteMeasure.continuous_exp_neg_integral g).measurable.comp hξ).aestronglyMeasurable
    1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hg))

/-- **Second Lemma 2**: under the standing tail-inverse condition `HasTailInv` and Assumption 1,
convergence in distribution of the rescaled potential point process `ξ_L^V` to
`poissonPointProcessNu` implies convergence in distribution of the rescaled Hamiltonian point
process `ξ_L` to `poissonPointProcessNu`. -/
theorem hamiltonianPointProcess_tendsto_poisson_of_potential {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {α : ℝ}
    {X : (Fin d → ℤ) → Ω → ℝ} {f : ℝ → ℝ} {Γ : ℕ → ℝ}
    (hX_meas : ∀ n, Measurable (X n))
    (htail : HasTailInv (P.map (X 0)) f) (hA1 : Assumption1 d f Γ)
    (hV : Tendsto (fun L ↦ (ProbabilityMeasure.map ⟨P, inferInstance⟩
        (fun ω ↦ potentialPointProcess d L α f Γ (fun m ↦ X m ω)) :
          ProbabilityMeasure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ)))))
      atTop (𝓝 poissonPointProcessNu)) :
    Tendsto (fun L ↦ (ProbabilityMeasure.map ⟨P, inferInstance⟩
        (fun ω ↦ hamiltonianPointProcess d L α f Γ (fun m ↦ X m ω)) :
          ProbabilityMeasure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ)))))
      atTop (𝓝 poissonPointProcessNu) := by
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  obtain ⟨hf_pos, _, _, hf_diff, hΓ_top, hf_littleo, C, hC_pos, hC_shift⟩ :=
    (assumption1_def d f Γ).mp hA1
  have hf_mono : MonotoneOn f (Set.Ioi 0) := monotoneOn_Ioi_of_hasTailInv htail hf_pos
  have hf_bdd : ∀ M > 0, BddAbove (f '' Set.Ioc 0 M) :=
    fun M hM ↦ ⟨f M, by rintro _ ⟨x, hx, rfl⟩; exact hf_mono hx.1 hM hx.2⟩
  have hm_V (L : ℕ) :=
    measurable_potentialPointProcess_of_continuousOn_Ioi (L := L) α hX_meas hf_diff.continuousOn Γ
  have hm_H (L : ℕ) :=
    measurable_hamiltonianPointProcess_of_continuousOn_Ioi (L := L) α hX_meas hf_diff.continuousOn Γ
  have hV_lap := (tendsto_poissonPointProcessNu_iff_laplace hm_V).mp hV
  rw [tendsto_poissonPointProcessNu_iff_laplace hm_H]
  intro g hg
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨a, b, ha, hab, hsupp⟩ := exists_Ioo_tsupport_subset g
  let C_nu : ℝ := 1 / (a / 2) + 1
  have hC_nu_pos : 0 < C_nu := by positivity
  let ε : ℝ := r / (8 * C_nu)
  have hε_pos : 0 < ε := by positivity
  let K_box : Set (Set.Ioi (0 : ℝ)) := {t | a / 2 ≤ (t : ℝ) ∧ (t : ℝ) ≤ b + 1}
  have hK_comp : IsCompact K_box := by
    have himg : (fun x : Set.Icc (a / 2) (b + 1) ↦
        (⟨x.1, (half_pos ha).trans_le x.2.1⟩ : Set.Ioi (0 : ℝ))) '' Set.univ = K_box := by
      ext t
      simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, K_box, Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, hx, hxt⟩ ↦ by subst hxt; exact hx, fun ht ↦ ⟨(t : ℝ), ht, Subtype.ext rfl⟩⟩
    rw [← himg]; exact isCompact_univ.image (continuous_subtype_val.subtype_mk _)
  let χ_trap : C_c(Set.Ioi (0 : ℝ), ℝ) :=
    ⟨⟨fun t ↦ trapCutoff (a / 2) (3 * a / 4) (b + 1 / 2) (b + 1) (t : ℝ),
        (continuous_trapCutoff _ _ _ _).comp continuous_subtype_val⟩,
      HasCompactSupport.of_support_subset_isCompact hK_comp fun t ht ↦ by
        simp only [Function.mem_support, ne_eq] at ht
        by_contra hnot; simp only [K_box, Set.mem_ofPred_eq, not_and_or, not_le] at hnot
        rcases hnot with h1 | h2
        · exact ht (trapCutoff_eq_zero_of_le (by linarith) h1.le)
        · exact ht (trapCutoff_eq_zero_of_ge (by linarith) h2.le)⟩
  let φ_plus : C_c(Set.Ioi (0 : ℝ), ℝ) := g + ε • χ_trap
  let φ_minus : C_c(Set.Ioi (0 : ℝ), ℝ) :=
    ⟨⟨fun t ↦ max (g t - ε) 0, (g.continuous.sub continuous_const).max continuous_const⟩,
      HasCompactSupport.comp_left (g := fun y : ℝ ↦ max (y - ε) 0) g.hasCompactSupport
        (by simp [hε_pos.le])⟩
  have hφ_plus_nn (t : Set.Ioi (0 : ℝ)) : 0 ≤ φ_plus t :=
    add_nonneg (hg t) (mul_nonneg hε_pos.le (trapCutoff_nonneg _ _ _ _ _))
  have hφ_minus_nn (t : Set.Ioi (0 : ℝ)) : 0 ≤ φ_minus t := le_max_right _ _
  have : CompactSpace ↥(Set.Icc (a / 2) (b + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Set.Icc (a / 2) (b + 1)))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (α := Set.Icc (a / 2) (b + 1))
      (g.continuous.comp (continuous_subtype_val.subtype_mk
        fun x : Set.Icc (a / 2) (b + 1) ↦ (half_pos ha).trans_le (Set.mem_Icc.mp x.2).1)))
    ε hε_pos
  let δ : ℝ := min (min (δ₀ / 2) (a / 8)) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₀_pos) (by positivity)) (by norm_num)
  have hδ_lt_δ₀ : δ < δ₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀_pos)
  have hδ_lt_a : δ < a / 4 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hδ_lt_half : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have h_close (s t : Set.Ioi (0 : ℝ)) (hst : |(t : ℝ) - (s : ℝ)| ≤ δ) :
      φ_minus t ≤ g s ∧ g s ≤ φ_plus t := by
    refine ⟨?_, ?_⟩
    · by_cases hgt : g t ≤ ε
      · change max (g t - ε) 0 ≤ g s; rw [max_eq_right (by linarith)]; exact hg s
      · push Not at hgt
        have ht_ab := hsupp t (subset_tsupport g fun h0 ↦ by linarith)
        have hs_box : (s : ℝ) ∈ Set.Icc (a / 2) (b + 1) := by
          rw [abs_le] at hst
          exact ⟨by linarith [ha, hst.2, ht_ab.1, hδ_lt_a],
            by linarith [hst.1, ht_ab.2, hδ_lt_half]⟩
        have hval := hδ₀ (show dist (⟨(t : ℝ), ⟨by linarith [ha, ht_ab.1],
              by linarith [ht_ab.2]⟩⟩ : Set.Icc (a / 2) (b + 1))
            ⟨(s : ℝ), hs_box⟩ < δ₀ by
          rw [Subtype.dist_eq, Real.dist_eq]; exact hst.trans_lt hδ_lt_δ₀)
        rw [Real.dist_eq, abs_lt] at hval
        change -ε < g t - g s ∧ g t - g s < ε at hval
        change max (g t - ε) 0 ≤ g s; exact max_le (by linarith [hval.2]) (hg s)
    · by_cases hs_supp : s ∈ tsupport g
      · have hs_ab := hsupp s hs_supp
        have ht_in : 3 * a / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ b + 1 / 2 := by
          rw [abs_le] at hst
          exact ⟨by linarith [ha, hst.1, hs_ab.1, hδ_lt_a],
            by linarith [hst.2, hs_ab.2, hδ_lt_half]⟩
        have hval := hδ₀ (show dist (⟨(s : ℝ), ⟨by linarith [ha, hs_ab.1],
              by linarith [hs_ab.2]⟩⟩ : Set.Icc (a / 2) (b + 1))
            ⟨(t : ℝ), ⟨by linarith [ha, ht_in.1], by linarith [ht_in.2]⟩⟩ < δ₀ by
          rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
          exact hst.trans_lt hδ_lt_δ₀)
        rw [Real.dist_eq, abs_lt] at hval
        change -ε < g s - g t ∧ g s - g t < ε at hval
        change g s ≤ g t + ε * χ_trap t
        dsimp only [χ_trap]
        change g s ≤ g t + ε * trapCutoff (a / 2) (3 * a / 4) (b + 1 / 2) (b + 1) (t : ℝ)
        rw [trapCutoff_eq_one (by linarith) (by linarith) ht_in.1 ht_in.2, mul_one]
        linarith [hval.2]
      · rw [image_eq_zero_of_notMem_tsupport hs_supp]; exact hφ_plus_nn t
  have hb_pos : 0 < b := ha.trans hab
  let η₀ : ℝ := δ / (C * (2 * (d : ℝ) + 1) * (b + 2))
  have hη₀_pos : 0 < η₀ := by positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((eventually_gt_atTop (2 * (d : ℝ) + 1)).and
    ((hf_littleo.bound hη₀_pos).and hC_shift))
  let M : ℝ := max M₀ (2 * (d : ℝ) + 2)
  have hM_gt : 2 * (d : ℝ) + 1 < M := by linarith [le_max_right M₀ (2 * (d : ℝ) + 2)]
  obtain ⟨B₀, hB₀⟩ := hf_bdd (M + 2 * (d : ℝ) + 1) (by linarith)
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hint_bound (u v : C_c(Set.Ioi (0 : ℝ), ℝ)) (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t)
      (huv : ∀ t, |u t - v t| ≤ ε * χ_trap t) :
      |Real.exp (- ∫ t, (1 - Real.exp (- u t)) ∂intensityNu) -
        Real.exp (- ∫ t, (1 - Real.exp (- v t)) ∂intensityNu)| < r / 2 := by
    let hu_c : C_c(Set.Ioi (0 : ℝ), ℝ) :=
      ⟨⟨fun t ↦ 1 - Real.exp (- u t),
          continuous_const.sub (Real.continuous_exp.comp u.continuous.neg)⟩,
        HasCompactSupport.comp_left (g := fun y : ℝ ↦ 1 - Real.exp (- y)) u.hasCompactSupport
          (by simp)⟩
    let hv_c : C_c(Set.Ioi (0 : ℝ), ℝ) :=
      ⟨⟨fun t ↦ 1 - Real.exp (- v t),
          continuous_const.sub (Real.continuous_exp.comp v.continuous.neg)⟩,
        HasCompactSupport.comp_left (g := fun y : ℝ ↦ 1 - Real.exp (- y)) v.hasCompactSupport
          (by simp)⟩
    have hnn_u : 0 ≤ ∫ t, hu_c t ∂intensityNu := integral_nonneg fun t ↦ by
      change 0 ≤ 1 - Real.exp (- u t)
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hu t))]
    have hnn_v : 0 ≤ ∫ t, hv_c t ∂intensityNu := integral_nonneg fun t ↦ by
      change 0 ≤ 1 - Real.exp (- v t)
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hv t))]
    have h2 : |∫ t, hu_c t ∂intensityNu - ∫ t, hv_c t ∂intensityNu| ≤
        ε * (intensityNu K_box).toReal := by
      rw [← integral_sub hu_c.integrable hv_c.integrable]
      calc |∫ t, (hu_c t - hv_c t) ∂intensityNu|
          ≤ ∫ t, |hu_c t - hv_c t| ∂intensityNu := abs_integral_le_integral_abs
        _ ≤ ∫ t, K_box.indicator (fun _ ↦ ε) t ∂intensityNu := by
            refine integral_mono (hu_c.integrable.sub hv_c.integrable).norm
              ((integrableOn_const (hs := hK_comp.measure_lt_top.ne)).integrable_indicator
                hK_comp.isClosed.measurableSet) fun t ↦ ?_
            have hpt : |hu_c t - hv_c t| ≤ |u t - v t| := by
              change |(1 - Real.exp (- u t)) - (1 - Real.exp (- v t))| ≤ |u t - v t|
              rw [show (1 - Real.exp (- u t)) - (1 - Real.exp (- v t)) =
                  Real.exp (- v t) - Real.exp (- u t) by ring, abs_sub_comm (u t)]
              exact abs_exp_neg_sub_le (hv t) (hu t)
            by_cases ht : t ∈ K_box
            · simp only [ht, Set.indicator_of_mem]
              exact hpt.trans ((huv t).trans (mul_le_of_le_one_right hε_pos.le
                (trapCutoff_le_one _ _ _ _ _)))
            · simp only [ht, not_false_eq_true, Set.indicator_of_notMem]
              have htrap0 : χ_trap t = 0 := by
                simp only [K_box, Set.mem_ofPred_eq, not_and_or, not_le] at ht
                rcases ht with h1 | h2
                · exact trapCutoff_eq_zero_of_le (by linarith) h1.le
                · exact trapCutoff_eq_zero_of_ge (by linarith) h2.le
              exact hpt.trans (by simpa [htrap0] using huv t)
        _ = ε * (intensityNu K_box).toReal := by
            rw [integral_indicator hK_comp.isClosed.measurableSet, setIntegral_const, smul_eq_mul,
              mul_comm]; rfl
    have hnu_le : (intensityNu K_box).toReal < C_nu := by
      have hfin_box :
          intensityNu {t : Set.Ioi (0 : ℝ) | a / 2 ≤ (t : ℝ) ∧ (t : ℝ) < b + 2} ≠ ⊤ := by
        rw [intensityNu_Ico (half_pos ha) (by linarith)]
        exact ENNReal.ofReal_ne_top
      have h1 := ENNReal.toReal_mono hfin_box
        (measure_mono (fun t (ht : t ∈ K_box) ↦
          show a / 2 ≤ (t : ℝ) ∧ (t : ℝ) < b + 2 from ⟨ht.1, ht.2.trans_lt (by linarith)⟩))
      rw [intensityNu_Ico (half_pos ha) (by linarith), ENNReal.toReal_ofReal
        (sub_nonneg.mpr (one_div_le_one_div_of_le (half_pos ha) (by linarith)))] at h1
      have hdiv_nn : 0 ≤ 1 / (b + 2) := by positivity
      dsimp only [C_nu]
      linarith
    calc |Real.exp (- ∫ t, hu_c t ∂intensityNu) - Real.exp (- ∫ t, hv_c t ∂intensityNu)|
        ≤ ε * (intensityNu K_box).toReal := (abs_exp_neg_sub_le hnn_u hnn_v).trans h2
      _ < ε * C_nu := mul_lt_mul_of_pos_left hnu_le hε_pos
      _ = r / 8 := by dsimp only [ε]; field_simp [hC_nu_pos.ne']
      _ < r / 2 := by linarith
  have h_gap_p := hint_bound φ_plus g hφ_plus_nn hg fun t ↦ by
    change |(g t + ε * χ_trap t) - g t| ≤ ε * χ_trap t
    have hχ_nn : 0 ≤ χ_trap t := trapCutoff_nonneg _ _ _ _ _
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hε_pos.le hχ_nn)]
  have h_gap_m := hint_bound φ_minus g hφ_minus_nn hg fun t ↦ by
    change |max (g t - ε) 0 - g t| ≤ ε * χ_trap t
    by_cases ht_supp : t ∈ tsupport g
    · have ht_ab := hsupp t ht_supp
      dsimp only [χ_trap]
      change |max (g t - ε) 0 - g t| ≤
        ε * trapCutoff (a / 2) (3 * a / 4) (b + 1 / 2) (b + 1) (t : ℝ)
      rw [trapCutoff_eq_one (by linarith) (by linarith)
        (by linarith) (by linarith), mul_one]
      by_cases hge : ε ≤ g t
      · rw [max_eq_left (sub_nonneg.mpr hge), show g t - ε - g t = -ε by ring, abs_neg,
          abs_of_pos hε_pos]
      · push Not at hge
        rw [max_eq_right (by linarith), zero_sub, abs_neg, abs_of_nonneg (hg t)]
        exact hge.le
    · rw [image_eq_zero_of_notMem_tsupport ht_supp, max_eq_right (by linarith),
        sub_self, abs_zero]
      have hχ_nn : 0 ≤ χ_trap t := trapCutoff_nonneg _ _ _ _ _
      exact mul_nonneg hε_pos.le hχ_nn
  filter_upwards [(hΓ_top.eventually (eventually_gt_atTop 0)).and
      (((tendsto_const_nhds (x := B)).div_atTop hΓ_top).eventually (gt_mem_nhds (half_pos ha))),
    Metric.tendsto_nhds.mp (hV_lap φ_plus hφ_plus_nn) (r / 4) (by positivity),
    Metric.tendsto_nhds.mp (hV_lap φ_minus hφ_minus_nn) (r / 4) (by positivity)] with L
    ⟨hΓ_pos, hB_lt⟩ hVp hVm
  have h_sand_int (ω : Ω) :
      ∫ t, φ_minus t ∂(potentialPointProcess d L α f Γ (fun m ↦ X m ω) :
        Measure (Set.Ioi (0 : ℝ))) ≤
      ∫ t, g t ∂(hamiltonianPointProcess d L α f Γ (fun m ↦ X m ω) :
        Measure (Set.Ioi (0 : ℝ))) ∧
      ∫ t, g t ∂(hamiltonianPointProcess d L α f Γ (fun m ↦ X m ω) :
        Measure (Set.Ioi (0 : ℝ))) ≤
      ∫ t, φ_plus t ∂(potentialPointProcess d L α f Γ (fun m ↦ X m ω) :
        Measure (Set.Ioi (0 : ℝ))) := by
    rw [hamiltonianPointProcess_def, potentialPointProcess_def,
      integral_rescaledEigPointProcess, integral_rescaledEigPointProcess,
      integral_rescaledEigPointProcess]
    have hderiv_M : ∀ x ≥ M, |deriv f x| ≤ η₀ * f x := fun x hx ↦ by
      have hm := hM₀ x ((le_max_left _ _).trans hx)
      have hx_pos : 0 < x := lt_of_le_of_lt (by positivity) hm.1
      have hxb := hm.2.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hf_pos x hx_pos)] at hxb
      exact hxb
    have hshift_M : ∀ x ≥ M, ∀ y, |x - y| ≤ 2 * (d : ℝ) → |f y| ≤ C * |f x| := fun x hx ↦
      (hM₀ x ((le_max_left _ _).trans hx)).2.2
    have hB_bound : ∀ x ∈ Set.Ioc 0 (M + 2 * (d : ℝ) + 1), f x ≤ B := fun x hx ↦
      (hB₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j _ ↦ ?_⟩
    · set eH := (isHermitian_hamiltonianMatrix d L α (fun m ↦ X m ω)).eigenvalues₀ j
      set eV := (isHermitian_potentialMatrix d L α (fun m ↦ X m ω)).eigenvalues₀ j
      by_cases hm0 : evalRescaled f (Γ L) φ_minus eV = 0
      · rw [hm0]; dsimp only [evalRescaled, extendZeroIoi]
        split_ifs <;> [exact hg _; exact le_rfl; exact le_rfl]
      · have heV_pos : 0 < eV ∧ 0 < f eV / Γ L := by
          dsimp only [evalRescaled, extendZeroIoi] at hm0
          split_ifs at hm0 with h1 h2
          · exact ⟨h1, h2⟩
          · exact False.elim (hm0 rfl)
          · exact False.elim (hm0 rfl)
        have heV_in : a < f eV / Γ L ∧ f eV / Γ L < b := by
          rw [evalRescaled_eq_of_pos heV_pos.1 heV_pos.2] at hm0
          exact hsupp ⟨f eV / Γ L, heV_pos.2⟩ (subset_tsupport g fun h0 ↦ hm0 (by
            change max (g ⟨f eV / Γ L, heV_pos.2⟩ - ε) 0 = 0
            rw [h0, zero_sub, max_eq_right (neg_nonpos.mpr hε_pos.le)]))
        obtain ⟨heH_pos, hfH_pos, hdiff⟩ := rescaled_close_of_weyl hf_pos hf_diff hC_pos hM_gt
          hδ_pos hb_pos hΓ_pos hderiv_M hshift_M hB_bound
          (by rw [abs_sub_comm]; exact abs_eigenvalues₀_hamiltonian_sub_potential_le d L α _ j)
          heV_pos.1 (hB_lt.trans (by linarith))
          (by linarith)
        rw [evalRescaled_eq_of_pos heV_pos.1 heV_pos.2, evalRescaled_eq_of_pos heH_pos hfH_pos]
        exact (h_close ⟨f eH / Γ L, hfH_pos⟩ ⟨f eV / Γ L, heV_pos.2⟩ hdiff).1
    · set eH := (isHermitian_hamiltonianMatrix d L α (fun m ↦ X m ω)).eigenvalues₀ j
      set eV := (isHermitian_potentialMatrix d L α (fun m ↦ X m ω)).eigenvalues₀ j
      by_cases hg0 : evalRescaled f (Γ L) g eH = 0
      · rw [hg0]; dsimp only [evalRescaled, extendZeroIoi]
        split_ifs <;> [exact hφ_plus_nn _; exact le_rfl; exact le_rfl]
      · have heH_pos : 0 < eH ∧ 0 < f eH / Γ L := by
          dsimp only [evalRescaled, extendZeroIoi] at hg0
          split_ifs at hg0 with h1 h2
          · exact ⟨h1, h2⟩
          · exact False.elim (hg0 rfl)
          · exact False.elim (hg0 rfl)
        have heH_in : a < f eH / Γ L ∧ f eH / Γ L < b := by
          rw [evalRescaled_eq_of_pos heH_pos.1 heH_pos.2] at hg0
          exact hsupp _ (subset_tsupport g hg0)
        obtain ⟨heV_pos, hfV_pos, hdiff⟩ := rescaled_close_of_weyl hf_pos hf_diff hC_pos hM_gt
          hδ_pos hb_pos hΓ_pos hderiv_M hshift_M hB_bound
          (abs_eigenvalues₀_hamiltonian_sub_potential_le d L α _ j)
          heH_pos.1 (hB_lt.trans (by linarith))
          (by linarith)
        rw [evalRescaled_eq_of_pos heH_pos.1 heH_pos.2, evalRescaled_eq_of_pos heV_pos hfV_pos]
        exact (h_close ⟨f eH / Γ L, heH_pos.2⟩ ⟨f eV / Γ L, hfV_pos⟩
          (by rwa [abs_sub_comm])).2
  have hE_lo := integral_mono (integrable_exp_neg_pointProcess (P := P) (hm_V L) hφ_plus_nn)
    (integrable_exp_neg_pointProcess (P := P) (hm_H L) hg)
    fun ω ↦ Real.exp_le_exp.mpr (neg_le_neg (h_sand_int ω).2)
  have hE_hi := integral_mono (integrable_exp_neg_pointProcess (P := P) (hm_H L) hg)
    (integrable_exp_neg_pointProcess (P := P) (hm_V L) hφ_minus_nn)
    fun ω ↦ Real.exp_le_exp.mpr (neg_le_neg (h_sand_int ω).1)
  rw [Real.dist_eq, abs_lt] at hVp hVm ⊢
  have hg1 := (abs_lt.mp h_gap_p).1
  have hg2 := (abs_lt.mp h_gap_m).2
  exact ⟨by linarith [hr, hVp.1, hg1, hE_lo], by linarith [hr, hVm.2, hg2, hE_hi]⟩

/-- **Theorem 2**: for `α ≥ 0`, i.i.d. site variables with tail inverse `f`, and Assumptions 1 and
2, the rescaled positive extremal eigenvalues of the finite-box random Schrödinger operator `H_L`
converge in distribution (in the vague topology on locally finite measures on `(0, ∞)`) to the
Poisson point process `poissonPointProcessNu` with intensity `ν(dx) = x⁻² dx`. -/
theorem theorem2_hamiltonianPointProcess_tendsto_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {X : (Fin d → ℤ) → Ω → ℝ} {f : ℝ → ℝ} {Γ : ℕ → ℝ}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_ident : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (htail : HasTailInv (P.map (X 0)) f) (hA1 : Assumption1 d f Γ)
    (hA2 : Assumption2 P α X f Γ) :
    Tendsto (fun L ↦ (ProbabilityMeasure.map ⟨P, inferInstance⟩
        (fun ω ↦ hamiltonianPointProcess d L α f Γ (fun m ↦ X m ω)) :
          ProbabilityMeasure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ)))))
      atTop (𝓝 poissonPointProcessNu) :=
  hamiltonianPointProcess_tendsto_poisson_of_potential hX_meas htail hA1
    (potentialPointProcess_tendsto_poisson hα hX_meas hX_indep hX_ident htail hA1 hA2)

end SecondLemma2AndTheorem2

end Papers.arxiv_2204_13947
