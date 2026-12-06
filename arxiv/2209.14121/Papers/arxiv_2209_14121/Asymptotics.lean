module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Heerten, Julia Krecklenberg, Christoph
   Thäle, "The proportion of triangles in a class of anisotropic Poisson line tessellations",
   arXiv:2209.14121v1, https://arxiv.org/abs/2209.14121v1, DOI: https://doi.org/10.1017/jpr.2023.45.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14121.Isotropic
public import Papers.arxiv_2209_14121.EquiDirections

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convergence of `p_3(G_k)` to the Isotropic Triangle Probability (Corollary 3)

This module formalizes Section 4.3 and Corollary 3 of Heerten, Krecklenberg, and Thäle
(`arXiv:2209.14121`) via the paper's Riemann-sum argument under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2209_14121.tendsto_four_mul_sq_mul_tan_sq`,
  `Papers.arxiv_2209_14121.tendsto_four_div_mul_tan_sq`,
  `Papers.arxiv_2209_14121.isBigO_four_div_mul_tan_sq`: asymptotic limit
  `4 k² tan²(π / (2k)) → π²` and `O(k⁻⁵)` remainder expansion (Eq. (15)).
* `Papers.arxiv_2209_14121.unitSquareTriangleKernel`,
  `Papers.arxiv_2209_14121.continuousOn_unitSquareTriangleKernel`: the continuous kernel on
  `[0, 1]²` supported on `{0 < t, 0 < s, t + s < 1}`.
* `Papers.arxiv_2209_14121.tendsto_unitSquareTriangleKernel_riemannSum`: Riemann-sum
  convergence of the discrete sum over `1 ≤ i ≤ k - 2`, `1 ≤ j ≤ k - i - 1` to the integral of
  `unitSquareTriangleKernel` over `[0, 1]²`.
* `Papers.arxiv_2209_14121.isotropicDoubleIntegral_eq_unit_square_integral`: change of variables
  `u = π t`, `v = -π s` identifying `isotropicDoubleIntegral` (Eq. (11)) with the limiting
  integral Eq. (16).
* `Papers.arxiv_2209_14121.tendsto_triangleProb_equiDir_integral`: Eq. (16).
* `Papers.arxiv_2209_14121.tendsto_triangleProb_equiDir`: Corollary 3,
  `p_3(G_k) → p_3(G_unif)` as `k → ∞`.

## Source correspondence

* Section 4.3 (`Triangles_Final.tex:956-973`):
  `tendsto_four_div_mul_tan_sq`, `tendsto_four_mul_sq_mul_tan_sq`, `isBigO_four_div_mul_tan_sq`,
  `unitSquareTriangleKernel`, `continuousOn_unitSquareTriangleKernel`,
  `tendsto_unitSquareTriangleKernel_riemannSum`, `isotropicDoubleIntegral_eq_unit_square_integral`,
  `tendsto_triangleProb_equiDir_integral`.
* Corollary 3 (`Triangles_Final.tex:419-421`): `tendsto_triangleProb_equiDir`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2209_14121

/-! ### Prefactor asymptotics Eq. (15) -/

/-- Asymptotic limit `4 k² tan²(π / (2k)) → π²` as `k → ∞`. -/
theorem tendsto_four_mul_sq_mul_tan_sq :
    Tendsto (fun k : ℕ ↦ 4 * (k : ℝ) ^ 2 * (Real.tan (Real.pi / (2 * (k : ℝ)))) ^ 2)
      atTop (𝓝 (Real.pi ^ 2)) := by
  have hsin : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul, inv_mul_eq_div] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hcos : Tendsto Real.cos (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.cos_zero] using
      (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have htan : Tendsto (fun x : ℝ ↦ Real.tan x / x) (𝓝[≠] 0) (𝓝 1) := by
    have hdiv := hsin.div hcos one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun x ↦ ?_
    change Real.sin x / x / Real.cos x = Real.tan x / x
    rw [Real.tan_eq_sin_div_cos, div_right_comm]
  let a : ℕ → ℝ := fun k ↦ Real.pi / (2 * (k : ℝ))
  have ha0 : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
  have ha_ne : Tendsto a atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha0
      (eventually_atTop.mpr ⟨1, fun k hk ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        exact (div_pos Real.pi_pos (by positivity)).ne'⟩)
  have hlim : Tendsto (fun k : ℕ ↦ Real.pi ^ 2 * (Real.tan (a k) / a k) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 * 1 ^ 2)) :=
    tendsto_const_nhds.mul ((htan.comp ha_ne).pow 2)
  rw [one_pow, mul_one] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  dsimp only [a]; field_simp [hk_pos.ne', Real.pi_pos.ne']; ring

/-- Asymptotic limit `k³ · (4 / k) tan²(π / (2k)) → π²` as `k → ∞`
(Eq. (15), `Triangles_Final.tex:960`). -/
theorem tendsto_four_div_mul_tan_sq :
    Tendsto
      (fun k : ℕ ↦ (k : ℝ) ^ 3 * ((4 / (k : ℝ)) * (Real.tan (Real.pi / (2 * (k : ℝ)))) ^ 2))
      atTop (𝓝 (Real.pi ^ 2)) := by
  refine tendsto_four_mul_sq_mul_tan_sq.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  field_simp [hk_pos.ne']

private lemma tan_sub_self_bounds {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 4) :
    0 ≤ Real.tan x - x ∧ Real.tan x - x ≤ 2 * x ^ 3 := by
  have hcos_pos_on : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 4), 1 / 2 ≤ Real.cos t := by
    intro t ht
    have hcos_eq : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    rw [← hcos_eq]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by linarith [ht.2, Real.pi_pos])
  have hcos_ne : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 4), Real.cos t ≠ 0 :=
    fun t ht ↦ ne_of_gt (by linarith [hcos_pos_on t ht])
  have htan_deriv : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 4),
      HasDerivAt (fun y : ℝ ↦ Real.tan y - y) (Real.tan t ^ 2) t := by
    intro t ht
    have h1 := (Real.hasDerivAt_tan (hcos_ne t ht)).sub (hasDerivAt_id t)
    have hsec : 1 / Real.cos t ^ 2 - 1 = Real.tan t ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]
      have hsq := Real.sin_sq_add_cos_sq t
      field_simp [hcos_ne t ht]
      linarith
    rwa [hsec] at h1
  have hmono : MonotoneOn (fun y : ℝ ↦ Real.tan y - y) (Icc 0 (Real.pi / 4)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ Real.tan t ^ 2)
      (convex_Icc 0 (Real.pi / 4)) ?_ ?_ ?_
    · exact ((Real.continuousOn_tan.mono fun t ht ↦
        hcos_ne t ht).sub continuousOn_id)
    · intro t ht
      exact (htan_deriv t (interior_subset ht)).hasDerivWithinAt
    · intro t _
      exact sq_nonneg _
  have hlo : 0 ≤ Real.tan x - x := by
    have := hmono ⟨le_rfl, by positivity⟩ ⟨hx0, hxpi⟩ hx0
    simpa using this
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 4),
      HasDerivAt (fun y : ℝ ↦ Real.tan y - y - 2 * y ^ 3)
        (Real.tan t ^ 2 - 6 * t ^ 2) t := by
    intro t ht
    have h1 := (htan_deriv t ht).sub ((hasDerivAt_pow 3 t).const_mul 2)
    convert h1 using 1
    ring
  have hanti : AntitoneOn (fun y : ℝ ↦ Real.tan y - y - 2 * y ^ 3) (Icc 0 (Real.pi / 4)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ Real.tan t ^ 2 - 6 * t ^ 2)
      (convex_Icc 0 (Real.pi / 4)) ?_ ?_ ?_
    · exact (((Real.continuousOn_tan.mono fun t ht ↦
        hcos_ne t ht).sub continuousOn_id).sub (continuousOn_const.mul (continuousOn_pow 3)))
    · intro t ht
      exact (hf_deriv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht_mem := interior_subset ht
      have hsin_le : |Real.sin t| ≤ t := by
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht_mem.1
          (by linarith [ht_mem.2, Real.pi_pos]))]
        exact Real.sin_le ht_mem.1
      have hcos_ge : 1 / 2 ≤ Real.cos t := hcos_pos_on t ht_mem
      have htan_sq : Real.tan t ^ 2 ≤ 4 * t ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow]
        have hsin_sq : Real.sin t ^ 2 ≤ t ^ 2 := by
          have := mul_self_le_mul_self (abs_nonneg _) hsin_le
          simpa [sq, abs_mul_abs_self] using this
        have hcos_sq : (1 / 4 : ℝ) ≤ Real.cos t ^ 2 := by nlinarith
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith [sq_nonneg t]
  have hhi : Real.tan x - x ≤ 2 * x ^ 3 := by
    have := hanti ⟨le_rfl, by positivity⟩ ⟨hx0, hxpi⟩ hx0
    simp only [Real.tan_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at this
    linarith
  exact ⟨hlo, hhi⟩

/-- Exact `O(k⁻⁵)` remainder expansion `(4 / k) tan²(π / (2k)) = π² / k³ + O(k⁻⁵)` as
`k → ∞` (Eq. (15), `Triangles_Final.tex:959-960`). -/
theorem isBigO_four_div_mul_tan_sq :
    (fun k : ℕ ↦
        (4 / (k : ℝ)) * (Real.tan (Real.pi / (2 * (k : ℝ)))) ^ 2 -
          Real.pi ^ 2 / (k : ℝ) ^ 3) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-5 : ℤ) := by
  refine Asymptotics.IsBigO.of_bound (2 * Real.pi ^ 4) (eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let x : ℝ := Real.pi / (2 * (k : ℝ))
  have hx0 : 0 ≤ x := by positivity
  have hxpi : x ≤ Real.pi / 4 := by
    dsimp only [x]
    gcongr
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨hlo, hhi⟩ := tan_sub_self_bounds hx0 hxpi
  have hx_le_one : x ≤ 1 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    linarith
  have hdiff_nonneg : 0 ≤ Real.tan x ^ 2 - x ^ 2 := by
    have : Real.tan x ^ 2 - x ^ 2 = (Real.tan x - x) * (Real.tan x + x) := by ring
    rw [this]
    exact mul_nonneg hlo (by linarith)
  have hdiff_le : Real.tan x ^ 2 - x ^ 2 ≤ 8 * x ^ 4 := by
    have hsum : Real.tan x + x ≤ 4 * x := by
      have : x ^ 3 ≤ x := by nlinarith [sq_nonneg x]
      linarith
    calc
      Real.tan x ^ 2 - x ^ 2 = (Real.tan x - x) * (Real.tan x + x) := by ring
      _ ≤ (2 * x ^ 3) * (4 * x) := mul_le_mul hhi hsum (by linarith) (by positivity)
      _ = 8 * x ^ 4 := by ring
  have hrew :
      (4 / (k : ℝ)) * (Real.tan x) ^ 2 - Real.pi ^ 2 / (k : ℝ) ^ 3 =
        (4 / (k : ℝ)) * (Real.tan x ^ 2 - x ^ 2) := by
    dsimp only [x]
    field_simp [hk_pos.ne']
    ring
  rw [hrew, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hdiff_nonneg),
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    (4 / (k : ℝ)) * (Real.tan x ^ 2 - x ^ 2)
      ≤ (4 / (k : ℝ)) * (8 * x ^ 4) := by gcongr
    _ = 2 * Real.pi ^ 4 * (k : ℝ) ^ (-5 : ℤ) := by
        dsimp only [x]
        rw [zpow_neg, show (5 : ℤ) = (5 : ℕ) from rfl, zpow_natCast]
        field_simp [hk_pos.ne']
        ring

/-! ### Unit-square triangle kernel and continuity on `[0, 1]²` -/

/-- The limiting integrand `(1 - t) sin(πt) sin(πs) sin((t+s)π) / (sin(πt) + sin(πs) +
sin((t+s)π))` extended by `0` outside the open triangle `{0 < t, 0 < s, t + s < 1}`. -/
def unitSquareTriangleKernel (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 then
    (1 - p.1) *
      (Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2) *
        Real.sin ((p.1 + p.2) * Real.pi)) /
      (Real.sin (Real.pi * p.1) + Real.sin (Real.pi * p.2) +
        Real.sin ((p.1 + p.2) * Real.pi))
  else 0

lemma unitSquareTriangleKernel_def :
    unitSquareTriangleKernel = fun p : ℝ × ℝ ↦
      if 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 then
        (1 - p.1) *
          (Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2) *
            Real.sin ((p.1 + p.2) * Real.pi)) /
          (Real.sin (Real.pi * p.1) + Real.sin (Real.pi * p.2) +
            Real.sin ((p.1 + p.2) * Real.pi))
      else 0 := by rfl

@[simp]
lemma unitSquareTriangleKernel_apply (p : ℝ × ℝ) :
    unitSquareTriangleKernel p =
      if 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 then
        (1 - p.1) *
          (Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2) *
            Real.sin ((p.1 + p.2) * Real.pi)) /
          (Real.sin (Real.pi * p.1) + Real.sin (Real.pi * p.2) +
            Real.sin ((p.1 + p.2) * Real.pi))
      else 0 := by rfl

private def kernelBound (p : ℝ × ℝ) : ℝ :=
  min |Real.sin (Real.pi * p.1)|
    (min |Real.sin (Real.pi * p.2)| |Real.sin ((p.1 + p.2) * Real.pi)|)

private lemma sin_tri_pos {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hts : t + s < 1) :
    0 < Real.sin (Real.pi * t) ∧ 0 < Real.sin (Real.pi * s) ∧
      0 < Real.sin ((t + s) * Real.pi) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht) (by nlinarith [Real.pi_pos]),
   Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs) (by nlinarith [Real.pi_pos]),
   Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) Real.pi_pos) (by nlinarith [Real.pi_pos])⟩

private lemma unitSquareTriangleKernel_nonneg (p : ℝ × ℝ) : 0 ≤ unitSquareTriangleKernel p := by
  rw [unitSquareTriangleKernel_apply]
  split_ifs with hp
  · obtain ⟨ha, hb, hc⟩ := sin_tri_pos hp.1 hp.2.1 hp.2.2
    have h1 : 0 ≤ 1 - p.1 := by linarith [hp.2.1, hp.2.2]
    positivity
  · exact le_rfl

private lemma unitSquareTriangleKernel_le_kernelBound (p : ℝ × ℝ) :
    unitSquareTriangleKernel p ≤ kernelBound p := by
  rw [unitSquareTriangleKernel_apply]
  split_ifs with hp
  · obtain ⟨ha_pos, hb_pos, hc_pos⟩ := sin_tri_pos hp.1 hp.2.1 hp.2.2
    set a := Real.sin (Real.pi * p.1); set b := Real.sin (Real.pi * p.2)
    set c := Real.sin ((p.1 + p.2) * Real.pi)
    have ha1 : a ≤ 1 := Real.sin_le_one _; have hb1 : b ≤ 1 := Real.sin_le_one _
    have hc1 : c ≤ 1 := Real.sin_le_one _; have hden_pos : 0 < a + b + c := by linarith
    have hratio : (1 - p.1) * (a * b * c) / (a + b + c) ≤ (a * b * c) / (a + b + c) := by
      rw [mul_div_assoc]
      exact mul_le_of_le_one_left (div_nonneg (by positivity) hden_pos.le) (by linarith [hp.1])
    have hle_a : (a * b * c) / (a + b + c) ≤ a :=
      (div_le_iff₀ hden_pos).mpr (by nlinarith [mul_le_of_le_one_left hc_pos.le hb1])
    have hle_b : (a * b * c) / (a + b + c) ≤ b :=
      (div_le_iff₀ hden_pos).mpr (by nlinarith [mul_le_of_le_one_left hc_pos.le ha1])
    have hle_c : (a * b * c) / (a + b + c) ≤ c :=
      (div_le_iff₀ hden_pos).mpr (by nlinarith [mul_le_of_le_one_left hb_pos.le ha1])
    dsimp only [kernelBound]; rw [abs_of_pos ha_pos, abs_of_pos hb_pos, abs_of_pos hc_pos]
    exact le_min (hratio.trans hle_a) (le_min (hratio.trans hle_b) (hratio.trans hle_c))
  · dsimp only [kernelBound]
    exact le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))

private lemma unitSquareTriangleKernel_le_one (p : ℝ × ℝ) : unitSquareTriangleKernel p ≤ 1 :=
  (unitSquareTriangleKernel_le_kernelBound p).trans
    ((min_le_left _ _).trans (Real.abs_sin_le_one _))

/-- `unitSquareTriangleKernel` is continuous on the closed unit square `[0, 1] × [0, 1]`. -/
theorem continuousOn_unitSquareTriangleKernel :
    ContinuousOn unitSquareTriangleKernel (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  let U : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}
  by_cases hpU : p ∈ U
  · have hU_open : IsOpen U := by
      rw [show U = ({q : ℝ × ℝ | 0 < q.1} ∩ {q : ℝ × ℝ | 0 < q.2}) ∩
            {q : ℝ × ℝ | q.1 + q.2 < 1} by ext q; simp [U, and_assoc]]
      exact ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const continuous_snd)).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)
    obtain ⟨ha, hb, hc⟩ := sin_tri_pos hpU.1 hpU.2.1 hpU.2.2
    have hc1 : Continuous (fun q : ℝ × ℝ ↦ (1 - q.1) *
        (Real.sin (Real.pi * q.1) * Real.sin (Real.pi * q.2) *
          Real.sin ((q.1 + q.2) * Real.pi))) := by fun_prop
    have hc2 : Continuous (fun q : ℝ × ℝ ↦
        Real.sin (Real.pi * q.1) + Real.sin (Real.pi * q.2) +
          Real.sin ((q.1 + q.2) * Real.pi)) := by fun_prop
    refine (hc1.continuousAt.div hc2.continuousAt (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hpU] with q hq
    have hq' : 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1 := hq
    rw [unitSquareTriangleKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hq' h]
    rfl
  · by_cases hgt : 1 < p.1 + p.2
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (continuous_fst.add continuous_snd)).mem_nhds
        hgt] with q hq
      rw [unitSquareTriangleKernel_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 (not_lt_of_gt hq)]
    · have hp_zero : unitSquareTriangleKernel p = 0 := by
        rw [unitSquareTriangleKernel_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hpU
      have hbound_p : kernelBound p = 0 := by
        have hdisj : p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = 1 := by
          by_contra hcon; push Not at hcon
          exact hpU ⟨lt_of_le_of_ne hp.1.1 (Ne.symm hcon.1),
            lt_of_le_of_ne hp.2.1 (Ne.symm hcon.2.1), lt_of_le_of_ne (le_of_not_gt hgt) hcon.2.2⟩
        rcases hdisj with h1 | h2 | h3
        · simp [kernelBound, h1]
        · simp [kernelBound, h2]
        · simp [kernelBound, h3]
      have hbound_cont : Continuous kernelBound := by
        change Continuous (fun q : ℝ × ℝ ↦ min |Real.sin (Real.pi * q.1)|
          (min |Real.sin (Real.pi * q.2)| |Real.sin ((q.1 + q.2) * Real.pi)|)); fun_prop
      have hbound_tend : Tendsto kernelBound (𝓝 p) (𝓝 0) := by
        simpa [hbound_p] using (hbound_cont.continuousAt (x := p)).tendsto
      rw [ContinuousAt, hp_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tend
        unitSquareTriangleKernel_nonneg unitSquareTriangleKernel_le_kernelBound

/-! ### Riemann-sum convergence over the unit square -/

private def subSquare (k i j : ℕ) : Set (ℝ × ℝ) :=
  Ico ((i : ℝ) / k) (((i + 1 : ℕ) : ℝ) / k) ×ˢ Ico ((j : ℝ) / k) (((j + 1 : ℕ) : ℝ) / k)

private lemma biUnion_Ico_div (k : ℕ) (hk : 1 ≤ k) :
    (⋃ i ∈ Finset.range k, Ico ((i : ℝ) / k) (((i + 1 : ℕ) : ℝ) / k)) = Ico (0 : ℝ) 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  ext x; simp only [mem_iUnion, Finset.mem_range, exists_prop, mem_Ico]
  refine ⟨fun ⟨i, hi, hlo, hhi⟩ ↦ ⟨le_trans (by positivity) hlo, lt_of_lt_of_le hhi
      ((div_le_one hk_pos).mpr (by exact_mod_cast (by omega : i + 1 ≤ k)))⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨⌊x * (k : ℝ)⌋₊, (Nat.floor_lt (mul_nonneg hx0 hk_pos.le)).mpr (by nlinarith),
      (div_le_iff₀ hk_pos).mpr (Nat.floor_le (mul_nonneg hx0 hk_pos.le)), ?_⟩⟩
  rw [lt_div_iff₀ hk_pos, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one (x * (k : ℝ))

private lemma biUnion_subSquare (k : ℕ) (hk : 1 ≤ k) :
    (⋃ ij ∈ Finset.range k ×ˢ Finset.range k, subSquare k ij.1 ij.2) =
      Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
  ext ⟨x, y⟩; simp only [mem_iUnion, Finset.mem_product, Finset.mem_range, mem_prod, subSquare]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, hx, hy⟩; rw [← biUnion_Ico_div k hk]
    exact ⟨mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hx⟩,
      mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, hy⟩⟩
  · rintro ⟨hx, hy⟩; rw [← biUnion_Ico_div k hk] at hx hy
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx; obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy
    exact ⟨⟨i, j⟩, ⟨Finset.mem_range.mp hi, Finset.mem_range.mp hj⟩, hxi, hyj⟩

private lemma disjoint_Ico_div {k a b : ℕ} (hab : a ≠ b) :
    Disjoint (Ico ((a : ℝ) / k) (((a + 1 : ℕ) : ℝ) / k))
      (Ico ((b : ℝ) / k) (((b + 1 : ℕ) : ℝ) / k)) := by
  wlog hlt : a < b
  · exact (this hab.symm (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)).symm
  rw [Set.disjoint_left]; intro x hxa hxb
  have hle : ((a + 1 : ℕ) : ℝ) / k ≤ (b : ℝ) / k := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      rw [div_le_div_iff_of_pos_right hk_pos]; exact_mod_cast (by omega : a + 1 ≤ b)
  linarith [hxa.2, hxb.1]

private lemma pairwiseDisjoint_subSquare (k : ℕ) :
    (((Finset.range k ×ˢ Finset.range k : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).Pairwise
      (Function.onFun Disjoint fun ij : ℕ × ℕ ↦ subSquare k ij.1 ij.2) := by
  intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
  intro ⟨x, y⟩ hp1 hp2
  by_cases hi : i₁ = i₂
  · exact Set.disjoint_left.mp (disjoint_Ico_div (fun h ↦ hne (Prod.ext hi h))) hp1.2 hp2.2
  · exact Set.disjoint_left.mp (disjoint_Ico_div hi) hp1.1 hp2.1

private lemma volume_subSquare (k i j : ℕ) (hk : 1 ≤ k) :
    volume (subSquare k i j) = ENNReal.ofReal (1 / (k : ℝ) ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : (((i + 1 : ℕ) : ℝ) / k - (i : ℝ) / k) = 1 / (k : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; ring
  have h2 : (((j + 1 : ℕ) : ℝ) / k - (j : ℝ) / k) = 1 / (k : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; ring
  rw [subSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    h1, h2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma volume_real_subSquare (k i j : ℕ) (hk : 1 ≤ k) :
    volume.real (subSquare k i j) = 1 / (k : ℝ) ^ 2 := by
  rw [Measure.real_def, volume_subSquare k i j hk, ENNReal.toReal_ofReal (by positivity)]

private lemma integrableOn_unitSquareTriangleKernel :
    IntegrableOn unitSquareTriangleKernel (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  continuousOn_unitSquareTriangleKernel.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma restrict_Icc_prod_eq_Ico :
    (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_congr_set Ico_ae_eq_Icc]

private lemma integral_unitSquareTriangleKernel_eq_sum (k : ℕ) (hk : 1 ≤ k) :
    (∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, unitSquareTriangleKernel p) =
      ∑ ij ∈ Finset.range k ×ˢ Finset.range k,
        ∫ p in subSquare k ij.1 ij.2, unitSquareTriangleKernel p := by
  have hint_Ico : IntegrableOn unitSquareTriangleKernel (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
    rw [IntegrableOn, ← restrict_Icc_prod_eq_Ico]; exact integrableOn_unitSquareTriangleKernel
  have hint_sub : ∀ ij ∈ Finset.range k ×ˢ Finset.range k,
      IntegrableOn unitSquareTriangleKernel (subSquare k ij.1 ij.2) := fun ij hij ↦
    hint_Ico.mono_set (by
      rw [← biUnion_subSquare k hk]
      exact subset_biUnion_of_mem (u := fun ij : ℕ × ℕ ↦ subSquare k ij.1 ij.2) hij)
  rw [show (∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, unitSquareTriangleKernel p) =
        ∫ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, unitSquareTriangleKernel p by
      simp only [restrict_Icc_prod_eq_Ico],
    ← biUnion_subSquare k hk]
  exact integral_biUnion_finset (s := fun ij : ℕ × ℕ ↦ subSquare k ij.1 ij.2)
    (Finset.range k ×ˢ Finset.range k) (fun ij _ ↦ measurableSet_Ico.prod measurableSet_Ico)
    (pairwiseDisjoint_subSquare k) hint_sub

private lemma sum_triangleFilter_eq (k : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ ij ∈ (Finset.range k ×ˢ Finset.range k).filter
        (fun ij ↦ 1 ≤ ij.1 ∧ ij.1 ≤ k - 2 ∧ 1 ≤ ij.2 ∧ ij.2 ≤ k - ij.1 - 1), f ij) =
      ∑ i ∈ Finset.Icc 1 (k - 2), ∑ j ∈ Finset.Icc 1 (k - i - 1), f (i, j) := by
  classical
  let g : ℕ → Finset (ℕ × ℕ) := fun i ↦ (Finset.Icc 1 (k - i - 1)).image (fun j ↦ (i, j))
  have hfilt : (Finset.range k ×ˢ Finset.range k).filter
        (fun ij ↦ 1 ≤ ij.1 ∧ ij.1 ≤ k - 2 ∧ 1 ≤ ij.2 ∧ ij.2 ≤ k - ij.1 - 1) =
      (Finset.Icc 1 (k - 2)).biUnion g := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_image, Prod.ext_iff, g]
    refine ⟨fun ⟨_, h1, h2, h3, h4⟩ ↦ ⟨i, ⟨h1, h2⟩, j, ⟨h3, h4⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨i', ⟨h1, h2⟩, j', ⟨h3, h4⟩, rfl, rfl⟩
    exact ⟨⟨by omega, by omega⟩, h1, h2, h3, h4⟩
  have hdisj : (Finset.Icc 1 (k - 2) : Set ℕ).PairwiseDisjoint g := by
    intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2; simp only [Finset.mem_image, Prod.ext_iff, g] at h1 h2
    obtain ⟨_, _, rfl, _⟩ := h1; obtain ⟨_, _, rfl, _⟩ := h2; exact hne rfl
  rw [hfilt, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_image fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2

/-- Riemann-sum convergence of the normalized discrete double sum in Theorem 2
to the integral of `unitSquareTriangleKernel` over `[0, 1] × [0, 1]`. -/
theorem tendsto_unitSquareTriangleKernel_riemannSum :
    Tendsto
      (fun k : ℕ ↦
        (1 / (k : ℝ) ^ 2) *
          ∑ i ∈ Finset.Icc 1 (k - 2), ∑ j ∈ Finset.Icc 1 (k - i - 1),
            unitSquareTriangleKernel ((i : ℝ) / k, (j : ℝ) / k))
      atTop
      (𝓝 (∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, unitSquareTriangleKernel p)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hunif : UniformContinuousOn unitSquareTriangleKernel (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      continuousOn_unitSquareTriangleKernel
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (1 / δ) (4 / ε))
  refine ⟨max 3 N₀, fun k hkN ↦ ?_⟩
  have hk : 3 ≤ k := (le_max_left 3 N₀).trans hkN
  have hk_ge1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_gt_max : max (1 / δ) (4 / ε) < (k : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast (le_max_right 3 N₀).trans hkN)
  have hinv_lt_δ : 1 / (k : ℝ) < δ := by
    rw [one_div, inv_lt_comm₀ hk_pos hδ_pos]
    simpa [one_div] using lt_of_le_of_lt (le_max_left _ _) hk_gt_max
  have htwo_lt_half : 2 / (k : ℝ) < ε / 2 := by
    have h2 : 4 / ε < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk_gt_max
    rw [div_lt_div_iff₀ hk_pos zero_lt_two]; rw [div_lt_iff₀ hε] at h2; linarith
  let K := unitSquareTriangleKernel; let G := Finset.range k ×ˢ Finset.range k
  let T := G.filter (fun ij ↦ 1 ≤ ij.1 ∧ ij.1 ≤ k - 2 ∧ 1 ≤ ij.2 ∧ ij.2 ≤ k - ij.1 - 1)
  have hTS : T ⊆ G := Finset.filter_subset _ G
  let S_k : ℝ := (1 / (k : ℝ) ^ 2) * ∑ i ∈ Finset.Icc 1 (k - 2), ∑ j ∈ Finset.Icc 1 (k - i - 1),
    K ((i : ℝ) / k, (j : ℝ) / k)
  let I : ℝ := ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, K p
  have hS_eq :
      S_k = ∑ ij ∈ T, ∫ _ in subSquare k ij.1 ij.2, K ((ij.1 : ℝ) / k, (ij.2 : ℝ) / k) := by
    dsimp only [S_k]
    rw [← sum_triangleFilter_eq k (fun ij ↦ K ((ij.1 : ℝ) / k, (ij.2 : ℝ) / k)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun ij _ ↦ by
      rw [setIntegral_const, smul_eq_mul, volume_real_subSquare k ij.1 ij.2 hk_ge1]
  have hint_sub : ∀ ij ∈ G, IntegrableOn K (subSquare k ij.1 ij.2) := fun ij hij ↦
    integrableOn_unitSquareTriangleKernel.mono_set
      ((subset_biUnion_of_mem (u := fun ij : ℕ × ℕ ↦ subSquare k ij.1 ij.2) hij).trans
        ((biUnion_subSquare k hk_ge1).le.trans (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)))
  have hdiff : I - S_k =
      (∑ ij ∈ T, ∫ p in subSquare k ij.1 ij.2, (K p - K ((ij.1 : ℝ) / k, (ij.2 : ℝ) / k))) +
      ∑ ij ∈ G \ T, ∫ p in subSquare k ij.1 ij.2, K p := by
    dsimp only [I]
    rw [integral_unitSquareTriangleKernel_eq_sum k hk_ge1, hS_eq, ← Finset.sum_sdiff hTS,
      add_sub_assoc, add_comm]
    congr 1; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ij hij ↦ (integral_sub (hint_sub ij (hTS hij))
      (integrableOn_const
        (hs := by rw [volume_subSquare k ij.1 ij.2 hk_ge1]; exact ENNReal.ofReal_ne_top))).symm
  have hT_bound : ‖∑ ij ∈ T, ∫ p in subSquare k ij.1 ij.2,
      (K p - K ((ij.1 : ℝ) / k, (ij.2 : ℝ) / k))‖ ≤ ε / 2 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ij ∈ T, ‖∫ p in subSquare k ij.1 ij.2,
          (K p - K ((ij.1 : ℝ) / k, (ij.2 : ℝ) / k))‖ ≤ (ε / 2) * (1 / (k : ℝ) ^ 2) := by
      intro ij hij; rw [← volume_real_subSquare k ij.1 ij.2 hk_ge1]
      refine norm_setIntegral_le_of_norm_le_const
        (by rw [volume_subSquare k ij.1 ij.2 hk_ge1]; exact ENNReal.ofReal_lt_top) fun p hp ↦ ?_
      have hsub : subSquare k ij.1 ij.2 ⊆ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
        rw [← biUnion_subSquare k hk_ge1]
        exact subset_biUnion_of_mem (u := fun ij : ℕ × ℕ ↦ subSquare k ij.1 ij.2) (hTS hij)
      have hpS : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
        prod_mono Ico_subset_Icc_self Ico_subset_Icc_self (hsub hp)
      have hij_G := Finset.mem_product.mp (hTS hij)
      have hij_mem : ((ij.1 : ℝ) / k, (ij.2 : ℝ) / k) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
        ⟨⟨by positivity,
          (div_le_one hk_pos).mpr (by exact_mod_cast (Finset.mem_range.mp hij_G.1).le)⟩,
         ⟨by positivity,
          (div_le_one hk_pos).mpr (by exact_mod_cast (Finset.mem_range.mp hij_G.2).le)⟩⟩
      have hdist : dist p ((ij.1 : ℝ) / k, (ij.2 : ℝ) / k) < δ := by
        rw [Prod.dist_eq, max_lt_iff]; refine ⟨?_, ?_⟩
        · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp.1.1)]
          have hhi := hp.1.2; rw [Nat.cast_add, Nat.cast_one, add_div] at hhi
          exact (by linarith : p.1 - (ij.1 : ℝ) / k < 1 / (k : ℝ)).trans hinv_lt_δ
        · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp.2.1)]
          have hhi := hp.2.2; rw [Nat.cast_add, Nat.cast_one, add_div] at hhi
          exact (by linarith : p.2 - (ij.2 : ℝ) / k < 1 / (k : ℝ)).trans hinv_lt_δ
      rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (hδ p hpS _ hij_mem hdist).le
    have hcard : (T.card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hle := Finset.card_le_card hTS
      rw [Finset.card_product, Finset.card_range, ← sq] at hle; exact_mod_cast hle
    exact ((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp [hk_pos.ne']))
  have hB_bound : ‖∑ ij ∈ G \ T, ∫ p in subSquare k ij.1 ij.2, K p‖ ≤ 2 / (k : ℝ) := by
    let B := (G \ T).filter (fun ij ↦ ij.1 = 0 ∨ ij.2 = 0)
    have hrest_zero : ∀ ij ∈ (G \ T) \ B, ∫ p in subSquare k ij.1 ij.2, K p = 0 := by
      intro ij hij
      rcases Finset.mem_sdiff.mp hij with ⟨hijGT, hijB⟩
      rcases Finset.mem_sdiff.mp hijGT with ⟨hijG, hijT⟩
      have hnot0 : ¬(ij.1 = 0 ∨ ij.2 = 0) := fun h ↦ hijB (Finset.mem_filter.mpr ⟨hijGT, h⟩)
      push Not at hnot0
      have hsum_ge : k ≤ ij.1 + ij.2 := by
        by_contra hlt; exact hijT (Finset.mem_filter.mpr
          ⟨hijG, Nat.pos_of_ne_zero hnot0.1, by omega, Nat.pos_of_ne_zero hnot0.2, by omega⟩)
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
      have h2 : (1 : ℝ) ≤ (ij.1 : ℝ) / k + (ij.2 : ℝ) / k := by
        rw [← add_div, one_le_div hk_pos]; exact_mod_cast hsum_ge
      have hge1 : 1 ≤ p.1 + p.2 := h2.trans (add_le_add hp.1.1 hp.2.1)
      dsimp only [K]
      rw [unitSquareTriangleKernel_apply, ite_eq_right_iff.mpr fun h ↦ by linarith [h.2.2]]
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun ij ↦ ij.1 = 0 ∨ ij.2 = 0) (G \ T)),
      Finset.sum_eq_zero hrest_zero, zero_add]
    refine (norm_sum_le _ _).trans ?_
    have htermB : ∀ ij ∈ B, ‖∫ p in subSquare k ij.1 ij.2, K p‖ ≤ 1 / (k : ℝ) ^ 2 := by
      intro ij _
      rw [← one_mul (1 / (k : ℝ) ^ 2), ← volume_real_subSquare k ij.1 ij.2 hk_ge1]
      refine norm_setIntegral_le_of_norm_le_const
        (by rw [volume_subSquare k ij.1 ij.2 hk_ge1]; exact ENNReal.ofReal_lt_top) fun p _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (unitSquareTriangleKernel_nonneg p)]
      exact unitSquareTriangleKernel_le_one p
    have hB_sub : B ⊆ ({0} ×ˢ Finset.range k) ∪ (Finset.range k ×ˢ {0}) := fun ij hij ↦ by
      simp only [B, G, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product, Finset.mem_range,
        Finset.mem_union, Finset.mem_singleton] at hij ⊢
      rcases hij.2 with h1 | h2 <;> [exact Or.inl ⟨h1, hij.1.1.2⟩; exact Or.inr ⟨hij.1.1.1, h2⟩]
    have hB_card : (B.card : ℝ) ≤ 2 * (k : ℝ) := by
      have h := (Finset.card_le_card hB_sub).trans (Finset.card_union_le _ _)
      simp only [Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul,
        mul_one] at h
      exact_mod_cast h.trans (by omega)
    exact ((Finset.sum_le_sum htermB).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right hB_card (by positivity)).trans_eq (by field_simp [hk_pos.ne']))
  rw [dist_comm, Real.dist_eq, ← Real.norm_eq_abs, hdiff]
  exact ((norm_add_le _ _).trans (add_le_add hT_bound hB_bound)).trans_lt
    (by linarith [htwo_lt_half])

/-! ### Identification with `isotropicDoubleIntegral` and Corollary 3 -/

private def sinTriRatio (t s : ℝ) : ℝ :=
  (Real.sin (Real.pi * t) * Real.sin (Real.pi * s) * Real.sin ((t + s) * Real.pi)) /
    (Real.sin (Real.pi * t) + Real.sin (Real.pi * s) + Real.sin ((t + s) * Real.pi))

private lemma integral_unitSquareTriangleKernel_eq_iterated :
    (∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, unitSquareTriangleKernel p) =
      ∫ t in Ioo (0 : ℝ) 1, (1 - t) * ∫ s in Ioo (0 : ℝ) (1 - t), sinTriRatio t s := by
  have hres : (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hint : Integrable unitSquareTriangleKernel
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [← hres]; exact integrableOn_unitSquareTriangleKernel
  rw [show (∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, unitSquareTriangleKernel p) =
        ∫ p, unitSquareTriangleKernel p
          ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) by
      simp only [← hres],
    MeasureTheory.integral_prod unitSquareTriangleKernel hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [← integral_indicator measurableSet_Ioo]
  have hind : (Ioo (0 : ℝ) 1).indicator (fun s ↦ unitSquareTriangleKernel (t, s)) =
      (Ioo (0 : ℝ) (1 - t)).indicator (fun s ↦ (1 - t) * sinTriRatio t s) := by
    ext s; simp only [indicator, mem_Ioo, sinTriRatio]
    split_ifs with h1 h2 h3
    · rw [unitSquareTriangleKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1, h2.1,
        by linarith [h2.2]⟩ h]; ring
    · rw [unitSquareTriangleKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd ⟨h1.1,
        by linarith [h.2.2]⟩ h2]
    · exact absurd ⟨h3.1, by linarith [ht.1, h3.2]⟩ h1
    · rfl
  rw [hind, integral_indicator measurableSet_Ioo, integral_const_mul]

/-- Change of variables `u = π t`, `v = -π s` identifying `isotropicDoubleIntegral`
(Eq. (11)) with the unit-square limiting integral Eq. (16)
(`Triangles_Final.tex:970-972`). -/
theorem isotropicDoubleIntegral_eq_unit_square_integral :
    isotropicDoubleIntegral =
      Real.pi ^ 2 *
        ∫ t in Ioo (0 : ℝ) 1,
          (1 - t) *
            ∫ s in Ioo (0 : ℝ) (1 - t),
              (Real.sin (Real.pi * t) * Real.sin (Real.pi * s) * Real.sin ((t + s) * Real.pi)) /
                (Real.sin (Real.pi * t) + Real.sin (Real.pi * s) +
                  Real.sin ((t + s) * Real.pi)) := by
  change _ = Real.pi ^ 2 *
    ∫ t in Ioo (0 : ℝ) 1, (1 - t) * ∫ s in Ioo (0 : ℝ) (1 - t), sinTriRatio t s
  rw [isotropicDoubleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have houter := intervalIntegral.smul_integral_comp_mul_left
    (fun ϕ₁ ↦ ((Real.pi - ϕ₁) / Real.pi) * ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) 0,
      (Real.sin ϕ₁ * Real.sin ϕ₂ * Real.sin (ϕ₁ - ϕ₂)) /
        (Real.sin ϕ₂ - Real.sin ϕ₁ - Real.sin (ϕ₁ - ϕ₂))) Real.pi (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at houter
  rw [← houter, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hcongr : EqOn
      (fun t ↦ ((Real.pi - Real.pi * t) / Real.pi) * ∫ ϕ₂ in Ioo (Real.pi * t - Real.pi) 0,
        (Real.sin (Real.pi * t) * Real.sin ϕ₂ * Real.sin (Real.pi * t - ϕ₂)) /
          (Real.sin ϕ₂ - Real.sin (Real.pi * t) - Real.sin (Real.pi * t - ϕ₂)))
      (fun t ↦ Real.pi * ((1 - t) * ∫ s in Ioo (0 : ℝ) (1 - t), sinTriRatio t s)) (Ioo 0 1) := by
    intro t ht; dsimp only
    have hcoef : (Real.pi - Real.pi * t) / Real.pi = 1 - t := by field_simp [Real.pi_pos.ne']
    have hinner : (∫ ϕ₂ in Ioo (Real.pi * t - Real.pi) 0,
          (Real.sin (Real.pi * t) * Real.sin ϕ₂ * Real.sin (Real.pi * t - ϕ₂)) /
            (Real.sin ϕ₂ - Real.sin (Real.pi * t) - Real.sin (Real.pi * t - ϕ₂))) =
        Real.pi * ∫ s in Ioo (0 : ℝ) (1 - t), sinTriRatio t s := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos, ht.2])]
      have hneg := intervalIntegral.integral_comp_neg
        (fun ϕ₂ ↦ (Real.sin (Real.pi * t) * Real.sin ϕ₂ * Real.sin (Real.pi * t - ϕ₂)) /
          (Real.sin ϕ₂ - Real.sin (Real.pi * t) - Real.sin (Real.pi * t - ϕ₂)))
        (a := (0 : ℝ)) (b := Real.pi * (1 - t))
      rw [neg_zero, show -(Real.pi * (1 - t)) = Real.pi * t - Real.pi by ring] at hneg; rw [← hneg]
      have hscale := intervalIntegral.smul_integral_comp_mul_left
        (fun v ↦ (Real.sin (Real.pi * t) * Real.sin (-v) * Real.sin (Real.pi * t - (-v))) /
          (Real.sin (-v) - Real.sin (Real.pi * t) - Real.sin (Real.pi * t - (-v))))
        Real.pi (a := (0 : ℝ)) (b := 1 - t)
      rw [mul_zero, smul_eq_mul] at hscale
      rw [← hscale, intervalIntegral.integral_of_le (by linarith [ht.2]),
        integral_Ioc_eq_integral_Ioo]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      dsimp only [sinTriRatio]
      rw [Real.sin_neg, show Real.pi * t - -(Real.pi * s) = (t + s) * Real.pi by ring,
        show Real.sin (Real.pi * t) * -Real.sin (Real.pi * s) * Real.sin ((t + s) * Real.pi) =
          -(Real.sin (Real.pi * t) * Real.sin (Real.pi * s) * Real.sin ((t + s) * Real.pi)) by ring,
        show -Real.sin (Real.pi * s) - Real.sin (Real.pi * t) - Real.sin ((t + s) * Real.pi) =
          -(Real.sin (Real.pi * t) + Real.sin (Real.pi * s) + Real.sin ((t + s) * Real.pi)) by ring,
        neg_div_neg_eq]
    rw [hcoef, hinner]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, ← mul_assoc, ← sq]

/-- Limiting integral formula Eq. (16) (`Triangles_Final.tex:970`). -/
theorem tendsto_triangleProb_equiDir_integral :
    Tendsto (fun k : ℕ ↦ triangleProb (equiDirMeasure k)) atTop
      (𝓝 (Real.pi ^ 2 *
        ∫ t in Ioo (0 : ℝ) 1,
          (1 - t) *
            ∫ s in Ioo (0 : ℝ) (1 - t),
              (Real.sin (Real.pi * t) * Real.sin (Real.pi * s) * Real.sin ((t + s) * Real.pi)) /
                (Real.sin (Real.pi * t) + Real.sin (Real.pi * s) +
                  Real.sin ((t + s) * Real.pi)))) := by
  change Tendsto _ atTop (𝓝 (Real.pi ^ 2 *
    ∫ t in Ioo (0 : ℝ) 1, (1 - t) * ∫ s in Ioo (0 : ℝ) (1 - t), sinTriRatio t s))
  have hprod : Tendsto
      (fun k : ℕ ↦
        ((k : ℝ) ^ 3 * ((4 / (k : ℝ)) * (Real.tan (Real.pi / (2 * (k : ℝ)))) ^ 2)) *
          ((1 / (k : ℝ) ^ 2) * ∑ i ∈ Finset.Icc 1 (k - 2), ∑ j ∈ Finset.Icc 1 (k - i - 1),
            unitSquareTriangleKernel ((i : ℝ) / k, (j : ℝ) / k)))
      atTop (𝓝 (Real.pi ^ 2 *
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, unitSquareTriangleKernel p)) :=
    tendsto_four_div_mul_tan_sq.mul tendsto_unitSquareTriangleKernel_riemannSum
  rw [integral_unitSquareTriangleKernel_eq_iterated] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨3, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  dsimp only; rw [triangleProb_equiDir k hk]
  let f : ℕ → ℕ → ℝ := fun i j ↦ sinTriRatio ((i : ℝ) / k) ((j : ℝ) / k)
  have hsum :
      (∑ i ∈ Finset.Icc 1 (k - 2), ∑ j ∈ Finset.Icc 1 (k - i - 1),
          unitSquareTriangleKernel ((i : ℝ) / k, (j : ℝ) / k)) =
        ∑ i ∈ Finset.Icc 1 (k - 2), (1 - (i : ℝ) / k) * ∑ j ∈ Finset.Icc 1 (k - i - 1), f i j := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hmem : 0 < (i : ℝ) / k ∧ 0 < (j : ℝ) / k ∧ (i : ℝ) / k + (j : ℝ) / k < 1 :=
      ⟨div_pos (by exact_mod_cast hi.1) hk_pos, div_pos (by exact_mod_cast hj.1) hk_pos,
       by rw [← add_div, div_lt_one hk_pos]; exact_mod_cast (by omega : i + j < k)⟩
    rw [unitSquareTriangleKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
      mul_div_assoc]; rfl
  have hcast :
      (∑ i ∈ Finset.Icc 1 (k - 2), (1 - (i : ℝ) / k) * ∑ j ∈ Finset.Icc 1 (k - i - 1), f i j) =
        (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 (k - 2), ((k - i : ℕ) : ℝ) *
          ∑ j ∈ Finset.Icc 1 (k - i - 1), f i j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi; rw [← mul_assoc, Nat.cast_sub (by omega : i ≤ k)]
    congr 1; field_simp [hk_pos.ne']
  have hf_eq : ∀ i j, f i j =
      (Real.sin ((i : ℝ) * Real.pi / (k : ℝ)) * Real.sin ((j : ℝ) * Real.pi / (k : ℝ)) *
        Real.sin (((i + j : ℕ) : ℝ) * Real.pi / (k : ℝ))) /
      (Real.sin ((i : ℝ) * Real.pi / (k : ℝ)) + Real.sin ((j : ℝ) * Real.pi / (k : ℝ)) +
        Real.sin (((i + j : ℕ) : ℝ) * Real.pi / (k : ℝ))) := fun i j ↦ by
    dsimp only [f, sinTriRatio]
    rw [show Real.pi * ((i : ℝ) / k) = (i : ℝ) * Real.pi / (k : ℝ) by ring,
      show Real.pi * ((j : ℝ) / k) = (j : ℝ) * Real.pi / (k : ℝ) by ring,
      show ((i : ℝ) / k + (j : ℝ) / k) * Real.pi = (((i + j : ℕ) : ℝ) * Real.pi / (k : ℝ)) by
        rw [Nat.cast_add]; ring]
  simp_rw [← hf_eq]; rw [hsum, hcast]; ring_nf; field_simp [hk_pos.ne']

/-- Corollary 3 (`Triangles_Final.tex:419-421`): as `k → ∞`, the triangle
probability `p_3(G_k)` for `k` equispaced directions converges to `p_3(G_unif)`. -/
theorem tendsto_triangleProb_equiDir :
    Tendsto (fun k : ℕ ↦ triangleProb (equiDirMeasure k)) atTop
      (𝓝 (triangleProb uniformDirectionalMeasure)) := by
  rw [triangleProb_uniform_eq_double_integral, isotropicDoubleIntegral_eq_unit_square_integral]
  exact tendsto_triangleProb_equiDir_integral

end Papers.arxiv_2209_14121
