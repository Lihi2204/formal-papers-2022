module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "The sharp refined
   Bohr-Rogosinski inequalities for certain classes of harmonic mappings", arXiv:2212.05710,
   https://arxiv.org/abs/2212.05710. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05710.Basic
public import Papers.arxiv_2212_05710.SeriesIdentities

import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Refined Bohr–Rogosinski Inequalities for the Class $\mathcal{P}^0_{\mathcal{H}}(\alpha)$

This module formalizes Section 2.1 (Lemmas 2.1–2.2 and Theorem 2.1) of Molla Basir Ahamed,
*The sharp refined Bohr-Rogosinski inequalities for certain classes of harmonic mappings*
(`arXiv:2212.05710`), concerning the close-to-convex harmonic class
$$\mathcal{P}^0_{\mathcal{H}}(\alpha) =
  \{f = h + \overline{g} \in \mathcal{H}_0 : \mathrm{Re}(h'(z) - \alpha) > |g'(z)|
  \text{ for } z \in \mathbb{D}\}$$
for $\alpha < 1$.

## Main declarations

- `IsCloseToConvexPAlpha`: membership predicate for $\mathcal{P}^0_{\mathcal{H}}(\alpha)$.
- `IsCloseToConvexPAlpha.norm_taylorCoeffZero_add_le`,
  `IsCloseToConvexPAlpha.abs_norm_taylorCoeffZero_sub_le`,
  `IsCloseToConvexPAlpha.norm_taylorCoeffZero_fst_le`: sharp coefficient estimates
  (Lemma 2.1 / `\label{lem-2.3}`).
- `IsCloseToConvexPAlpha.norm_harmonicMap_le`, `IsCloseToConvexPAlpha.norm_harmonicMap_ge`,
  `IsCloseToConvexPAlpha.boundaryDistAtZero_ge`: sharp growth estimates and boundary distance lower
  bound (Lemma 2.2 / `\label{lem-2.4}` and `\label{e-2.3}`).
- `phiPAlpha`, `bohrRadiusPAlpha`, `existsUnique_bohrRadiusPAlpha`,
  `refinedBohrRogosinskiSum_le_of_isCloseToConvexPAlpha`: sharp refined Bohr–Rogosinski
  inequality for $N \ge 5$ (Theorem 2.1 / `\label{th-2.6}`).
-/

@[expose] public section

namespace Papers.arxiv_2212_05710

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators Nat

/-! ### Helper Lemma on Unimodular Rotation of Complex Numbers -/

section UnimodularHelpers

/-- For any two complex numbers `a b : ℂ`, there exists a unimodular scalar `ε : ℂ` with
`‖ε‖ = 1` such that `‖a + ε * b‖ = ‖a‖ + ‖b‖`. -/
lemma exists_unit_norm_add_mul_eq (a b : ℂ) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ ‖a + ε * b‖ = ‖a‖ + ‖b‖ := by
  by_cases ha : a = 0
  · refine ⟨1, by simp, ?_⟩
    simp [ha]
  by_cases hb : b = 0
  · refine ⟨1, by simp, ?_⟩
    simp [hb]
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  let ε : ℂ := (a / (‖a‖ : ℂ)) * (starRingEnd ℂ b / (‖b‖ : ℂ))
  refine ⟨ε, ?_, ?_⟩
  · simp [ε, ha_pos.ne', hb_pos.ne']
  · have hbb : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsum : a + ε * b = a * (((1 + ‖b‖ / ‖a‖ : ℝ) : ℂ)) := by
      dsimp only [ε]
      calc a + (a / (‖a‖ : ℂ)) * (starRingEnd ℂ b / (‖b‖ : ℂ)) * b
          = a + (a / (‖a‖ : ℂ)) * ((starRingEnd ℂ b * b) / (‖b‖ : ℂ)) := by ring
        _ = a + (a / (‖a‖ : ℂ)) * (((‖b‖ ^ 2 : ℝ) : ℂ) / (‖b‖ : ℂ)) := by rw [hbb]
        _ = a * (((1 + ‖b‖ / ‖a‖ : ℝ) : ℂ)) := by
            push_cast
            field_simp [ofReal_ne_zero.mpr ha_pos.ne', ofReal_ne_zero.mpr hb_pos.ne']
    rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [ha_pos.ne']

/-- Summability of `k ↦ c / (k + N) * r ^ (k + N)` for `0 ≤ r < 1` and `1 ≤ N`. -/
lemma summable_const_div_add_mul_pow {N : ℕ} (hN : 1 ≤ N) (c : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ c / ((k : ℝ) + (N : ℝ)) * r ^ (k + N)) := by
  have hgeom : Summable (fun k : ℕ ↦ |c| * r ^ (k + N)) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (r ^ N)).mul_left |c| |>.congr
      fun k ↦ by ring
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  have hkN : (1 : ℝ) ≤ (k : ℝ) + (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (k : ℝ) + (N : ℝ)),
    abs_pow, abs_of_nonneg hr0]
  calc |c| / ((k : ℝ) + (N : ℝ)) * r ^ (k + N)
      ≤ |c| / 1 * r ^ (k + N) := by gcongr
    _ = |c| * r ^ (k + N) := by ring

end UnimodularHelpers

/-! ### Definition of $\mathcal{P}^0_{\mathcal{H}}(\alpha)$ and Carathéodory Reduction -/

section ClassPAlphaDef

/-- The harmonic close-to-convex class
$$\mathcal{P}^0_{\mathcal{H}}(\alpha) = \{f = h + \overline{g} \in \mathcal{H}_0 :
  \mathrm{Re}(h'(z) - \alpha) > |g'(z)| \text{ for all } z \in \mathbb{D}\}.$$ -/
def IsCloseToConvexPAlpha (α : ℝ) (h g : ℂ → ℂ) : Prop :=
  IsNormalizedHarmonicZero h g ∧
    ∀ z ∈ ball (0 : ℂ) 1, α < (deriv h z).re - ‖deriv g z‖

/-- Definitional characterization of `IsCloseToConvexPAlpha`. -/
@[simp, grind =]
theorem isCloseToConvexPAlpha_iff {α : ℝ} {h g : ℂ → ℂ} :
    IsCloseToConvexPAlpha α h g ↔
      IsNormalizedHarmonicZero h g ∧
        ∀ z ∈ ball (0 : ℂ) 1, α < (deriv h z).re - ‖deriv g z‖ := by rfl

/-- For `(h, g) ∈ 𝒫⁰_ℋ(α)` and any `ε : ℂ` with `‖ε‖ = 1`, the rotated derivative
`F(z) = h'(z) + ε g'(z) - α` belongs to `Complex.IsCaratheodoryOnDisc` with `F 0 = 1 - α`. -/
theorem IsCloseToConvexPAlpha.isCaratheodoryOnDisc_deriv_add_smul {α : ℝ} {h g : ℂ → ℂ}
    (hf : IsCloseToConvexPAlpha α h g) {ε : ℂ} (hε : ‖ε‖ = 1) :
    IsCaratheodoryOnDisc (fun z : ℂ ↦ deriv h z + ε * deriv g z - (α : ℂ)) := by
  rw [isCaratheodoryOnDisc_iff]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
      fun w hw ↦ hf.1.1.1.analyticAt (isOpen_ball.mem_nhds hw)
    have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
      fun w hw ↦ hf.1.1.2.1.analyticAt (isOpen_ball.mem_nhds hw)
    exact (hh_an.deriv.differentiableOn.add
      ((differentiableOn_const ε).mul hg_an.deriv.differentiableOn)).sub (differentiableOn_const _)
  · have hstrict := hf.2 z hz
    have hre : (deriv h z + ε * deriv g z - (α : ℂ)).re =
        (deriv h z).re + (ε * deriv g z).re - α := by simp
    have hbound : -‖deriv g z‖ ≤ (ε * deriv g z).re := by
      calc -‖deriv g z‖ = -‖ε * deriv g z‖ := by rw [norm_mul, hε, one_mul]
        _ ≤ (ε * deriv g z).re := neg_le_of_abs_le (Complex.abs_re_le_norm _)
    linarith

/-- Evaluation at `0` of the Carathéodory transform `z ↦ h'(z) + ε g'(z) - α` is `1 - α`. -/
theorem IsCloseToConvexPAlpha.deriv_add_smul_sub_zero {α : ℝ} {h g : ℂ → ℂ}
    (hf : IsCloseToConvexPAlpha α h g) (ε : ℂ) :
    deriv h 0 + ε * deriv g 0 - (α : ℂ) = ((1 - α : ℝ) : ℂ) := by
  rw [hf.1.1.2.2.2.1, hf.1.2]
  push_cast
  ring

/-- Any `α` admitting `(h, g) ∈ 𝒫⁰_ℋ(α)` automatically satisfies `α < 1`. -/
theorem IsCloseToConvexPAlpha.lt_one {α : ℝ} {h g : ℂ → ℂ}
    (hf : IsCloseToConvexPAlpha α h g) : α < 1 := by
  have h0 := hf.2 0 (mem_ball_self zero_lt_one)
  rw [hf.1.1.2.2.2.1, hf.1.2] at h0
  simpa using h0

end ClassPAlphaDef

/-! ### Sharp Coefficient Bounds (Lemma 2.1 / `\label{lem-2.3}`) -/

section CoefficientBoundsPAlpha

/-- **Lemma 2.1(i)**: For `f = h + \overline{g} ∈ 𝒫⁰_ℋ(α)` and
any `n ≥ 2`, `|a_n| + |b_n| ≤ 2(1 - α) / n`. -/
theorem IsCloseToConvexPAlpha.norm_taylorCoeffZero_add_le {α : ℝ} {h g : ℂ → ℂ}
    (hf : IsCloseToConvexPAlpha α h g) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖ ≤ 2 * (1 - α) / (n : ℝ) := by
  obtain ⟨ε, hε, hnorm_eq⟩ :=
    exists_unit_norm_add_mul_eq (taylorCoeffZero h n) (taylorCoeffZero g n)
  let F : ℂ → ℂ := fun z ↦ deriv h z + ε * deriv g z - (α : ℂ)
  have hF_car : IsCaratheodoryOnDisc F := hf.isCaratheodoryOnDisc_deriv_add_smul hε
  have hF0 : (F 0).re = 1 - α := by
    simp [F, hf.deriv_add_smul_sub_zero ε]
  have hm1 : 1 ≤ n - 1 := by omega
  have hcar_bound := hF_car.norm_iteratedDeriv_zero_div_factorial_le hm1
  rw [hF0] at hcar_bound
  have hcoeff_F : iteratedDeriv (n - 1) F 0 / ((n - 1).factorial : ℂ) =
      (n : ℂ) * (taylorCoeffZero h n + ε * taylorCoeffZero g n) := by
    have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
      fun w hw ↦ hf.1.1.1.analyticAt (isOpen_ball.mem_nhds hw)
    have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
      fun w hw ↦ hf.1.1.2.1.analyticAt (isOpen_ball.mem_nhds hw)
    have hdh_an : AnalyticAt ℂ (deriv h) 0 := hh_an.deriv 0 (mem_ball_self zero_lt_one)
    have hdg_an : AnalyticAt ℂ (fun z : ℂ ↦ ε * deriv g z) 0 :=
      analyticAt_const.mul (hg_an.deriv 0 (mem_ball_self zero_lt_one))
    have hc_an : AnalyticAt ℂ (fun _ : ℂ ↦ (α : ℂ)) 0 := analyticAt_const
    have h_it : iteratedDeriv (n - 1) F 0 =
        iteratedDeriv (n - 1) (deriv h) 0 + ε * iteratedDeriv (n - 1) (deriv g) 0 := by
      have hsub : iteratedDeriv (n - 1) F 0 =
          iteratedDeriv (n - 1) (fun z ↦ deriv h z + ε * deriv g z) 0 -
            iteratedDeriv (n - 1) (fun _ : ℂ ↦ (α : ℂ)) 0 :=
        iteratedDeriv_sub (hdh_an.add hdg_an).contDiffAt hc_an.contDiffAt
      have hadd : iteratedDeriv (n - 1) (fun z ↦ deriv h z + ε * deriv g z) 0 =
          iteratedDeriv (n - 1) (deriv h) 0 +
            iteratedDeriv (n - 1) (fun z ↦ ε * deriv g z) 0 :=
        iteratedDeriv_add hdh_an.contDiffAt hdg_an.contDiffAt
      have hmul : iteratedDeriv (n - 1) (fun z ↦ ε * deriv g z) 0 =
          ε * iteratedDeriv (n - 1) (deriv g) 0 :=
        iteratedDeriv_const_mul_field ε (deriv g)
      have hconst : iteratedDeriv (n - 1) (fun _ : ℂ ↦ (α : ℂ)) 0 = 0 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm1
        rw [show n - 1 = k + 1 by omega, iteratedDeriv_succ']
        simp
      rw [hsub, hadd, hmul, hconst, sub_zero]
    rw [h_it, add_div, ← taylorCoeffZero_def (deriv h) (n - 1), mul_div_assoc,
      ← taylorCoeffZero_def (deriv g) (n - 1), taylorCoeffZero_deriv, taylorCoeffZero_deriv]
    have hn_succ : n - 1 + 1 = n := by omega
    rw [hn_succ]
    ring
  rw [hcoeff_F, norm_mul, Complex.norm_natCast, hnorm_eq] at hcar_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [le_div_iff₀ hn_pos]
  linarith

/-- **Lemma 2.1(ii)**: For `f = h + \overline{g} ∈ 𝒫⁰_ℋ(α)`
and `n ≥ 2`, `||a_n| - |b_n|| ≤ 2(1 - α) / n`. -/
theorem IsCloseToConvexPAlpha.abs_norm_taylorCoeffZero_sub_le {α : ℝ} {h g : ℂ → ℂ}
    (hf : IsCloseToConvexPAlpha α h g) {n : ℕ} (hn : 2 ≤ n) :
    |‖taylorCoeffZero h n‖ - ‖taylorCoeffZero g n‖| ≤ 2 * (1 - α) / (n : ℝ) := by
  have h1 := hf.norm_taylorCoeffZero_add_le hn
  have h2 : |‖taylorCoeffZero h n‖ - ‖taylorCoeffZero g n‖| ≤
      ‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖ :=
    abs_sub_le_iff.mpr ⟨by linarith [norm_nonneg (taylorCoeffZero g n)],
      by linarith [norm_nonneg (taylorCoeffZero h n)]⟩
  exact h2.trans h1

/-- **Lemma 2.1(iii)**: For `f = h + \overline{g} ∈ 𝒫⁰_ℋ(α)`
and `n ≥ 2`, `|a_n| ≤ 2(1 - α) / n`. -/
theorem IsCloseToConvexPAlpha.norm_taylorCoeffZero_fst_le {α : ℝ} {h g : ℂ → ℂ}
    (hf : IsCloseToConvexPAlpha α h g) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero h n‖ ≤ 2 * (1 - α) / (n : ℝ) := by
  linarith [hf.norm_taylorCoeffZero_add_le hn, norm_nonneg (taylorCoeffZero g n)]

end CoefficientBoundsPAlpha

/-! ### Sharp Growth Estimates and Boundary Distance (Lemma 2.2 / `\label{lem-2.4}`) -/

section GrowthAndBoundaryDistPAlpha

/-- **Lemma 2.2 (upper bound)**: For `f = h + \overline{g} ∈ 𝒫⁰_ℋ(α)` and
`z ∈ Metric.ball (0 : ℂ) 1`,
`‖f(z)‖ ≤ ‖z‖ + ∑_{k=0}^∞ (2(1 - α) / (k + 2)) ‖z‖^{k+2}`. -/
theorem IsCloseToConvexPAlpha.norm_harmonicMap_le {α : ℝ} {h g : ℂ → ℂ}
    (hf : IsCloseToConvexPAlpha α h g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicMap h g z‖ ≤
      ‖z‖ + ∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + 2) * ‖z‖ ^ (k + 2) := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsh := hasSum_taylorCoeffZero_mul_pow hf.1.1.1 hz
  have hsg := hasSum_taylorCoeffZero_mul_pow hf.1.1.2.1 hz
  have hsh_tail := (hasSum_nat_add_iff' 2).mpr hsh
  have hsg_tail := (hasSum_nat_add_iff' 2).mpr hsg
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hf.1.taylorCoeffZero_fst_zero, hf.1.taylorCoeffZero_fst_one,
    hf.1.taylorCoeffZero_snd_zero, hf.1.taylorCoeffZero_snd_one,
    pow_zero, pow_one, mul_one, zero_mul, sub_zero] at hsh_tail hsg_tail
  have hsum_f : HasSum (fun k : ℕ ↦ taylorCoeffZero h (k + 2) * z ^ (k + 2) +
      starRingEnd ℂ (taylorCoeffZero g (k + 2) * z ^ (k + 2)))
      (harmonicMap h g z - z) := by
    have hsg_conj : HasSum (fun k : ℕ ↦ starRingEnd ℂ (taylorCoeffZero g (k + 2) * z ^ (k + 2)))
        (starRingEnd ℂ (g z)) :=
      (Complex.conjCLE.hasSum).mpr (by convert hsg_tail using 1; exact Complex.conj_conj (g z))
    convert hsh_tail.add hsg_conj using 1
    simp only [harmonicMap_apply]
    ring
  have hmaj : Summable (fun k : ℕ ↦ 2 * (1 - α) / ((k : ℝ) + 2) * ‖z‖ ^ (k + 2)) := by
    simpa [Nat.cast_ofNat] using summable_const_div_add_mul_pow (by omega : 1 ≤ 2)
      (2 * (1 - α)) hr0 hr1
  have hterm_le : ∀ k : ℕ, ‖taylorCoeffZero h (k + 2) * z ^ (k + 2) +
      starRingEnd ℂ (taylorCoeffZero g (k + 2) * z ^ (k + 2))‖ ≤
      2 * (1 - α) / ((k : ℝ) + 2) * ‖z‖ ^ (k + 2) := by
    intro k
    have hc := hf.norm_taylorCoeffZero_add_le (by omega : 2 ≤ k + 2)
    push_cast at hc
    calc ‖taylorCoeffZero h (k + 2) * z ^ (k + 2) +
            starRingEnd ℂ (taylorCoeffZero g (k + 2) * z ^ (k + 2))‖
        ≤ ‖taylorCoeffZero h (k + 2) * z ^ (k + 2)‖ +
            ‖starRingEnd ℂ (taylorCoeffZero g (k + 2) * z ^ (k + 2))‖ := norm_add_le _ _
      _ = (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * ‖z‖ ^ (k + 2) := by
            simp [norm_pow]; ring
      _ ≤ 2 * (1 - α) / ((k : ℝ) + 2) * ‖z‖ ^ (k + 2) := by gcongr
  have hnorm_sub : ‖harmonicMap h g z - z‖ ≤
      ∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + 2) * ‖z‖ ^ (k + 2) := by
    rw [← hsum_f.tsum_eq]
    exact norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le) |>.trans
      (Summable.tsum_le_tsum hterm_le
        (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le) hmaj)
  calc ‖harmonicMap h g z‖ = ‖z + (harmonicMap h g z - z)‖ := by ring_nf
    _ ≤ ‖z‖ + ‖harmonicMap h g z - z‖ := norm_add_le _ _
    _ ≤ ‖z‖ + ∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + 2) * ‖z‖ ^ (k + 2) := by linarith

/-- Closed-form lower growth bound for `f = h + \overline{g} ∈ 𝒫⁰_ℋ(α)` (`α < 1`):
`‖z‖ + 2(1 - α)(log(1 + ‖z‖) - ‖z‖) ≤ ‖f(z)‖` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsCloseToConvexPAlpha.radial_lower_le_norm_harmonicMap {α : ℝ} {h g : ℂ → ℂ}
    (hf : IsCloseToConvexPAlpha α h g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ + 2 * (1 - α) * (Real.log (1 + ‖z‖) - ‖z‖) ≤ ‖harmonicMap h g z‖ := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  let u : ℂ := starRingEnd ℂ z / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact div_self hr_pos.ne'
  let ε : ℂ := starRingEnd ℂ (u ^ 2)
  have hε_norm : ‖ε‖ = 1 := by simp [ε, norm_pow, hu_norm]
  have hF_car := hf.isCaratheodoryOnDisc_deriv_add_smul hε_norm
  have hF0 : (deriv h 0 + ε * deriv g 0 - (α : ℂ)).re = 1 - α := by
    simp [hf.deriv_add_smul_sub_zero ε]
  let f_rad : ℝ → ℝ := fun t ↦ (u * harmonicMap h g ((t : ℂ) * z)).re
  let g_rad : ℝ → ℝ := fun t ↦ r * t + 2 * (1 - α) * (Real.log (1 + r * t) - r * t)
  have hfrad_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt f_rad (r * (deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z)).re) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have htz_mem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2]
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    have hdh : HasDerivAt (fun s : ℝ ↦ h ((s : ℂ) * z)) (deriv h ((t : ℂ) * z) * z) t :=
      (((hf.1.1.1.differentiableAt (isOpen_ball.mem_nhds htz_mem)).hasDerivAt).scomp t
        hline).congr_deriv (mul_comm z _)
    have hdg : HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) * z)) (deriv g ((t : ℂ) * z) * z) t :=
      (((hf.1.1.2.1.differentiableAt (isOpen_ball.mem_nhds htz_mem)).hasDerivAt).scomp t
        hline).congr_deriv (mul_comm z _)
    have hdg_conj : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (g ((s : ℂ) * z)))
        (starRingEnd ℂ (deriv g ((t : ℂ) * z) * z)) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hdg
    have hprod := (hdh.add hdg_conj).const_mul u
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
    refine hre.congr_deriv ?_
    have huz : u * z = (r : ℂ) := by
      dsimp only [u]
      rw [div_mul_eq_mul_div, Complex.conj_mul']
      field_simp [ofReal_ne_zero.mpr hr_pos.ne']
      dsimp only [r]
    have hu_conj_z : u * starRingEnd ℂ z = (r : ℂ) * starRingEnd ℂ ε := by
      dsimp only [ε, u]
      rw [Complex.conj_conj]
      field_simp [ofReal_ne_zero.mpr hr_pos.ne']
    have hexpr : u * (deriv h ((t : ℂ) * z) * z + starRingEnd ℂ (deriv g ((t : ℂ) * z) * z)) =
        (r : ℂ) * deriv h ((t : ℂ) * z) +
          (r : ℂ) * starRingEnd ℂ (ε * deriv g ((t : ℂ) * z)) := by
      rw [map_mul, map_mul, mul_add]
      calc u * (deriv h ((t : ℂ) * z) * z) +
              u * (starRingEnd ℂ (deriv g ((t : ℂ) * z)) * starRingEnd ℂ z)
          = deriv h ((t : ℂ) * z) * (u * z) +
              starRingEnd ℂ (deriv g ((t : ℂ) * z)) * (u * starRingEnd ℂ z) := by ring
        _ = (r : ℂ) * deriv h ((t : ℂ) * z) +
              (r : ℂ) * (starRingEnd ℂ ε * starRingEnd ℂ (deriv g ((t : ℂ) * z))) := by
            rw [huz, hu_conj_z]; ring
    simp only [Complex.reCLM_apply, hexpr, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re]
    ring
  have hgrad_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt g_rad (r * (1 - 2 * (1 - α) * (t * r) / (1 + t * r))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1tr : 0 < 1 + r * t := by nlinarith [ht.1]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + r * s) r t := by
      simpa using (hasDerivAt_id t |>.const_mul r).const_add 1
    have hlog := (Real.hasDerivAt_log h1tr.ne').comp t hlin
    have htot := ((hasDerivAt_id t |>.const_mul r).add
      ((hlog.sub (hasDerivAt_id t |>.const_mul r)).const_mul (2 * (1 - α))))
    refine htot.congr_deriv ?_
    have h1tr' : 1 + t * r ≠ 0 := by linarith
    field_simp [h1tr.ne', h1tr']
    ring
  have hderiv_le : ∀ t ∈ Ioo (0 : ℝ) 1,
      r * (1 - 2 * (1 - α) * (t * r) / (1 + t * r)) ≤
        r * (deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z)).re := by
    intro t ht
    have htz_mem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2]
    have hnorm_tz : ‖(t : ℂ) * z‖ = t * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    have hhar := hF_car.re_zero_mul_one_sub_div_one_add_le_re htz_mem
    rw [hF0, hnorm_tz] at hhar
    have hF_re : (deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z) - (α : ℂ)).re =
        (deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z)).re - α := by simp
    rw [hF_re] at hhar
    have h1tr : 0 < 1 + t * r := by nlinarith [ht.1]
    have halg : 1 - 2 * (1 - α) * (t * r) / (1 + t * r) =
        α + (1 - α) * ((1 - t * r) / (1 + t * r)) := by
      field_simp [h1tr.ne']
      ring
    rw [halg]
    exact mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
  have hfrad_int : IntervalIntegrable
      (fun t : ℝ ↦ r * (deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z)).re)
      volume 0 1 := by
    have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
      fun w hw ↦ hf.1.1.1.analyticAt (isOpen_ball.mem_nhds hw)
    have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
      fun w hw ↦ hf.1.1.2.1.analyticAt (isOpen_ball.mem_nhds hw)
    have hcont : ContinuousOn
        (fun t : ℝ ↦ r * (deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z)).re) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      have hmaps : MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) (ball (0 : ℂ) 1) := by
        intro t ht
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        nlinarith [ht.2]
      refine Continuous.continuousOn continuous_const |>.mul
        (Complex.continuous_re.comp_continuousOn ?_)
      have h1 := hh_an.deriv.continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps
      have h2 := hg_an.deriv.continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps
      exact h1.add ((Continuous.continuousOn continuous_const).mul h2)
    exact hcont.intervalIntegrable
  have hgrad_int : IntervalIntegrable
      (fun t : ℝ ↦ r * (1 - 2 * (1 - α) * (t * r) / (1 + t * r))) volume 0 1 := by
    have hcont : ContinuousOn
        (fun t : ℝ ↦ r * (1 - 2 * (1 - α) * (t * r) / (1 + t * r))) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine Continuous.continuousOn continuous_const |>.mul
        (Continuous.continuousOn continuous_const |>.sub ?_)
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      have : 0 < 1 + t * r := by nlinarith [ht.1]
      exact this.ne'
    exact hcont.intervalIntegrable
  have hftc_f := intervalIntegral.integral_eq_sub_of_hasDerivAt hfrad_deriv hfrad_int
  have hftc_g := intervalIntegral.integral_eq_sub_of_hasDerivAt hgrad_deriv hgrad_int
  have hmono :=
    intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hgrad_int hfrad_int hderiv_le
  rw [hftc_f, hftc_g] at hmono
  have hf0 : f_rad 0 = 0 := by
    dsimp only [f_rad]
    rw [Complex.ofReal_zero, zero_mul, hf.1.harmonicMap_zero, mul_zero, Complex.zero_re]
  have hf1 : f_rad 1 = (u * harmonicMap h g z).re := by simp [f_rad]
  have hg0 : g_rad 0 = 0 := by simp [g_rad]
  have hg1 : g_rad 1 = r + 2 * (1 - α) * (Real.log (1 + r) - r) := by simp [g_rad]
  rw [hf0, hf1, hg0, hg1, sub_zero, sub_zero] at hmono
  calc r + 2 * (1 - α) * (Real.log (1 + r) - r)
      ≤ (u * harmonicMap h g z).re := hmono
    _ ≤ ‖u * harmonicMap h g z‖ := Complex.re_le_norm _
    _ = ‖harmonicMap h g z‖ := by rw [norm_mul, hu_norm, one_mul]

/-- **Lemma 2.2 (lower bound)**: For `f = h + \overline{g} ∈ 𝒫⁰_ℋ(α)` with
`α < 1` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖z‖ + ∑_{k=0}^∞ (2(1 - α)(-1)^{k+1} / (k + 2)) ‖z‖^{k+2} ≤ ‖f(z)‖`. -/
theorem IsCloseToConvexPAlpha.norm_harmonicMap_ge {α : ℝ} {h g : ℂ → ℂ}
    (hf : IsCloseToConvexPAlpha α h g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ + ∑' k : ℕ, 2 * (1 - α) * (-1 : ℝ) ^ (k + 1) * ‖z‖ ^ (k + 2) / ((k : ℝ) + 2) ≤
      ‖harmonicMap h g z‖ := by
  rw [tsum_radial_lower_PAlpha α (norm_nonneg z) (mem_ball_zero_iff.mp hz)]
  exact hf.radial_lower_le_norm_harmonicMap hz

/-- **Boundary distance lower bound**: For `f = h + \overline{g} ∈ 𝒫⁰_ℋ(α)` with
`α < 1`, `d(f(0), ∂f(𝔻)) ≥ 1 + 2(1 - α)(log 2 - 1)`. -/
theorem IsCloseToConvexPAlpha.boundaryDistAtZero_ge {α : ℝ} {h g : ℂ → ℂ}
    (hf : IsCloseToConvexPAlpha α h g) :
    1 + 2 * (1 - α) * (Real.log 2 - 1) ≤ boundaryDistAtZero (harmonicMap h g) := by
  refine ge_boundaryDistAtZero_of_harmonicMap_coeff_bound hf.1
    (fun _ hn ↦ hf.norm_taylorCoeffZero_add_le hn)
    (L_fn := fun r ↦ r + 2 * (1 - α) * (Real.log (1 + r) - r))
    (fun r hr z hz ↦ ?_) (tendsto_radial_lower_PAlpha α)
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr.2
  have hlow := hf.radial_lower_le_norm_harmonicMap hz_ball
  rwa [mem_sphere_zero_iff_norm.mp hz] at hlow

end GrowthAndBoundaryDistPAlpha

/-! ### Sharp Refined Bohr–Rogosinski Inequality for $\mathcal{P}^0_{\mathcal{H}}(\alpha)$
(Theorem 2.1 / `\label{th-2.6}`) -/

section MainTheoremPAlpha

/-- The radial majorant $F_\alpha(r) = r - 2(1 - \alpha)(r + \log(1 - r))$ in Theorem 2.1. -/
noncomputable def upperBoundPAlpha (α r : ℝ) : ℝ :=
  r - 2 * (1 - α) * (r + Real.log (1 - r))

/-- Definitional expansion of `upperBoundPAlpha`. -/
theorem upperBoundPAlpha_def (α r : ℝ) :
    upperBoundPAlpha α r = r - 2 * (1 - α) * (r + Real.log (1 - r)) := rfl

/-- Corrected finite-sum coefficient bound $G^N_{\alpha, t}(r)$ accounting for
$(|a_1| + |b_1|)^2 = 1$ at $n = 1$ for $f \in \mathcal{H}_0$. -/
noncomputable def correctedGAlpha (α : ℝ) (N t : ℕ) (r : ℝ) : ℝ :=
  if t = 0 then 0
  else (r ^ N / (1 - r)) * (1 + 4 * (1 - α) ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / (n : ℝ) ^ 2)

/-- Definitional expansion of `correctedGAlpha`. -/
theorem correctedGAlpha_def (α : ℝ) (N t : ℕ) (r : ℝ) :
    correctedGAlpha α N t r =
      if t = 0 then 0
      else (r ^ N / (1 - r)) * (1 + 4 * (1 - α) ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / (n : ℝ) ^ 2) :=
  rfl

/-- Dilogarithmic tail majorant $H_{\alpha, t}(r)$ in Theorem 2.1. -/
noncomputable def HAlpha (α : ℝ) (t : ℕ) (r : ℝ) : ℝ :=
  4 * (1 - α) ^ 2 * (1 + r / (1 - r)) *
    ((∑ n ∈ Finset.Icc 1 t, r ^ (2 * n) / (n : ℝ) ^ 2) - realDilog (r ^ 2))

/-- Definitional expansion of `HAlpha`. -/
theorem HAlpha_def (α : ℝ) (t : ℕ) (r : ℝ) :
    HAlpha α t r =
      4 * (1 - α) ^ 2 * (1 + r / (1 - r)) *
        ((∑ n ∈ Finset.Icc 1 t, r ^ (2 * n) / (n : ℝ) ^ 2) - realDilog (r ^ 2)) := rfl

/-- The determining function $\Phi^{N, m, \alpha}_{1, \mu, \lambda, t}(r)$ in Theorem 2.1, with
the corrected $n = 1$ summand in `correctedGAlpha`. -/
noncomputable def phiPAlpha (N m : ℕ) (α μ lam : ℝ) (t : ℕ) (r : ℝ) : ℝ :=
  (upperBoundPAlpha α r) ^ m
    - 2 * (1 - α) * (Real.log (1 - r) + ∑ n ∈ Finset.Icc 1 (N - 1), r ^ n / (n : ℝ))
    + μ * correctedGAlpha α N t r
    - lam * HAlpha α t r
    - (1 + 2 * (1 - α) * (Real.log 2 - 1))

/-- Definitional expansion of `phiPAlpha`. -/
theorem phiPAlpha_def (N m : ℕ) (α μ lam : ℝ) (t : ℕ) (r : ℝ) :
    phiPAlpha N m α μ lam t r =
      (upperBoundPAlpha α r) ^ m
        - 2 * (1 - α) * (Real.log (1 - r) + ∑ n ∈ Finset.Icc 1 (N - 1), r ^ n / (n : ℝ))
        + μ * correctedGAlpha α N t r
        - lam * HAlpha α t r
        - (1 + 2 * (1 - α) * (Real.log 2 - 1)) := rfl

/-- The unique root $R^{m, N, t}_{1, \mu, \lambda}(\alpha) \in (0, 1)$ of
$\Phi^{N, m, \alpha}_{1, \mu, \lambda, t}(r) = 0$. -/
noncomputable def bohrRadiusPAlpha (N m : ℕ) (α μ lam : ℝ) (t : ℕ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiPAlpha N m α μ lam t r = 0

/-- Positivity of the boundary-distance constant $1 + 2(1 - \alpha)(\log 2 - 1)$ for
$0 \le \alpha < 1$. -/
lemma one_add_two_mul_log_two_sub_one_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    0 < 1 + 2 * (1 - α) * (Real.log 2 - 1) := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ 2 := by
    linarith [Real.exp_one_lt_d9]
  have hlog4 : (1 : ℝ) < Real.log ((2 : ℝ) ^ 2) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  rw [Real.log_pow, Nat.cast_ofNat] at hlog4
  have hlog2_neg : Real.log 2 - 1 < 0 := by
    have : Real.log 2 < Real.log (Real.exp 1) :=
      Real.log_lt_log zero_lt_two (by linarith [Real.exp_one_gt_d9])
    rw [Real.log_exp] at this
    linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  nlinarith

/-- Series expansion of `upperBoundPAlpha α r` on `[0, 1)`. -/
lemma upperBoundPAlpha_eq_tsum {α r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    upperBoundPAlpha α r = r + ∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + 2) * r ^ (k + 2) := by
  unfold upperBoundPAlpha
  have ht := tsum_pow_div_nat_ge_two hr0 hr1
  have heq : (∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + 2) * r ^ (k + 2)) =
      (2 * (1 - α)) * ∑' k : ℕ, r ^ (k + 2) / ((k : ℝ) + 2) := by
    rw [← tsum_mul_left]; congr 1; ext k; ring
  rw [heq, ht]
  ring

/-- Series expansion of the tail `-2(1 - α)(log(1 - r) + ∑_{n=1}^{N-1} r^n / n)` on `[0, 1)`. -/
lemma tailPAlpha_eq_tsum {N : ℕ} (hN : 1 ≤ N) {α r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    -2 * (1 - α) * (Real.log (1 - r) + ∑ n ∈ Finset.Icc 1 (N - 1), r ^ n / (n : ℝ)) =
      ∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + (N : ℝ)) * r ^ (k + N) := by
  have ht := tsum_pow_div_nat_tail hN hr0 hr1
  have heq : (∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + (N : ℝ)) * r ^ (k + N)) =
      (2 * (1 - α)) * ∑' k : ℕ, r ^ (k + N) / ((k : ℝ) + (N : ℝ)) := by
    rw [← tsum_mul_left]; congr 1; ext k; ring
  rw [heq, ht]
  ring

/-- Closed-form series representation of `-HAlpha α t r` on `[0, 1)`. -/
lemma neg_HAlpha_eq_tsum {α r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    -HAlpha α t r =
      4 * (1 - α) ^ 2 * (1 + r / (1 - r)) *
        ∑' k : ℕ, r ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2 := by
  unfold HAlpha
  rw [tsum_pow_sq_div_nat_sq_tail t hr0 hr1.le]
  ring

/-- Pointwise domination `S^f_{μ, λ, m, N}(z, r) - d_0 ≤ phiPAlpha N m α μ lam t r` for
`f = h + \overline{g} ∈ 𝒫⁰_ℋ(α)` on `|z| = r ∈ [0, 1)` with `3 ≤ N`, `t = (N - 1) / 2`. -/
theorem IsCloseToConvexPAlpha.refinedBohrRogosinskiSum_sub_le_phiPAlpha
    {α μ lam : ℝ} (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m N : ℕ} (hN : 3 ≤ N) {h g : ℂ → ℂ} (hf : IsCloseToConvexPAlpha α h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    refinedBohrRogosinskiSum h g μ lam m N z r -
      (1 + 2 * (1 - α) * (Real.log 2 - 1)) ≤
        phiPAlpha N m α μ lam ((N - 1) / 2) r := by
  set t : ℕ := (N - 1) / 2
  have ht1 : 1 ≤ t := by omega
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr1
  have hfz_up : ‖harmonicMap h g z‖ ≤ upperBoundPAlpha α r := by
    have h1 := hf.norm_harmonicMap_le hz_ball
    rw [mem_sphere_zero_iff_norm.mp hz] at h1
    rwa [upperBoundPAlpha_eq_tsum hr0 hr1]
  have hfz_pow : ‖harmonicMap h g z‖ ^ m ≤ (upperBoundPAlpha α r) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) hfz_up m
  have hsh := summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf.1.1.1 hr0 hr1
  have hsg := summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf.1.1.2.1 hr0 hr1
  have htail1 :
      ∑' k : ℕ, (‖taylorCoeffZero h (k + N)‖ + ‖taylorCoeffZero g (k + N)‖) * r ^ (k + N) ≤
      -2 * (1 - α) * (Real.log (1 - r) + ∑ n ∈ Finset.Icc 1 (N - 1), r ^ n / (n : ℝ)) := by
    rw [tailPAlpha_eq_tsum (by omega : 1 ≤ N) hr0 hr1]
    have hs_lhs : Summable (fun k : ℕ ↦
        (‖taylorCoeffZero h (k + N)‖ + ‖taylorCoeffZero g (k + N)‖) * r ^ (k + N)) := by
      refine ((summable_nat_add_iff N).mpr (hsh.add hsg)).congr fun k ↦ ?_
      ring
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hs_lhs
      (summable_const_div_add_mul_pow (by omega : 1 ≤ N) (2 * (1 - α)) hr0 hr1)
    have hc := hf.norm_taylorCoeffZero_add_le (by omega : 2 ≤ k + N)
    push_cast at hc
    gcongr
  have hfin_sq : ∑ n ∈ Finset.Icc 1 t,
      (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2 ≤
      1 + 4 * (1 - α) ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / (n : ℝ) ^ 2 := by
    have hsplit := Finset.add_sum_erase (Finset.Icc 1 t)
      (fun n ↦ (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2)
      (Finset.mem_Icc.mpr ⟨le_rfl, ht1⟩)
    have herase : (Finset.Icc 1 t).erase 1 = Finset.Icc 2 t := by
      ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase] at hsplit
    have hn1 : (‖taylorCoeffZero h 1‖ + ‖taylorCoeffZero g 1‖) ^ 2 = 1 := by
      simp [hf.1.taylorCoeffZero_fst_one, hf.1.taylorCoeffZero_snd_one]
    have hrest : ∑ n ∈ Finset.Icc 2 t,
        (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2 ≤
        4 * (1 - α) ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / (n : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hc := hf.norm_taylorCoeffZero_add_le hn2
      calc (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2
          ≤ (2 * (1 - α) / (n : ℝ)) ^ 2 := by gcongr
        _ = 4 * (1 - α) ^ 2 * (1 / (n : ℝ) ^ 2) := by ring
    linarith
  have hmu_term :
      μ * (if t = 0 then (0 : ℝ) else 1) *
        (∑ n ∈ Finset.Icc 1 t, (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2) *
          (r ^ N / (1 - r)) ≤
      μ * correctedGAlpha α N t r := by
    have ht_ne : t ≠ 0 := by omega
    simp only [correctedGAlpha, ht_ne, ↓reduceIte, mul_one]
    have hrN_nonneg : 0 ≤ r ^ N / (1 - r) := div_nonneg (pow_nonneg hr0 N) (by linarith)
    calc μ * (∑ n ∈ Finset.Icc 1 t, (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2) *
            (r ^ N / (1 - r))
        = μ * ((r ^ N / (1 - r)) *
            ∑ n ∈ Finset.Icc 1 t, (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2) := by ring
      _ ≤ μ * ((r ^ N / (1 - r)) *
            (1 + 4 * (1 - α) ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / (n : ℝ) ^ 2)) := by
          gcongr
  have hlam_maj : Summable (fun k : ℕ ↦
      r ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2) := by
    have hs := (summable_nat_add_iff t).mpr (summable_pow_sq_div_nat_sq hr0 hr1.le)
    refine hs.congr fun k ↦ ?_
    push_cast
    ring_nf
  have hlam_sum : ∑' k : ℕ, (‖taylorCoeffZero h (k + t + 1)‖ +
        ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1)) ≤
      4 * (1 - α) ^ 2 * ∑' k : ℕ, r ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2 := by
    rw [← tsum_mul_left]
    have hs_lhs : Summable (fun k : ℕ ↦ (‖taylorCoeffZero h (k + t + 1)‖ +
        ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (hlam_maj.mul_left (4 * (1 - α) ^ 2))
      have hc := hf.norm_taylorCoeffZero_add_le (by omega : 2 ≤ k + t + 1)
      push_cast at hc
      calc (‖taylorCoeffZero h (k + t + 1)‖ + ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 *
              r ^ (2 * (k + t + 1))
          ≤ (2 * (1 - α) / ((k : ℝ) + (t : ℝ) + 1)) ^ 2 * r ^ (2 * (k + t + 1)) := by
            gcongr
        _ = 4 * (1 - α) ^ 2 * (r ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2) := by
            rw [div_pow]; ring
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hs_lhs (hlam_maj.mul_left (4 * (1 - α) ^ 2))
    have hc := hf.norm_taylorCoeffZero_add_le (by omega : 2 ≤ k + t + 1)
    push_cast at hc
    calc (‖taylorCoeffZero h (k + t + 1)‖ + ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 *
            r ^ (2 * (k + t + 1))
        ≤ (2 * (1 - α) / ((k : ℝ) + (t : ℝ) + 1)) ^ 2 * r ^ (2 * (k + t + 1)) := by
          gcongr
      _ = 4 * (1 - α) ^ 2 * (r ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2) := by
          rw [div_pow]; ring
  have hlam_term :
      lam * (1 + r / (1 - r)) *
        (∑' k : ℕ, (‖taylorCoeffZero h (k + t + 1)‖ +
          ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1))) ≤
      -lam * HAlpha α t r := by
    have hfac : 0 ≤ lam * (1 + r / (1 - r)) :=
      mul_nonneg hlam (add_nonneg zero_le_one (div_nonneg hr0 (by linarith)))
    have hneg := neg_HAlpha_eq_tsum (α := α) hr0 hr1 t
    calc lam * (1 + r / (1 - r)) *
            (∑' k : ℕ, (‖taylorCoeffZero h (k + t + 1)‖ +
              ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1)))
        ≤ lam * (1 + r / (1 - r)) *
            (4 * (1 - α) ^ 2 * ∑' k : ℕ, r ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hlam_sum hfac
      _ = lam * (-HAlpha α t r) := by rw [hneg]; ring
      _ = -lam * HAlpha α t r := by ring
  rw [refinedBohrRogosinskiSum_def, phiPAlpha]
  dsimp only
  linarith

/-- Continuity of `phiPAlpha N m α μ lam t` on `[0, 1)`. -/
lemma continuousOn_phiPAlpha (N m : ℕ) (α μ lam : ℝ) (t : ℕ) :
    ContinuousOn (phiPAlpha N m α μ lam t) (Ico 0 1) := by
  unfold phiPAlpha upperBoundPAlpha correctedGAlpha HAlpha
  have h1r : ∀ r ∈ Ico (0 : ℝ) 1, 1 - r ≠ 0 := fun r hr ↦ by linarith [hr.2]
  have hlog : ContinuousOn (fun r : ℝ ↦ Real.log (1 - r)) (Ico 0 1) :=
    Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
      fun r hr ↦ ne_of_gt (by linarith [hr.2])
  have hdilog : ContinuousOn (fun r : ℝ ↦ realDilog (r ^ 2)) (Ico 0 1) :=
    continuousOn_realDilog_Icc.comp (continuous_pow 2).continuousOn
      fun r hr ↦ ⟨by nlinarith [hr.1], by nlinarith [hr.1, hr.2]⟩
  have hF : ContinuousOn (fun r : ℝ ↦ r - 2 * (1 - α) * (r + Real.log (1 - r))) (Ico 0 1) :=
    continuousOn_id.sub (continuousOn_const.mul (continuousOn_id.add hlog))
  have hsum1 : ContinuousOn (fun r : ℝ ↦ ∑ n ∈ Finset.Icc 1 (N - 1), r ^ n / (n : ℝ)) (Ico 0 1) :=
    by fun_prop
  have hG : ContinuousOn
      (fun r : ℝ ↦ if t = 0 then (0 : ℝ)
        else (r ^ N / (1 - r)) * (1 + 4 * (1 - α) ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / (n : ℝ) ^ 2))
      (Ico 0 1) := by
    by_cases ht : t = 0
    · simp [ht, continuousOn_const]
    · simp only [ht, ↓reduceIte]
      exact ((continuous_pow N).continuousOn.div (continuous_const.sub continuous_id).continuousOn
        h1r).mul continuousOn_const
  have hsum2 : ContinuousOn (fun r : ℝ ↦ ∑ n ∈ Finset.Icc 1 t, r ^ (2 * n) / (n : ℝ) ^ 2)
      (Ico 0 1) := by fun_prop
  have hH : ContinuousOn
      (fun r : ℝ ↦ 4 * (1 - α) ^ 2 * (1 + r / (1 - r)) *
        ((∑ n ∈ Finset.Icc 1 t, r ^ (2 * n) / (n : ℝ) ^ 2) - realDilog (r ^ 2)))
      (Ico 0 1) :=
    (continuousOn_const.mul (continuousOn_const.add
      (continuousOn_id.div (continuous_const.sub continuous_id).continuousOn h1r))).mul
      (hsum2.sub hdilog)
  exact (((hF.pow m).sub (continuousOn_const.mul (hlog.add hsum1))).add
    (continuousOn_const.mul hG)).sub (continuousOn_const.mul hH) |>.sub continuousOn_const

/-- Strict monotonicity of `phiPAlpha N m α μ lam t` on `[0, 1)` for `α < 1`, `0 ≤ μ`, `0 ≤ lam`,
`1 ≤ m`, `1 ≤ N`. -/
lemma strictMonoOn_phiPAlpha {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {α μ lam : ℝ} (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (t : ℕ) :
    StrictMonoOn (phiPAlpha N m α μ lam t) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁0 : 0 ≤ r₁ := hr₁.1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hF_nonneg : 0 ≤ upperBoundPAlpha α r₁ := by
    rw [upperBoundPAlpha_eq_tsum hr₁0 hr₁.2]
    exact add_nonneg hr₁0 (tsum_nonneg fun _ ↦ by positivity)
  have hF_lt : upperBoundPAlpha α r₁ < upperBoundPAlpha α r₂ := by
    rw [upperBoundPAlpha_eq_tsum hr₁.1 hr₁.2, upperBoundPAlpha_eq_tsum hr₂.1 hr₂.2]
    have hts : ∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + 2) * r₁ ^ (k + 2) ≤
        ∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + 2) * r₂ ^ (k + 2) := by
      refine Summable.tsum_le_tsum (fun k ↦ by gcongr) ?_ ?_
      · simpa [Nat.cast_ofNat] using summable_const_div_add_mul_pow (by omega : 1 ≤ 2)
          (2 * (1 - α)) hr₁.1 hr₁.2
      · simpa [Nat.cast_ofNat] using summable_const_div_add_mul_pow (by omega : 1 ≤ 2)
          (2 * (1 - α)) hr₂.1 hr₂.2
    linarith
  have hFm_lt : (upperBoundPAlpha α r₁) ^ m < (upperBoundPAlpha α r₂) ^ m :=
    pow_lt_pow_left₀ hF_lt hF_nonneg (by omega : m ≠ 0)
  have htail_le :
      -2 * (1 - α) * (Real.log (1 - r₁) + ∑ n ∈ Finset.Icc 1 (N - 1), r₁ ^ n / (n : ℝ)) ≤
      -2 * (1 - α) * (Real.log (1 - r₂) + ∑ n ∈ Finset.Icc 1 (N - 1), r₂ ^ n / (n : ℝ)) := by
    rw [tailPAlpha_eq_tsum hN hr₁.1 hr₁.2, tailPAlpha_eq_tsum hN hr₂.1 hr₂.2]
    refine Summable.tsum_le_tsum (fun k ↦ by gcongr)
      (summable_const_div_add_mul_pow hN (2 * (1 - α)) hr₁.1 hr₁.2)
      (summable_const_div_add_mul_pow hN (2 * (1 - α)) hr₂.1 hr₂.2)
  have hG_le : μ * correctedGAlpha α N t r₁ ≤ μ * correctedGAlpha α N t r₂ := by
    refine mul_le_mul_of_nonneg_left ?_ hμ
    unfold correctedGAlpha
    split_ifs with ht
    · exact le_rfl
    · have hbr : 0 ≤ 1 + 4 * (1 - α) ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / (n : ℝ) ^ 2 :=
        add_nonneg zero_le_one
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
      have hrat : r₁ ^ N / (1 - r₁) ≤ r₂ ^ N / (1 - r₂) :=
        div_le_div₀ (pow_nonneg hr₂.1 N) (pow_le_pow_left₀ hr₁.1 hlt.le N)
          (by linarith [hr₂.2]) (by linarith)
      exact mul_le_mul_of_nonneg_right hrat hbr
  have hH_le : -lam * HAlpha α t r₁ ≤ -lam * HAlpha α t r₂ := by
    have heq1 : -lam * HAlpha α t r₁ = lam * (-HAlpha α t r₁) := by ring
    have heq2 : -lam * HAlpha α t r₂ = lam * (-HAlpha α t r₂) := by ring
    rw [heq1, heq2]
    refine mul_le_mul_of_nonneg_left ?_ hlam
    rw [neg_HAlpha_eq_tsum hr₁.1 hr₁.2 t, neg_HAlpha_eq_tsum hr₂.1 hr₂.2 t]
    have hfac1 : 0 ≤ 4 * (1 - α) ^ 2 * (1 + r₁ / (1 - r₁)) :=
      mul_nonneg (by positivity) (add_nonneg zero_le_one (div_nonneg hr₁.1 (by linarith [hr₁.2])))
    have hfac_le : 4 * (1 - α) ^ 2 * (1 + r₁ / (1 - r₁)) ≤
        4 * (1 - α) ^ 2 * (1 + r₂ / (1 - r₂)) := by
      have hdiv : r₁ / (1 - r₁) ≤ r₂ / (1 - r₂) :=
        div_le_div₀ hr₂.1 hlt.le (by linarith [hr₂.2]) (by linarith)
      gcongr
    have hs1 : Summable (fun k : ℕ ↦ r₁ ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2) := by
      have hs := (summable_nat_add_iff t).mpr (summable_pow_sq_div_nat_sq hr₁.1 hr₁.2.le)
      refine hs.congr fun k ↦ ?_
      push_cast; ring_nf
    have hs2 : Summable (fun k : ℕ ↦ r₂ ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2) := by
      have hs := (summable_nat_add_iff t).mpr (summable_pow_sq_div_nat_sq hr₂.1 hr₂.2.le)
      refine hs.congr fun k ↦ ?_
      push_cast; ring_nf
    have hsum_le :
        ∑' k : ℕ, r₁ ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2 ≤
        ∑' k : ℕ, r₂ ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2 := by
      refine Summable.tsum_le_tsum (fun k ↦ by gcongr) hs1 hs2
    exact mul_le_mul hfac_le hsum_le (tsum_nonneg fun _ ↦ by positivity)
      (hfac1.trans hfac_le)
  unfold phiPAlpha
  linarith

/-- Value of `phiPAlpha N m α μ lam t` at `r = 0` is strictly negative for `1 ≤ m`, `1 ≤ N`,
`0 ≤ α < 1`. -/
lemma phiPAlpha_zero_neg {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (t : ℕ) :
    phiPAlpha N m α μ lam t 0 < 0 := by
  have hm_ne : m ≠ 0 := by omega
  have hN_ne : N ≠ 0 := by omega
  have hpos := one_add_two_mul_log_two_sub_one_pos hα0 hα1
  have hs1 : ∑ n ∈ Finset.Icc 1 (N - 1), (0 : ℝ) ^ n / (n : ℝ) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have : n ≠ 0 := by linarith [(Finset.mem_Icc.mp hn).1]
      simp [this]
  have hs2 : ∑ n ∈ Finset.Icc 1 t, (0 : ℝ) ^ (2 * n) / (n : ℝ) ^ 2 = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have : n ≠ 0 := by linarith [(Finset.mem_Icc.mp hn).1]
      simp [this]
  simp [phiPAlpha, upperBoundPAlpha, correctedGAlpha, HAlpha, hm_ne, hN_ne, hs1, hs2]
  linarith

/-- Limit `phiPAlpha N m α μ lam t r → +∞` as `r → 1⁻` for `α < 1`, `0 ≤ μ`, `0 ≤ lam`. -/
lemma tendsto_phiPAlpha_atTop (N m : ℕ) {α μ lam : ℝ}
    (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (t : ℕ) :
    Tendsto (phiPAlpha N m α μ lam t) (nhdsWithin 1 (Iio 1)) atTop := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hlog_tend : Tendsto (fun r : ℝ ↦ Real.log (1 - r)) (nhdsWithin 1 (Iio 1)) atBot := by
    have hmap : Tendsto (fun r : ℝ ↦ 1 - r) (nhdsWithin 1 (Iio 1)) (nhdsWithin 0 (Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun r : ℝ ↦ 1 - r) 1 := by fun_prop
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        rw [mem_Iio] at hr
        rw [mem_Ioi]
        linarith
    exact Real.tendsto_log_nhdsGT_zero.comp hmap
  have hsum_tend : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.Icc 1 (N - 1), r ^ n / (n : ℝ))
      (nhdsWithin 1 (Iio 1)) (𝓝 (∑ n ∈ Finset.Icc 1 (N - 1), (1 : ℝ) ^ n / (n : ℝ))) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ ∑ n ∈ Finset.Icc 1 (N - 1), r ^ n / (n : ℝ)) 1 := by
      fun_prop
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htail_tend : Tendsto
      (fun r : ℝ ↦ -2 * (1 - α) * (Real.log (1 - r) + ∑ n ∈ Finset.Icc 1 (N - 1), r ^ n / (n : ℝ)))
      (nhdsWithin 1 (Iio 1)) atTop := by
    have hadd := hlog_tend.atBot_add hsum_tend
    have hmul := Filter.Tendsto.const_mul_atBot_of_neg (by linarith : -2 * (1 - α) < 0) hadd
    simpa [mul_add] using hmul
  have hdom : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      -2 * (1 - α) * (Real.log (1 - r) + ∑ n ∈ Finset.Icc 1 (N - 1), r ^ n / (n : ℝ)) -
        (1 + 2 * (1 - α) * (Real.log 2 - 1)) ≤
      phiPAlpha N m α μ lam t r := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hF_nonneg : 0 ≤ (upperBoundPAlpha α r) ^ m := by
      refine pow_nonneg ?_ m
      rw [upperBoundPAlpha_eq_tsum hr0 hr.2]
      exact add_nonneg hr0 (tsum_nonneg fun _ ↦ by positivity)
    have hG_nonneg : 0 ≤ μ * correctedGAlpha α N t r := by
      refine mul_nonneg hμ ?_
      unfold correctedGAlpha
      split_ifs
      · exact le_rfl
      · have hbr : 0 ≤ 1 + 4 * (1 - α) ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / (n : ℝ) ^ 2 :=
          add_nonneg zero_le_one
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
        exact mul_nonneg (div_nonneg (pow_nonneg hr0 N) (by linarith [hr.2])) hbr
    have hH_nonneg : 0 ≤ -lam * HAlpha α t r := by
      have heq : -lam * HAlpha α t r = lam * (-HAlpha α t r) := by ring
      rw [heq, neg_HAlpha_eq_tsum hr0 hr.2 t]
      exact mul_nonneg hlam (mul_nonneg (mul_nonneg (by positivity)
        (add_nonneg zero_le_one (div_nonneg hr0 (by linarith [hr.2]))))
        (tsum_nonneg fun _ ↦ by positivity))
    unfold phiPAlpha
    linarith
  exact tendsto_atTop_mono' _ hdom (htail_tend.atTop_add tendsto_const_nhds)

/-- Existence and uniqueness of `bohrRadiusPAlpha N m α μ lam t ∈ (0, 1)` for `1 ≤ N`, `1 ≤ m`,
`0 ≤ α < 1`, `0 ≤ μ`, `0 ≤ lam`. -/
theorem existsUnique_bohrRadiusPAlpha {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (t : ℕ) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiPAlpha N m α μ lam t R = 0 :=
  existsUnique_root_Ioo_of_strictMono
    (continuousOn_phiPAlpha N m α μ lam t)
    (strictMonoOn_phiPAlpha hN hm hα1 hμ hlam t)
    (phiPAlpha_zero_neg hN hm hα0 hα1 t)
    (tendsto_phiPAlpha_atTop N m hα1 hμ hlam t)

/-- Properties of `bohrRadiusPAlpha N m α μ lam t`: membership in `(0, 1)` and root equation. -/
theorem bohrRadiusPAlpha_spec {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (t : ℕ) :
    bohrRadiusPAlpha N m α μ lam t ∈ Ioo (0 : ℝ) 1 ∧
      phiPAlpha N m α μ lam t (bohrRadiusPAlpha N m α μ lam t) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusPAlpha hN hm hα0 hα1 hμ hlam t).exists

/-- **Theorem 2.1** (`\label{th-2.6}`, repaired target-domain distance and $n = 1$ summand):
For $f = h + \overline{g} \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$ with $0 \le \alpha < 1$,
$\mu, \lambda \ge 0$, $1 \le m$, and $5 \le N$, we have
$$S^f_{\mu, \lambda, m, N}(z, r) \le d(f(0), \partial f(\mathbb{D}))$$
for all $|z| = r \le R^{m, N, t}_{1, \mu, \lambda}(\alpha)$. -/
theorem refinedBohrRogosinskiSum_le_of_isCloseToConvexPAlpha
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 5 ≤ N) {h g : ℂ → ℂ} (hf : IsCloseToConvexPAlpha α h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPAlpha N m α μ lam ((N - 1) / 2)) :
    refinedBohrRogosinskiSum h g μ lam m N z r ≤ boundaryDistAtZero (harmonicMap h g) := by
  set t : ℕ := (N - 1) / 2
  obtain ⟨hR_Ioo, hR_eq⟩ := bohrRadiusPAlpha_spec (by omega : 1 ≤ N) hm hα0 hα1 hμ hlam t
  have hr1 : r < 1 := hrR.trans_lt hR_Ioo.2
  have hle0 := (nonpos_and_pos_of_strictMono_root
    (strictMonoOn_phiPAlpha (by omega : 1 ≤ N) hm hα1 hμ hlam t) hR_Ioo hR_eq).1 r ⟨hr0, hrR⟩
  have hdom := hf.refinedBohrRogosinskiSum_sub_le_phiPAlpha
    (m := m) hα1 hμ hlam (by omega : 3 ≤ N) hz hr0 hr1
  have hdist := hf.boundaryDistAtZero_ge
  linarith

end MainTheoremPAlpha

end Papers.arxiv_2212_05710
