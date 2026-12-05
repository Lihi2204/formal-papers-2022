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

public import Papers.arxiv_2212_05710.ClassPAlpha

import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Refined Bohr–Rogosinski Inequalities for the Class $\mathcal{W}^0_{\mathcal{H}}(\alpha)$

This module formalizes Section 2.3 (Lemmas 2.5–2.7 and Theorem 2.3) of Molla Basir Ahamed,
*The sharp refined Bohr-Rogosinski inequalities for certain classes of harmonic mappings*
(`arXiv:2212.05710`), concerning Chichra's analytic class $\mathcal{W}(\alpha)$ and the
Ghosh–Vasudevarao harmonic class
$$\mathcal{W}^0_{\mathcal{H}}(\alpha) =
  \{f = h + \overline{g} \in \mathcal{H}_0 :
    \mathrm{Re}(h'(z) + \alpha z h''(z)) > |g'(z) + \alpha z g''(z)|
    \text{ for } z \in \mathbb{D}\}$$
for $0 \le \alpha < 1$.

## Main declarations

- `IsClassWAnalytic`: membership predicate for Chichra's analytic class $\mathcal{W}(\alpha)$.
- `IsClassWAlpha`: membership predicate for $\mathcal{W}^0_{\mathcal{H}}(\alpha)$.
- `isClassWAlpha_iff_forall_unit_isClassWAnalytic`: **Lemma 2.5**.
- `IsClassWAlpha.norm_taylorCoeffZero_add_le`, `IsClassWAlpha.abs_norm_taylorCoeffZero_sub_le`,
  `IsClassWAlpha.norm_taylorCoeffZero_fst_le`: **Lemma 2.6**.
- `IsClassWAlpha.norm_harmonicMap_le`, `IsClassWAlpha.norm_harmonicMap_ge`:
  **Lemma 2.7**.
- `phiWAlpha`, `bohrRadiusWAlpha`, `existsUnique_bohrRadiusWAlpha`,
  `refinedBohrRogosinskiSum_le_of_isClassWAlpha`: **Theorem 2.3**.
-/

@[expose] public section

namespace Papers.arxiv_2212_05710

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators Nat

/-! ### Classes $\mathcal{W}(\alpha)$ and $\mathcal{W}^0_{\mathcal{H}}(\alpha)$
and Lemma 2.5 -/

section ClassWAlphaDef

/-- Chichra's analytic class $\mathcal{W}(\alpha)$ ($\alpha \ge 0$) of normalized analytic
functions $h$ on $\mathbb{D}$ satisfying $\mathrm{Re}(h'(z) + \alpha z h''(z)) > 0$
for all $z \in \mathbb{D}$. -/
def IsClassWAnalytic (α : ℝ) (h : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
    h 0 = 0 ∧
    deriv h 0 = 1 ∧
    ∀ z ∈ ball (0 : ℂ) 1, 0 < (deriv h z + (α : ℂ) * z * deriv (deriv h) z).re

/-- The Ghosh–Vasudevarao harmonic class $\mathcal{W}^0_{\mathcal{H}}(\alpha)$ of normalized
harmonic mappings $f = h + \overline{g} \in \mathcal{H}_0$ satisfying
$\mathrm{Re}(h'(z) + \alpha z h''(z)) > |g'(z) + \alpha z g''(z)|$
for all $z \in \mathbb{D}$. -/
def IsClassWAlpha (α : ℝ) (h g : ℂ → ℂ) : Prop :=
  IsNormalizedHarmonicZero h g ∧
    ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv g z + (α : ℂ) * z * deriv (deriv g) z‖ <
        (deriv h z + (α : ℂ) * z * deriv (deriv h) z).re

/-- **Lemma 2.5**: For any $\alpha \in \mathbb{R}$ and normalized harmonic
mapping $f = h + \overline{g} \in \mathcal{H}_0$, $f \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$
if and only if $F_\varepsilon = h + \varepsilon g \in \mathcal{W}(\alpha)$ for every
$\varepsilon \in \mathbb{C}$ with $|\varepsilon| = 1$. -/
theorem isClassWAlpha_iff_forall_unit_isClassWAnalytic {α : ℝ} {h g : ℂ → ℂ}
    (hf0 : IsNormalizedHarmonicZero h g) :
    IsClassWAlpha α h g ↔
      ∀ ε : ℂ, ‖ε‖ = 1 → IsClassWAnalytic α (fun z : ℂ ↦ h z + ε * g z) := by
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    fun w hw ↦ hf0.1.1.analyticAt (isOpen_ball.mem_nhds hw)
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    fun w hw ↦ hf0.1.2.1.analyticAt (isOpen_ball.mem_nhds hw)
  have hd_add : ∀ (ε : ℂ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      deriv (fun w : ℂ ↦ h w + ε * g w) z = deriv h z + ε * deriv g z := by
    intro ε z hz
    have hdh := (hh_an.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdg := (hg_an.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hdh.add (hdg.const_mul ε)).deriv
  have hdd_add : ∀ (ε : ℂ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      deriv (deriv (fun w : ℂ ↦ h w + ε * g w)) z =
        deriv (deriv h) z + ε * deriv (deriv g) z := by
    intro ε z hz
    have heq : EqOn (deriv (fun w : ℂ ↦ h w + ε * g w))
        (fun w : ℂ ↦ deriv h w + ε * deriv g w) (ball (0 : ℂ) 1) :=
      fun w hw ↦ hd_add ε hw
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq)]
    have hddh :=
      (hh_an.deriv.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hddg :=
      (hg_an.deriv.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hddh.add (hddg.const_mul ε)).deriv
  constructor
  · intro hf ε hε
    refine ⟨hf0.1.1.add ((differentiableOn_const ε).mul hf0.1.2.1), ?_, ?_, fun z hz ↦ ?_⟩
    · simp [hf0.1.2.2.1, hf0.1.2.2.2.2]
    · rw [hd_add ε (mem_ball_self zero_lt_one), hf0.1.2.2.2.1, hf0.2, mul_zero, add_zero]
    · rw [hd_add ε hz, hdd_add ε hz]
      have hstrict := hf.2 z hz
      have halg : deriv h z + ε * deriv g z +
          (α : ℂ) * z * (deriv (deriv h) z + ε * deriv (deriv g) z) =
          (deriv h z + (α : ℂ) * z * deriv (deriv h) z) +
            ε * (deriv g z + (α : ℂ) * z * deriv (deriv g) z) := by ring
      rw [halg, Complex.add_re]
      have hbound : -‖deriv g z + (α : ℂ) * z * deriv (deriv g) z‖ ≤
          (ε * (deriv g z + (α : ℂ) * z * deriv (deriv g) z)).re := by
        calc -‖deriv g z + (α : ℂ) * z * deriv (deriv g) z‖
            = -(‖ε‖ * ‖deriv g z + (α : ℂ) * z * deriv (deriv g) z‖) := by rw [hε, one_mul]
          _ = -‖ε * (deriv g z + (α : ℂ) * z * deriv (deriv g) z)‖ := by rw [← norm_mul]
          _ ≤ (ε * (deriv g z + (α : ℂ) * z * deriv (deriv g) z)).re :=
              neg_le_of_abs_le (Complex.abs_re_le_norm _)
      linarith
  · intro hall
    refine ⟨hf0, fun z hz ↦ ?_⟩
    set w : ℂ := deriv g z + (α : ℂ) * z * deriv (deriv g) z
    by_cases hw : w = 0
    · have h1 := (hall 1 norm_one).2.2.2 z hz
      rw [hd_add 1 hz, hdd_add 1 hz] at h1
      have hw0 : deriv g z + (α : ℂ) * z * deriv (deriv g) z = 0 := hw
      have halg : deriv h z + 1 * deriv g z +
          (α : ℂ) * z * (deriv (deriv h) z + 1 * deriv (deriv g) z) =
          (deriv h z + (α : ℂ) * z * deriv (deriv h) z) +
            (deriv g z + (α : ℂ) * z * deriv (deriv g) z) := by ring
      rw [halg, hw0, add_zero] at h1
      simpa [w, hw0] using h1
    · set ε : ℂ := -(starRingEnd ℂ w / (‖w‖ : ℂ))
      have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hε : ‖ε‖ = 1 := by
        dsimp only [ε]
        rw [norm_neg, norm_div, RCLike.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg hw_norm_pos.le, div_self hw_norm_pos.ne']
      have hεw : ε * w = -((‖w‖ : ℝ) : ℂ) := by
        dsimp only [ε]
        have hne : ((‖w‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw_norm_pos.ne'
        rw [neg_mul, div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hne]
      have h1 := (hall ε hε).2.2.2 z hz
      rw [hd_add ε hz, hdd_add ε hz] at h1
      have halg : deriv h z + ε * deriv g z +
          (α : ℂ) * z * (deriv (deriv h) z + ε * deriv (deriv g) z) =
          (deriv h z + (α : ℂ) * z * deriv (deriv h) z) + ε * w := by
        dsimp only [w]; ring
      rw [halg, hεw, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h1
      linarith

/-- For `(h, g) ∈ 𝒲⁰_ℋ(α)` and any `ε : ℂ` with `‖ε‖ = 1`, the function
`P(z) = (h + ε g)'(z) + α z (h + ε g)''(z)` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem IsClassWAlpha.isNormalizedCaratheodory_transform {α : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassWAlpha α h g) {ε : ℂ} (hε : ‖ε‖ = 1) :
    IsNormalizedCaratheodory
      (fun z : ℂ ↦
        (deriv h z + ε * deriv g z) +
          (α : ℂ) * z * (deriv (deriv h) z + ε * deriv (deriv g) z)) := by
  have hw := (isClassWAlpha_iff_forall_unit_isClassWAnalytic hf.1).mp hf ε hε
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    fun w hw' ↦ hf.1.1.1.analyticAt (isOpen_ball.mem_nhds hw')
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    fun w hw' ↦ hf.1.1.2.1.analyticAt (isOpen_ball.mem_nhds hw')
  have hd_add : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      deriv (fun w : ℂ ↦ h w + ε * g w) z = deriv h z + ε * deriv g z := by
    intro z hz
    have hdh := (hh_an.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdg := (hg_an.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hdh.add (hdg.const_mul ε)).deriv
  have hdd_add : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      deriv (deriv (fun w : ℂ ↦ h w + ε * g w)) z =
        deriv (deriv h) z + ε * deriv (deriv g) z := by
    intro z hz
    have heq : EqOn (deriv (fun w : ℂ ↦ h w + ε * g w))
        (fun w : ℂ ↦ deriv h w + ε * deriv g w) (ball (0 : ℂ) 1) :=
      fun w hw' ↦ hd_add hw'
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq)]
    have hddh :=
      (hh_an.deriv.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hddg :=
      (hg_an.deriv.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hddh.add (hddg.const_mul ε)).deriv
  refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr ⟨?_, fun z hz ↦ ?_⟩, ?_⟩
  · exact (hh_an.deriv.differentiableOn.add
        ((differentiableOn_const ε).mul hg_an.deriv.differentiableOn)).add
      (((differentiableOn_const (α : ℂ)).mul differentiableOn_id).mul
        (hh_an.deriv.deriv.differentiableOn.add
          ((differentiableOn_const ε).mul hg_an.deriv.deriv.differentiableOn)))
  · have hpos := hw.2.2.2 z hz
    rw [hd_add hz, hdd_add hz] at hpos
    exact hpos.le
  · simp [hf.1.1.2.2.2.1, hf.1.2]

end ClassWAlphaDef

/-! ### Sharp Coefficient Bounds (Lemma 2.6 / `\label{lem-2.6}`) -/

section CoefficientBoundsWAlpha

/-- Positivity of the weight denominator `α * n ^ 2 + (1 - α) * n` for `0 ≤ α` and `2 ≤ n`. -/
lemma wAlpha_denom_pos {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 2 ≤ n) :
    0 < α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfac : (1 : ℝ) ≤ α * ((n : ℝ) - 1) + 1 := by nlinarith
  have hid : α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ) =
      (n : ℝ) * (α * ((n : ℝ) - 1) + 1) := by ring
  rw [hid]
  exact mul_pos hn_pos (by linarith)

/-- Summability of `k ↦ c / (α * (k + N)^2 + (1 - α) * (k + N)) * r ^ (k + N)` for
`0 ≤ α`, `0 ≤ r < 1`, and `2 ≤ N`. -/
lemma summable_const_div_wAlpha_denom_mul_pow {α : ℝ} (hα : 0 ≤ α) {N : ℕ} (hN : 2 ≤ N)
    (c : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦
      c / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) * r ^ (k + N)) := by
  have hgeom : Summable (fun k : ℕ ↦ |c| * r ^ (k + N)) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (r ^ N)).mul_left |c| |>.congr
      fun k ↦ by ring
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkN : (2 : ℝ) ≤ (k : ℝ) + (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hprod : 0 ≤ α * ((k : ℝ) + (N : ℝ) - 1) := mul_nonneg hα (by linarith)
  have hid : α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ)) =
      ((k : ℝ) + (N : ℝ)) * (α * ((k : ℝ) + (N : ℝ) - 1) + 1) := by ring
  have hden1 : (1 : ℝ) ≤ α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ)) := by
    rw [hid]; nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) <
    α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))), abs_pow,
    abs_of_nonneg hr0]
  calc |c| / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) * r ^ (k + N)
      ≤ |c| / 1 * r ^ (k + N) := by gcongr
    _ = |c| * r ^ (k + N) := by ring

/-- **Lemma 2.6(i)**: For `f = h + \overline{g} ∈ 𝒲⁰_ℋ(α)` with
`α ≥ 0` and `n ≥ 2`, `|a_n| + |b_n| ≤ 2 / (α n^2 + (1 - α) n)`. -/
theorem IsClassWAlpha.norm_taylorCoeffZero_add_le {α : ℝ} (hα : 0 ≤ α) {h g : ℂ → ℂ}
    (hf : IsClassWAlpha α h g) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖ ≤
      2 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) := by
  obtain ⟨ε, hε, hnorm_eq⟩ :=
    exists_unit_norm_add_mul_eq (taylorCoeffZero h n) (taylorCoeffZero g n)
  let H1 : ℂ → ℂ := fun z ↦ deriv h z + ε * deriv g z
  let H2 : ℂ → ℂ := fun z ↦ deriv (deriv h) z + ε * deriv (deriv g) z
  let P : ℂ → ℂ := fun z ↦ H1 z + (α : ℂ) * z * H2 z
  have hP_car : IsNormalizedCaratheodory P := hf.isNormalizedCaratheodory_transform hε
  have hm1 : 1 ≤ n - 1 := by omega
  have hcar_bound := hP_car.norm_iteratedDeriv_zero_div_factorial_le hm1
  rw [← taylorCoeffZero_def] at hcar_bound
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    fun w hw ↦ hf.1.1.1.analyticAt (isOpen_ball.mem_nhds hw)
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    fun w hw ↦ hf.1.1.2.1.analyticAt (isOpen_ball.mem_nhds hw)
  have hH1_an : AnalyticAt ℂ H1 0 :=
    (hh_an.deriv 0 (mem_ball_self zero_lt_one)).add
      (analyticAt_const.mul (hg_an.deriv 0 (mem_ball_self zero_lt_one)))
  have hH2_an : AnalyticAt ℂ H2 0 :=
    (hh_an.deriv.deriv 0 (mem_ball_self zero_lt_one)).add
      (analyticAt_const.mul (hg_an.deriv.deriv 0 (mem_ball_self zero_lt_one)))
  have hH2_diff : DifferentiableOn ℂ H2 (ball (0 : ℂ) 1) :=
    hh_an.deriv.deriv.differentiableOn.add
      ((differentiableOn_const ε).mul hg_an.deriv.deriv.differentiableOn)
  have hP_coeff : taylorCoeffZero P (n - 1) =
      (((α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ) : ℝ) : ℂ)) *
        (taylorCoeffZero h n + ε * taylorCoeffZero g n) := by
    have hit_add : iteratedDeriv (n - 1) P 0 =
        iteratedDeriv (n - 1) H1 0 +
          iteratedDeriv (n - 1) (fun z : ℂ ↦ (α : ℂ) * z * H2 z) 0 := by
      have hadd := iteratedDeriv_add (n := n - 1) (x := (0 : ℂ))
        (f := H1) (g := fun z : ℂ ↦ (α : ℂ) * z * H2 z)
        hH1_an.contDiffAt ((analyticAt_const.mul analyticAt_id).mul hH2_an).contDiffAt
      exact hadd
    have htc_H1 : taylorCoeffZero H1 (n - 1) =
        (n : ℂ) * (taylorCoeffZero h n + ε * taylorCoeffZero g n) := by
      have hit_1 : iteratedDeriv (n - 1) H1 0 =
          iteratedDeriv (n - 1) (deriv h) 0 + ε * iteratedDeriv (n - 1) (deriv g) 0 := by
        have hadd1 := iteratedDeriv_add (n := n - 1) (x := (0 : ℂ))
          (f := deriv h) (g := fun z : ℂ ↦ ε * deriv g z)
          (hh_an.deriv 0 (mem_ball_self zero_lt_one)).contDiffAt
          (analyticAt_const.mul (hg_an.deriv 0 (mem_ball_self zero_lt_one))).contDiffAt
        change iteratedDeriv (n - 1) (deriv h + (fun z : ℂ ↦ ε * deriv g z)) 0 = _
        rw [hadd1, iteratedDeriv_const_mul_field ε (deriv g)]
      rw [taylorCoeffZero_def, hit_1, add_div, mul_div_assoc,
        ← taylorCoeffZero_def (deriv h), ← taylorCoeffZero_def (deriv g),
        taylorCoeffZero_deriv, taylorCoeffZero_deriv]
      have h1 : n - 1 + 1 = n := by omega
      rw [h1]; ring
    have htc_H2 : taylorCoeffZero (fun z : ℂ ↦ (α : ℂ) * z * H2 z) (n - 1) =
        (α : ℂ) * (n : ℂ) * ((n : ℂ) - 1) * (taylorCoeffZero h n + ε * taylorCoeffZero g n) := by
      have hit_2 : iteratedDeriv (n - 1) (fun z : ℂ ↦ (α : ℂ) * z * H2 z) 0 =
          (α : ℂ) * iteratedDeriv (n - 1) (fun z : ℂ ↦ z * H2 z) 0 := by
        have hrew : (fun z : ℂ ↦ (α : ℂ) * z * H2 z) =
            fun z : ℂ ↦ (α : ℂ) * (z * H2 z) := by ext z; ring
        rw [hrew, iteratedDeriv_const_mul_field (α : ℂ) (fun z : ℂ ↦ z * H2 z)]
      rw [taylorCoeffZero_def, hit_2, mul_div_assoc,
        ← taylorCoeffZero_def (fun z : ℂ ↦ z * H2 z) (n - 1)]
      have hn_eq : n - 1 = (n - 2) + 1 := by omega
      rw [hn_eq, taylorCoeffZero_id_mul_succ hH2_diff]
      have hit_H2 : iteratedDeriv (n - 2) H2 0 =
          iteratedDeriv (n - 2) (deriv (deriv h)) 0 +
            ε * iteratedDeriv (n - 2) (deriv (deriv g)) 0 := by
        have hadd2 := iteratedDeriv_add (n := n - 2) (x := (0 : ℂ))
          (f := deriv (deriv h)) (g := fun z : ℂ ↦ ε * deriv (deriv g) z)
          (hh_an.deriv.deriv 0 (mem_ball_self zero_lt_one)).contDiffAt
          (analyticAt_const.mul (hg_an.deriv.deriv 0 (mem_ball_self zero_lt_one))).contDiffAt
        change iteratedDeriv (n - 2)
          (deriv (deriv h) + (fun z : ℂ ↦ ε * deriv (deriv g) z)) 0 = _
        rw [hadd2, iteratedDeriv_const_mul_field ε (deriv (deriv g))]
      rw [taylorCoeffZero_def, hit_H2, add_div, mul_div_assoc,
        ← taylorCoeffZero_def (deriv (deriv h)), ← taylorCoeffZero_def (deriv (deriv g)),
        taylorCoeffZero_deriv, taylorCoeffZero_deriv, taylorCoeffZero_deriv, taylorCoeffZero_deriv]
      have h1 : n - 2 + 1 = n - 1 := by omega
      have h2 : n - 1 + 1 = n := by omega
      have hcast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
      rw [h1, h2, hcast]; ring
    rw [taylorCoeffZero_def, hit_add, add_div, ← taylorCoeffZero_def H1 (n - 1),
      ← taylorCoeffZero_def (fun z : ℂ ↦ (α : ℂ) * z * H2 z) (n - 1), htc_H1, htc_H2]
    push_cast
    ring
  have hden_pos := wAlpha_denom_pos hα hn
  rw [hP_coeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, hnorm_eq]
    at hcar_bound
  rw [le_div_iff₀ hden_pos]
  linarith

/-- **Lemma 2.6(ii)**: `||a_n| - |b_n|| ≤ 2 / (α n^2 + (1 - α) n)`
for `n ≥ 2`. -/
theorem IsClassWAlpha.abs_norm_taylorCoeffZero_sub_le {α : ℝ} (hα : 0 ≤ α) {h g : ℂ → ℂ}
    (hf : IsClassWAlpha α h g) {n : ℕ} (hn : 2 ≤ n) :
    |‖taylorCoeffZero h n‖ - ‖taylorCoeffZero g n‖| ≤
      2 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) := by
  have hsum := hf.norm_taylorCoeffZero_add_le hα hn
  have hnonneg_h : 0 ≤ ‖taylorCoeffZero h n‖ := norm_nonneg _
  have hnonneg_g : 0 ≤ ‖taylorCoeffZero g n‖ := norm_nonneg _
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 2.6(iii)**: `|a_n| ≤ 2 / (α n^2 + (1 - α) n)` for `n ≥ 2`. -/
theorem IsClassWAlpha.norm_taylorCoeffZero_fst_le {α : ℝ} (hα : 0 ≤ α) {h g : ℂ → ℂ}
    (hf : IsClassWAlpha α h g) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero h n‖ ≤ 2 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (hf.norm_taylorCoeffZero_add_le hα hn)

end CoefficientBoundsWAlpha

/-! ### Sharp Growth Estimates & Boundary Distance (Lemma 2.7 / `\label{lem-2.7}`) -/

section GrowthBoundsWAlpha

/-- Summability of `((k : ℝ) + 2) * q ^ (k + 1)` for `0 ≤ q < 1`. -/
lemma summable_nat_add_two_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 2) * q ^ (k + 1)) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · simp [summable_zero]
  · let δ : ℝ := (1 - q) / (2 * q)
    have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
    let s : ℝ := (1 + q) / 2
    have hs0 : 0 ≤ s := by dsimp only [s]; linarith
    have hs1 : s < 1 := by dsimp only [s]; linarith
    have hqs : q * (1 + δ) = s := by
      dsimp only [δ, s]; field_simp [hq_pos.ne']; ring
    have hgeom : Summable (fun k : ℕ ↦ ((1 + δ) / δ) * s ^ (k + 1)) :=
      ((summable_geometric_of_lt_one hs0 hs1).mul_left s).mul_left ((1 + δ) / δ) |>.congr
        fun k ↦ by ring
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
    have hbern : 1 + ((k + 1 : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (k + 1) :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (k + 1)
    have hbern_q : (1 + ((k + 1 : ℕ) : ℝ) * δ) * q ^ (k + 1) ≤ s ^ (k + 1) := by
      calc (1 + ((k + 1 : ℕ) : ℝ) * δ) * q ^ (k + 1)
          ≤ (1 + δ) ^ (k + 1) * q ^ (k + 1) := by gcongr
        _ = (q * (1 + δ)) ^ (k + 1) := by rw [mul_comm q, mul_pow]
        _ = s ^ (k + 1) := by rw [hqs]
    have hlin : ((k : ℝ) + 2) ≤ ((1 + δ) / δ) * (1 + ((k + 1 : ℕ) : ℝ) * δ) := by
      push_cast
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg δ]
    calc ((k : ℝ) + 2) * q ^ (k + 1)
        ≤ ((1 + δ) / δ) * (1 + ((k + 1 : ℕ) : ℝ) * δ) * q ^ (k + 1) := by gcongr
      _ = ((1 + δ) / δ) * ((1 + ((k + 1 : ℕ) : ℝ) * δ) * q ^ (k + 1)) := by ring
      _ ≤ ((1 + δ) / δ) * s ^ (k + 1) := by gcongr

/-- Term-by-term derivative of `t ↦ ∑' k, c k * (r * t) ^ (k + 2)` on `Icc 0 1` for
uniformly bounded `c` and `0 ≤ r < 1`. -/
lemma hasDerivAt_tsum_radial_pow_add_two {c : ℕ → ℝ} {C : ℝ} (hC : ∀ k : ℕ, |c k| ≤ C)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ ∑' k : ℕ, c k * (r * s) ^ (k + 2))
      (∑' k : ℕ, c k * ((k + 2 : ℝ) * r * (r * t) ^ (k + 1))) t := by
  have hC0 : 0 ≤ C := (abs_nonneg (c 0)).trans (hC 0)
  let q : ℝ := (r + 1) / 2
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hr_le_q : r ≤ q := by dsimp only [q]; linarith
  let R0 : ℝ := if r = 0 then 2 else q / r
  have hR0_gt1 : 1 < R0 := by
    dsimp only [R0]
    split_ifs with hr
    · norm_num
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      rw [one_lt_div hr_pos]
      dsimp only [q]
      linarith
  have ht_mem : t ∈ Metric.ball (0 : ℝ) R0 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hR0_gt1
  have hrR0_le : ∀ y ∈ Metric.ball (0 : ℝ) R0, |r * y| ≤ q := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rw [abs_mul, abs_of_nonneg hr0]
    dsimp only [R0] at hy
    split_ifs at hy with hr
    · subst hr; simp [hq0]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      calc r * |y| ≤ r * (q / r) := by gcongr
        _ = q := mul_div_cancel₀ q hr_pos.ne'
  let u : ℕ → ℝ := fun k ↦ C * r * (((k : ℝ) + 2) * q ^ (k + 1))
  have hu : Summable u := (summable_nat_add_two_mul_pow hq0 hq1).mul_left (C * r)
  have hg : ∀ (k : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R0 →
      HasDerivAt (fun s : ℝ ↦ c k * (r * s) ^ (k + 2))
        (c k * ((k + 2 : ℝ) * r * (r * y) ^ (k + 1))) y := by
    intro k y _
    have hlin : HasDerivAt (fun s : ℝ ↦ r * s) r y := by
      simpa using (hasDerivAt_id y).const_mul r
    have hpow := (hasDerivAt_pow (k + 2) (r * y)).comp y hlin
    refine (hpow.const_mul (c k)).congr_deriv ?_
    push_cast
    ring
  have hg' : ∀ (k : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R0 →
      ‖c k * ((k + 2 : ℝ) * r * (r * y) ^ (k + 1))‖ ≤ u k := by
    intro k y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2), abs_of_nonneg hr0, abs_pow]
    have hqy := hrR0_le y hy
    dsimp only [u]
    calc |c k| * (((k : ℝ) + 2) * r * |r * y| ^ (k + 1))
        ≤ C * (((k : ℝ) + 2) * r * q ^ (k + 1)) := by gcongr; exact hC k
      _ = C * r * (((k : ℝ) + 2) * q ^ (k + 1)) := by ring
  have hg0 : Summable (fun k : ℕ ↦ c k * (r * 0) ^ (k + 2)) := by
    simp [summable_zero]
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R0).isPreconnected hg hg'
    (Metric.mem_ball_self (zero_lt_one.trans hR0_gt1)) hg0 ht_mem

/-- Term-by-term derivative of `t ↦ ∑' k, c k * (r * t) ^ (k + 1)` on `Icc 0 1` for
uniformly bounded `c` and `0 ≤ r < 1`. -/
lemma hasDerivAt_tsum_radial_pow_add_one {c : ℕ → ℝ} {C : ℝ} (hC : ∀ k : ℕ, |c k| ≤ C)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ ∑' k : ℕ, c k * (r * s) ^ (k + 1))
      (∑' k : ℕ, c k * ((k + 1 : ℝ) * r * (r * t) ^ k)) t := by
  have hC0 : 0 ≤ C := (abs_nonneg (c 0)).trans (hC 0)
  let q : ℝ := (r + 1) / 2
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  let R0 : ℝ := if r = 0 then 2 else q / r
  have hR0_gt1 : 1 < R0 := by
    dsimp only [R0]
    split_ifs with hr
    · norm_num
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      rw [one_lt_div hr_pos]
      dsimp only [q]
      linarith
  have ht_mem : t ∈ Metric.ball (0 : ℝ) R0 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hR0_gt1
  have hrR0_le : ∀ y ∈ Metric.ball (0 : ℝ) R0, |r * y| ≤ q := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rw [abs_mul, abs_of_nonneg hr0]
    dsimp only [R0] at hy
    split_ifs at hy with hr
    · subst hr; simp [hq0]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      calc r * |y| ≤ r * (q / r) := by gcongr
        _ = q := mul_div_cancel₀ q hr_pos.ne'
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  let u : ℕ → ℝ := fun k ↦ (C * r / q) * (((k : ℝ) + 2) * q ^ (k + 1))
  have hu : Summable u := (summable_nat_add_two_mul_pow hq0 hq1).mul_left (C * r / q)
  have hg : ∀ (k : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R0 →
      HasDerivAt (fun s : ℝ ↦ c k * (r * s) ^ (k + 1))
        (c k * ((k + 1 : ℝ) * r * (r * y) ^ k)) y := by
    intro k y _
    have hlin : HasDerivAt (fun s : ℝ ↦ r * s) r y := by
      simpa using (hasDerivAt_id y).const_mul r
    have hpow := (hasDerivAt_pow (k + 1) (r * y)).comp y hlin
    refine (hpow.const_mul (c k)).congr_deriv ?_
    push_cast
    ring
  have hg' : ∀ (k : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R0 →
      ‖c k * ((k + 1 : ℝ) * r * (r * y) ^ k)‖ ≤ u k := by
    intro k y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_of_nonneg hr0, abs_pow]
    have hqy := hrR0_le y hy
    have hk12 : (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
    dsimp only [u]
    calc |c k| * (((k : ℝ) + 1) * r * |r * y| ^ k)
        ≤ C * (((k : ℝ) + 2) * r * q ^ k) := by gcongr; exact hC k
      _ = (C * r / q) * (((k : ℝ) + 2) * q ^ (k + 1)) := by
          rw [pow_succ']
          field_simp [hq_pos.ne']
  have hg0 : Summable (fun k : ℕ ↦ c k * (r * 0) ^ (k + 1)) := by
    simp [summable_zero]
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R0).isPreconnected hg hg'
    (Metric.mem_ball_self (zero_lt_one.trans hR0_gt1)) hg0 ht_mem

/-- **Lemma 2.7 (upper bound)**: For `f = h + \overline{g} ∈ 𝒲⁰_ℋ(α)`
with `α ≥ 0` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖f(z)‖ ≤ ‖z‖ + ∑_{k=0}^∞ (2 / (α (k + 2)^2 + (1 - α)(k + 2))) ‖z‖^{k+2}`. -/
theorem IsClassWAlpha.norm_harmonicMap_le {α : ℝ} (hα : 0 ≤ α) {h g : ℂ → ℂ}
    (hf : IsClassWAlpha α h g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicMap h g z‖ ≤
      ‖z‖ + ∑' k : ℕ, 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * ‖z‖ ^ (k + 2) := by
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
  have hmaj : Summable (fun k : ℕ ↦
      2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * ‖z‖ ^ (k + 2)) := by
    simpa using summable_const_div_wAlpha_denom_mul_pow hα (by omega : 2 ≤ 2) 2 hr0 hr1
  have hterm_le : ∀ k : ℕ, ‖taylorCoeffZero h (k + 2) * z ^ (k + 2) +
      starRingEnd ℂ (taylorCoeffZero g (k + 2) * z ^ (k + 2))‖ ≤
      2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * ‖z‖ ^ (k + 2) := by
    intro k
    have hc := hf.norm_taylorCoeffZero_add_le hα (by omega : 2 ≤ k + 2)
    push_cast at hc
    calc ‖taylorCoeffZero h (k + 2) * z ^ (k + 2) +
            starRingEnd ℂ (taylorCoeffZero g (k + 2) * z ^ (k + 2))‖
        ≤ ‖taylorCoeffZero h (k + 2) * z ^ (k + 2)‖ +
            ‖starRingEnd ℂ (taylorCoeffZero g (k + 2) * z ^ (k + 2))‖ := norm_add_le _ _
      _ = (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * ‖z‖ ^ (k + 2) := by
            simp [norm_pow]; ring
      _ ≤ 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * ‖z‖ ^ (k + 2) := by gcongr
  have hnorm_sub : ‖harmonicMap h g z - z‖ ≤
      ∑' k : ℕ, 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * ‖z‖ ^ (k + 2) := by
    rw [← hsum_f.tsum_eq]
    exact norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le) |>.trans
      (Summable.tsum_le_tsum hterm_le
        (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le) hmaj)
  calc ‖harmonicMap h g z‖ = ‖z + (harmonicMap h g z - z)‖ := by ring_nf
    _ ≤ ‖z‖ + ‖harmonicMap h g z - z‖ := norm_add_le _ _
    _ ≤ ‖z‖ + ∑' k : ℕ, 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * ‖z‖ ^ (k + 2) := by
        linarith

/-- Radial lower bound for `f = h + \overline{g} ∈ 𝒲⁰_ℋ(α)` (`0 ≤ α < 1`):
for `z ∈ Metric.ball (0 : ℂ) 1` with `r = ‖z‖`,
`r + ∑_{k=0}^∞ (2 (-1)^{k+1} / (α (k + 2)^2 + (1 - α)(k + 2))) r^{k+2} ≤ ‖f(z)‖`. -/
theorem IsClassWAlpha.radial_lower_le_norm_harmonicMap {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {h g : ℂ → ℂ} (hf : IsClassWAlpha α h g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ + ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + 1) /
      (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * ‖z‖ ^ (k + 2) ≤
      ‖harmonicMap h g z‖ := by
  by_cases hz0 : z = 0
  · subst hz0
    simp
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  set u : ℂ := starRingEnd ℂ z / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      div_self hr_pos.ne']
  set ε : ℂ := starRingEnd ℂ (u ^ 2)
  have hε_norm : ‖ε‖ = 1 := by
    dsimp only [ε]
    rw [RCLike.norm_conj, norm_pow, hu_norm, one_pow]
  have hP_car := hf.isNormalizedCaratheodory_transform hε_norm
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    fun w hw ↦ hf.1.1.1.analyticAt (isOpen_ball.mem_nhds hw)
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    fun w hw ↦ hf.1.1.2.1.analyticAt (isOpen_ball.mem_nhds hw)
  let psi : ℝ → ℝ := fun t ↦ (deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z)).re
  have hpsi_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt psi
        (z * deriv (deriv h) ((t : ℂ) * z) + ε * (z * deriv (deriv g) ((t : ℂ) * z))).re t := by
    intro t ht
    have htz_mem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2]
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    have hdh : HasDerivAt (fun s : ℝ ↦ deriv h ((s : ℂ) * z))
        (z * deriv (deriv h) ((t : ℂ) * z)) t :=
      (((hh_an.deriv.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds htz_mem)).hasDerivAt).scomp (g₁ := deriv h) t hline).congr_deriv
        (smul_eq_mul z _)
    have hdg : HasDerivAt (fun s : ℝ ↦ deriv g ((s : ℂ) * z))
        (z * deriv (deriv g) ((t : ℂ) * z)) t :=
      (((hg_an.deriv.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds htz_mem)).hasDerivAt).scomp (g₁ := deriv g) t hline).congr_deriv
        (smul_eq_mul z _)
    have hsum := hdh.add (hdg.const_mul ε)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hsum
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply]
  let c1 : ℕ → ℝ := fun k ↦ 2 * (-1 : ℝ) ^ (k + 1) / (α * ((k : ℝ) + 2) + (1 - α))
  have hc1_bound : ∀ k : ℕ, |c1 k| ≤ 2 := by
    intro k
    dsimp only [c1]
    have hden : (1 : ℝ) ≤ α * ((k : ℝ) + 2) + (1 - α) := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_neg, abs_one,
      one_pow, mul_one, abs_of_pos (by linarith)]
    exact div_le_self (by norm_num) hden
  let psi_star : ℝ → ℝ := fun t ↦ 1 + ∑' k : ℕ, c1 k * (r * t) ^ (k + 1)
  have hpsistar_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt psi_star (∑' k : ℕ, c1 k * ((k + 1 : ℝ) * r * (r * t) ^ k)) t := by
    intro t ht
    change HasDerivAt (fun s : ℝ ↦ 1 + ∑' k : ℕ, c1 k * (r * s) ^ (k + 1))
      (∑' k : ℕ, c1 k * ((k + 1 : ℝ) * r * (r * t) ^ k)) t
    exact ((hasDerivAt_const t (1 : ℝ)).add
      (hasDerivAt_tsum_radial_pow_add_one hc1_bound hr_pos.le hr1 ht)).congr_deriv (zero_add _)
  have hpsistar_ode : ∀ t ∈ Ioo (0 : ℝ) 1,
      psi_star t + α * t * (∑' k : ℕ, c1 k * ((k + 1 : ℝ) * r * (r * t) ^ k)) =
        (1 - t * r) / (1 + t * r) := by
    intro t ht
    have hrt_pos : 0 < r * t := mul_pos hr_pos ht.1
    have hrt_lt1 : r * t < 1 := by nlinarith [ht.2]
    have hgeom_sum : Summable (fun k : ℕ ↦ 2 * (-1 : ℝ) ^ (k + 1) * (r * t) ^ (k + 1)) := by
      refine ((summable_geometric_of_lt_one hrt_pos.le hrt_lt1).mul_left (r * t)).mul_left 2
        |>.of_norm_bounded_eventually ?_
      refine Filter.Eventually.of_forall fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
        abs_neg, abs_one, one_pow, mul_one, abs_pow, abs_of_nonneg hrt_pos.le]
      ring_nf; exact le_rfl
    have hterm_eq : ∀ k : ℕ,
        c1 k * (r * t) ^ (k + 1) + α * t * (c1 k * ((k + 1 : ℝ) * r * (r * t) ^ k)) =
          2 * (-1 : ℝ) ^ (k + 1) * (r * t) ^ (k + 1) := by
      intro k
      dsimp only [c1]
      have hden_pos : 0 < α * ((k : ℝ) + 2) + (1 - α) := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have hlin : α * ((k : ℝ) + 2) + (1 - α) = 1 + α * ((k : ℝ) + 1) := by ring
      rw [pow_succ' (r * t) k]
      field_simp [hden_pos.ne']
      rw [hlin]
      ring
    have hs1 : Summable (fun k : ℕ ↦ c1 k * (r * t) ^ (k + 1)) := by
      refine Summable.of_norm_bounded (g := fun k ↦ 2 * (r * t) ^ (k + 1))
        (((summable_geometric_of_lt_one hrt_pos.le hrt_lt1).mul_left (r * t)).mul_left 2
          |>.congr fun k ↦ by ring) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hrt_pos.le]
      exact mul_le_mul_of_nonneg_right (hc1_bound k) (pow_nonneg hrt_pos.le _)
    have hs2 : Summable (fun k : ℕ ↦ α * t * (c1 k * ((k + 1 : ℝ) * r * (r * t) ^ k))) := by
      refine ((summable_nat_add_two_mul_pow hrt_pos.le hrt_lt1).mul_left
        (α * t * 2 * r / (r * t))).of_norm_bounded_eventually ?_
      refine Filter.Eventually.of_forall fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hα0,
        abs_of_nonneg ht.1.le, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
        abs_of_nonneg hr_pos.le, abs_pow, abs_of_nonneg hrt_pos.le]
      have hk12 : (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      have hc1k : |c1 k| ≤ 2 := hc1_bound k
      have hαt : 0 ≤ α * t := mul_nonneg hα0 ht.1.le
      calc α * t * (|c1 k| * (((k : ℝ) + 1) * r * (r * t) ^ k))
          ≤ α * t * (2 * (((k : ℝ) + 2) * r * (r * t) ^ k)) := by gcongr
        _ = (α * t * 2 * r / (r * t)) * (((k : ℝ) + 2) * (r * t) ^ (k + 1)) := by
            rw [pow_succ' (r * t) k]
            field_simp [hrt_pos.ne']
    have hsum_all : (∑' k : ℕ, c1 k * (r * t) ^ (k + 1)) +
        (∑' k : ℕ, α * t * (c1 k * ((k + 1 : ℝ) * r * (r * t) ^ k))) =
        ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + 1) * (r * t) ^ (k + 1) := by
      rw [← hs1.tsum_add hs2]
      exact tsum_congr hterm_eq
    have hgeom_val : ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + 1) * (r * t) ^ (k + 1) =
        -2 * (r * t) / (1 + r * t) := by
      have hneg_norm : ‖-(r * t)‖ < 1 := by
        rw [norm_neg, Real.norm_of_nonneg hrt_pos.le]; exact hrt_lt1
      have hrew : (fun k : ℕ ↦ 2 * (-1 : ℝ) ^ (k + 1) * (r * t) ^ (k + 1)) =
          fun k : ℕ ↦ (-2 * (r * t)) * (-(r * t)) ^ k := by
        ext k
        rw [pow_succ' (-1 : ℝ) k, pow_succ' (r * t) k, show -(r * t) = (-1 : ℝ) * (r * t) by ring,
          mul_pow]
        ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hneg_norm]
      have h1rt : 1 + r * t ≠ 0 := by linarith
      field_simp [h1rt]
      ring
    dsimp only [psi_star]
    rw [← tsum_mul_left, add_assoc, hsum_all, hgeom_val]
    have h1tr : 1 + t * r ≠ 0 := by nlinarith [ht.1]
    have h1rt : 1 + r * t ≠ 0 := by linarith
    field_simp [h1tr, h1rt]
    ring
  have hdiff_ge : ∀ t ∈ Ioo (0 : ℝ) 1, psi_star t ≤ psi t := by
    let d : ℝ → ℝ := fun t ↦ psi t - psi_star t
    have hd_cont : ContinuousOn d (Icc 0 1) :=
      ContinuousOn.sub
        (fun t ht ↦ (hpsi_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hpsistar_deriv t ht).continuousAt.continuousWithinAt)
    have hd0 : d 0 = 0 := by
      simp [d, psi, psi_star, hf.1.1.2.2.2.1, hf.1.2]
    have hd_ineq : ∀ t ∈ Ioo (0 : ℝ) 1,
        0 ≤ d t + α * t * ((z * deriv (deriv h) ((t : ℂ) * z) +
          ε * (z * deriv (deriv g) ((t : ℂ) * z))).re -
          ∑' k : ℕ, c1 k * ((k + 1 : ℝ) * r * (r * t) ^ k)) := by
      intro t ht
      have htz_mem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        nlinarith [ht.2]
      have hnorm_tz : ‖(t : ℂ) * z‖ = t * r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      have hP_iff := isNormalizedCaratheodory_iff.mp hP_car
      have hhar := hP_iff.1.re_zero_mul_one_sub_div_one_add_le_re htz_mem
      rw [hP_iff.2, Complex.one_re, one_mul, hnorm_tz] at hhar
      have hre_eq : ((deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z)) +
          (α : ℂ) * ((t : ℂ) * z) *
            (deriv (deriv h) ((t : ℂ) * z) + ε * deriv (deriv g) ((t : ℂ) * z))).re =
          psi t + α * t * (z * deriv (deriv h) ((t : ℂ) * z) +
            ε * (z * deriv (deriv g) ((t : ℂ) * z))).re := by
        have halg : (deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z)) +
            (α : ℂ) * ((t : ℂ) * z) *
              (deriv (deriv h) ((t : ℂ) * z) + ε * deriv (deriv g) ((t : ℂ) * z)) =
            (deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z)) +
              ((α * t : ℝ) : ℂ) * (z * deriv (deriv h) ((t : ℂ) * z) +
                ε * (z * deriv (deriv g) ((t : ℂ) * z))) := by
          push_cast; ring
        rw [halg]
        simp [psi]
      rw [hre_eq] at hhar
      have hode := hpsistar_ode t ht
      dsimp only [d]
      linarith
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · intro t ht
      have h1 := hd_ineq t ht
      simp only [zero_mul, add_zero] at h1
      dsimp only [d] at h1
      linarith
    · intro t ht
      set p : ℝ := 1 / α
      have hp_pos : 0 < p := one_div_pos.mpr hα_pos
      let w : ℝ → ℝ := fun s ↦ s ^ p * d s
      have hw_cont : ContinuousOn w (Icc 0 1) :=
        ((Real.continuous_rpow_const hp_pos.le).continuousOn).mul hd_cont
      have hw_deriv : ∀ s ∈ Ioo (0 : ℝ) 1,
          HasDerivAt w
            (p * s ^ (p - 1) * (d s + α * s * ((z * deriv (deriv h) ((s : ℂ) * z) +
              ε * (z * deriv (deriv g) ((s : ℂ) * z))).re -
              ∑' k : ℕ, c1 k * ((k + 1 : ℝ) * r * (r * s) ^ k)))) s := by
        intro s hs
        have hd_s : HasDerivAt d
            ((z * deriv (deriv h) ((s : ℂ) * z) +
              ε * (z * deriv (deriv g) ((s : ℂ) * z))).re -
              ∑' k : ℕ, c1 k * ((k + 1 : ℝ) * r * (r * s) ^ k)) s :=
          (hpsi_deriv s ⟨hs.1.le, hs.2.le⟩).sub (hpsistar_deriv s ⟨hs.1.le, hs.2.le⟩)
        have hrp := Real.hasDerivAt_rpow_const (Or.inl hs.1.ne') (p := p)
        refine (hrp.mul hd_s).congr_deriv ?_
        have hsp : s ^ p = s ^ (p - 1) * s := by
          rw [← Real.rpow_add_one hs.1.ne', sub_add_cancel]
        have hpα : p * α = 1 := one_div_mul_cancel hα_pos.ne'
        rw [hsp]
        calc p * s ^ (p - 1) * d s + s ^ (p - 1) * s *
                ((z * deriv (deriv h) ((s : ℂ) * z) +
                  ε * (z * deriv (deriv g) ((s : ℂ) * z))).re -
                  ∑' k : ℕ, c1 k * ((k + 1 : ℝ) * r * (r * s) ^ k))
            = p * s ^ (p - 1) * d s + (p * α) * s ^ (p - 1) * s *
                ((z * deriv (deriv h) ((s : ℂ) * z) +
                  ε * (z * deriv (deriv g) ((s : ℂ) * z))).re -
                  ∑' k : ℕ, c1 k * ((k + 1 : ℝ) * r * (r * s) ^ k)) := by
              rw [hpα, one_mul]
          _ = p * s ^ (p - 1) * (d s + α * s * ((z * deriv (deriv h) ((s : ℂ) * z) +
                ε * (z * deriv (deriv g) ((s : ℂ) * z))).re -
                ∑' k : ℕ, c1 k * ((k + 1 : ℝ) * r * (r * s) ^ k))) := by ring
      have hw_mono : MonotoneOn w (Icc (0 : ℝ) 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hw_cont
          (fun s hs ↦ (hw_deriv s
            (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ ?_)
        rw [interior_Icc] at hs
        rw [(hw_deriv s hs).deriv]
        exact mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg hs.1.le _)) (hd_ineq s hs)
      have hw0 : w 0 = 0 := by simp [w, hd0]
      have hwt := hw_mono ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
      rw [hw0] at hwt
      dsimp only [w] at hwt
      have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht.1 p
      have hdt : 0 ≤ d t := nonneg_of_mul_nonneg_right hwt htp_pos
      dsimp only [d] at hdt
      linarith
  let f_rad : ℝ → ℝ := fun t ↦ (u * harmonicMap h g ((t : ℂ) * z)).re
  let c2 : ℕ → ℝ := fun k ↦
    2 * (-1 : ℝ) ^ (k + 1) / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2))
  have hc2_bound : ∀ k : ℕ, |c2 k| ≤ 2 := by
    intro k
    dsimp only [c2]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hprod : 0 ≤ α * ((k : ℝ) + 1) := mul_nonneg hα0 (by linarith)
    have hden : (1 : ℝ) ≤ α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2) := by
      have hid : α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2) =
          ((k : ℝ) + 2) * (α * ((k : ℝ) + 1) + 1) := by ring
      rw [hid]; nlinarith
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_neg, abs_one,
      one_pow, mul_one, abs_of_pos (by linarith)]
    exact div_le_self (by norm_num) hden
  let g_rad : ℝ → ℝ := fun t ↦ r * t + ∑' k : ℕ, c2 k * (r * t) ^ (k + 2)
  have hfrad_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt f_rad (r * psi t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have htz_mem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2]
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    have hdh : HasDerivAt (fun s : ℝ ↦ h ((s : ℂ) * z)) (deriv h ((t : ℂ) * z) * z) t :=
      (((hh_an.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds htz_mem)).hasDerivAt).scomp t hline).congr_deriv (mul_comm z _)
    have hdg : HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) * z)) (deriv g ((t : ℂ) * z) * z) t :=
      (((hg_an.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds htz_mem)).hasDerivAt).scomp t hline).congr_deriv (mul_comm z _)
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
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re, psi]
    ring
  have hgrad_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g_rad (r * psi_star t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hts := hasDerivAt_tsum_radial_pow_add_two hc2_bound hr_pos.le hr1 ht
    refine ((hasDerivAt_id t |>.const_mul r).add hts).congr_deriv ?_
    dsimp only [psi_star]
    rw [mul_add, mul_one, ← tsum_mul_left]
    congr 2
    ext k
    dsimp only [c1, c2]
    have hden1 : 0 < α * ((k : ℝ) + 2) + (1 - α) := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hid : α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2) =
        ((k : ℝ) + 2) * (α * ((k : ℝ) + 2) + (1 - α)) := by ring
    rw [hid]
    field_simp [hden1.ne']
  have hfrad_int : IntervalIntegrable (fun t : ℝ ↦ r * psi t) volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ r * psi t) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul fun t ht ↦ (hpsi_deriv t ht).continuousAt.continuousWithinAt
    exact hcont.intervalIntegrable
  have hgrad_int : IntervalIntegrable (fun t : ℝ ↦ r * psi_star t) volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ r * psi_star t) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul
        fun t ht ↦ (hpsistar_deriv t ht).continuousAt.continuousWithinAt
    exact hcont.intervalIntegrable
  have hftc_f := intervalIntegral.integral_eq_sub_of_hasDerivAt hfrad_deriv hfrad_int
  have hftc_g := intervalIntegral.integral_eq_sub_of_hasDerivAt hgrad_deriv hgrad_int
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hgrad_int hfrad_int
    (fun t ht ↦ mul_le_mul_of_nonneg_left (hdiff_ge t ht) hr_pos.le)
  rw [hftc_f, hftc_g] at hmono
  have hf0 : f_rad 0 = 0 := by
    dsimp only [f_rad]
    rw [Complex.ofReal_zero, zero_mul, hf.1.harmonicMap_zero, mul_zero, Complex.zero_re]
  have hf1 : f_rad 1 = (u * harmonicMap h g z).re := by simp [f_rad]
  have hg0 : g_rad 0 = 0 := by simp [g_rad]
  have hg1 : g_rad 1 = r + ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + 1) /
      (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2) := by
    simp [g_rad, c2]
  rw [hf0, hf1, hg0, hg1, sub_zero, sub_zero] at hmono
  calc r + ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + 1) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2)
      ≤ (u * harmonicMap h g z).re := hmono
    _ ≤ ‖u * harmonicMap h g z‖ := Complex.re_le_norm _
    _ = ‖harmonicMap h g z‖ := by rw [norm_mul, hu_norm, one_mul]

/-- **Lemma 2.7 (lower bound)**: For `f = h + \overline{g} ∈ 𝒲⁰_ℋ(α)`
with `0 ≤ α < 1` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖z‖ + ∑_{k=0}^∞ (2 (-1)^{k+1} / (α (k + 2)^2 + (1 - α)(k + 2))) ‖z‖^{k+2} ≤ ‖f(z)‖`. -/
theorem IsClassWAlpha.norm_harmonicMap_ge {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {h g : ℂ → ℂ}
    (hf : IsClassWAlpha α h g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ + ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + 1) /
      (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * ‖z‖ ^ (k + 2) ≤
      ‖harmonicMap h g z‖ :=
  hf.radial_lower_le_norm_harmonicMap hα0 hα1 hz

end GrowthBoundsWAlpha

end Papers.arxiv_2212_05710
