module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110v2,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14110.WellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nonlinear Applications and Intended-Domain Well-Posedness (Section 4.2)

Formalization of Section 4.2 (`\eqref{Nonlinear1}`, `\eqref{Nonlinear2}`, `\eqref{Nonlinear3}`,
and Remark 4.4) of Jorge González-Camus (`arXiv:2207.14110v2`), in Lean with standard Lean axioms:

1. Cubic bistable / Allen–Cahn / Newell–Whitehead–Segel nonlinearity $f(s) = s(a^2 - s^2)$
   (`cubicAllenCahnNonlin`) on $[0, a]$ with shift $\rho = 3 a^2$.
2. Delayed Fisher–KPP nonlinearity $f(x, s) = s(r(x) - s)$ (`fisherKppNonlin`) on $[0, \gamma]$
   with shift $\rho = 3 \gamma$.
3. Generalized delayed Fisher–KPP nonlinearity $f(x, s) = s(r(x) - s^p)$ (`fisherKppGenNonlin`,
   $p \ge 1$) on $[0, \gamma]$ with shift $\rho = (p + 2) \gamma^p$.
4. Joint non-degenerate instantiations combining the fractional discrete Laplacian
   $-(-\Delta_d)^\alpha$ and fractional two-step Laplacian $-(-\Delta_{dd})^\alpha$ with
   logistic shifting habitats and localized initial profiles $\delta_0 \in \mathcal{L}_1$.

## Main declarations

* `cubicAllenCahnNonlin`, `cubicAllenCahnNonlin_hypotheses`, `wellPosed_cubicAllenCahn`,
  `wellPosed_newellWhiteheadSegel`.
* `fisherKppGenNonlin`, `fisherKppNonlin`, `fisherKppGenNonlin_hypotheses`,
  `fisherKppNonlin_hypotheses`, `wellPosed_fisherKppGen`, `wellPosed_fisherKpp`.
* `logisticHabitat`, `lpDeltaZero`, `lpDeltaZero_mem_LSet_one`,
  `joint_wellPosed_fracLap_fisherKppGen`, `joint_wellPosed_twoStep_allenCahn`.

## Source correspondence

* Section 4.2 (`main.tex`, lines 695–723): `\eqref{Nonlinear1}`,
  `\eqref{Nonlinear2}`, `\eqref{Nonlinear3}`, and Remark 4.4 (discrete fractional Fisher–KPP,
  delayed Fisher–KPP, and Newell–Whitehead–Segel equations).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval Real

namespace Papers.arxiv_2207_14110

/-! ### 1. Cubic Bistable / Newell–Whitehead–Segel Nonlinearity (`\eqref{Nonlinear1}`) -/

/-- Cubic bistable nonlinearity $f(x, s) = s(a^2 - s^2)$ from `\eqref{Nonlinear1}` (`main.tex`,
line 701). -/
def cubicAllenCahnNonlin (a _ s : ℝ) : ℝ := s * (a ^ 2 - s ^ 2)

/-- Definitional unfolding of `cubicAllenCahnNonlin`. -/
lemma cubicAllenCahnNonlin_def (a x s : ℝ) :
    cubicAllenCahnNonlin a x s = s * (a ^ 2 - s ^ 2) := by rfl

/-- Pointwise evaluation of `cubicAllenCahnNonlin`. -/
@[simp] theorem cubicAllenCahnNonlin_apply (a x s : ℝ) :
    cubicAllenCahnNonlin a x s = s * (a ^ 2 - s ^ 2) := by rfl

private lemma derivWithin_cubicAllenCahnNonlin {a s : ℝ} (ha : 0 < a) (hs : s ∈ Set.Icc 0 a)
    (x : ℝ) :
    derivWithin (cubicAllenCahnNonlin a x) (Set.Icc 0 a) s = a ^ 2 - 3 * s ^ 2 := by
  have hd : HasDerivAt (cubicAllenCahnNonlin a x) (a ^ 2 - 3 * s ^ 2) s := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ a ^ 2 - t ^ 2) (-2 * s) s := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s :=
        (hasDerivAt_pow 2 s).congr_deriv (by norm_num)
      exact ((hasDerivAt_const s (a ^ 2)).fun_sub hsq).congr_deriv (by ring)
    have hmul : HasDerivAt (fun t : ℝ ↦ t * (a ^ 2 - t ^ 2))
        (1 * (a ^ 2 - s ^ 2) + s * (-2 * s)) s := (hasDerivAt_id' s).fun_mul hd1
    exact (hmul.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (cubicAllenCahnNonlin_def a x t).symm)
  exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc ha) s hs)

/-- Verification of all hypotheses of Theorem `MainTheorem` for `cubicAllenCahnNonlin a` on
$[0, a]$ ($a > 0$) with shift $\rho = 3 a^2$. -/
theorem cubicAllenCahnNonlin_hypotheses {a : ℝ} (ha : 0 < a) :
    Measurable (Function.uncurry (cubicAllenCahnNonlin a)) ∧
      (∀ x : ℝ, ContDiffOn ℝ 1 (cubicAllenCahnNonlin a x) (Set.Icc 0 a)) ∧
      (∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 a) (cubicAllenCahnNonlin a x)) ∧
      (∀ x : ℝ, cubicAllenCahnNonlin a x 0 = 0) ∧
      (∀ x : ℝ, 0 ≤ 3 * a ^ 2 + derivWithin (cubicAllenCahnNonlin a x) (Set.Icc 0 a) a) ∧
      (∀ x : ℝ, cubicAllenCahnNonlin a x a ≤ 0) ∧
      Antitone (fun x : ℝ ↦ derivWithin (cubicAllenCahnNonlin a x) (Set.Icc 0 a) 0) ∧
      BddAbove (Set.range fun x : ℝ ↦ derivWithin (cubicAllenCahnNonlin a x) (Set.Icc 0 a) 0) := by
  refine ⟨?_, ?_, ?_, fun _ ↦ by simp, ?_, fun _ ↦ by simp, ?_, ?_⟩
  · have hcont : Continuous (Function.uncurry (cubicAllenCahnNonlin a)) := by
      unfold Function.uncurry
      simp_rw [cubicAllenCahnNonlin_def]
      fun_prop
    exact hcont.measurable
  · intro x
    have hcd : ContDiff ℝ 1 (cubicAllenCahnNonlin a x) := by
      rw [show cubicAllenCahnNonlin a x = fun s : ℝ ↦ s * (a ^ 2 - s ^ 2) from rfl]
      fun_prop
    exact hcd.contDiffOn
  · intro x
    refine ⟨convex_Icc 0 a, fun s hs t ht u v hu hv huv ↦ ?_⟩
    simp only [cubicAllenCahnNonlin_apply, smul_eq_mul]
    have hv_eq : v = 1 - u := by linarith
    subst hv_eq
    have hid : (u * s + (1 - u) * t) * (a ^ 2 - (u * s + (1 - u) * t) ^ 2) -
        (u * (s * (a ^ 2 - s ^ 2)) + (1 - u) * (t * (a ^ 2 - t ^ 2))) =
        u * (1 - u) * (s - t) ^ 2 * (s + t + (u * s + (1 - u) * t)) := by ring
    have h1u : 0 ≤ 1 - u := by linarith
    have hs0 : 0 ≤ s := hs.1
    have ht0 : 0 ≤ t := ht.1
    have hsum_nn : 0 ≤ s + t + (u * s + (1 - u) * t) := by positivity
    have hprod_nn : 0 ≤ u * (1 - u) * (s - t) ^ 2 * (s + t + (u * s + (1 - u) * t)) := by
      positivity
    linarith
  · intro x
    rw [derivWithin_cubicAllenCahnNonlin ha ⟨ha.le, le_rfl⟩ x]
    have hsq : 0 ≤ a ^ 2 := sq_nonneg a
    linarith
  · intro x y _
    dsimp only
    rw [derivWithin_cubicAllenCahnNonlin ha ⟨le_rfl, ha.le⟩ x,
      derivWithin_cubicAllenCahnNonlin ha ⟨le_rfl, ha.le⟩ y]
  · refine ⟨a ^ 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [derivWithin_cubicAllenCahnNonlin ha ⟨le_rfl, ha.le⟩ x]
    ring_nf
    exact le_rfl

/-- Well-posedness of `\eqref{Auxequation}` for the cubic bistable nonlinearity
`cubicAllenCahnNonlin a` ($a > 0$) on $\mathcal{L}_a$ under any Markovian discrete convolution
generator $B$. -/
theorem wellPosed_cubicAllenCahn {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {a β c : ℝ} (ha : 0 < a)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {φ : lpSeq ∞} (hφ : φ ∈ LSet a) :
    ∃ u : ℝ → lpSeq ∞,
      (∀ t ≥ 0, u t ∈ LSet a) ∧
      ContinuousOn u (Set.Ici 0) ∧
      (∀ t ≥ 0, u t = mildCoord b β c (cubicAllenCahnNonlin a) φ u t) ∧
      (∀ u' : ℝ → lpSeq ∞,
        (∀ t ≥ 0, u' t ∈ LSet a) →
        (∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u' s j) (volume.restrict (Set.Ici 0))) →
        (∀ t ≥ 0, u' t = mildCoord b β c (cubicAllenCahnNonlin a) φ u' t) →
        ∀ t ≥ 0, u' t = u t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := cubicAllenCahnNonlin_hypotheses ha
  exact mainTheorem_mild_of_antitone hb hβ0 hβ1 ha (by positivity : 0 < 3 * a ^ 2)
    h1 h2 h3 h4 h5 h6 h7 h8 hφ

/-- Well-posedness of the discrete fractional Newell–Whitehead–Segel model (`a = 1`, `c = 0`,
Remark 4.4, line 722) on $\mathcal{L}_1$. -/
theorem wellPosed_newellWhiteheadSegel {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {φ : lpSeq ∞} (hφ : φ ∈ LSet 1) :
    ∃ u : ℝ → lpSeq ∞,
      (∀ t ≥ 0, u t ∈ LSet 1) ∧
      ContinuousOn u (Set.Ici 0) ∧
      (∀ t ≥ 0, u t = mildCoord b β 0 (cubicAllenCahnNonlin 1) φ u t) ∧
      (∀ u' : ℝ → lpSeq ∞,
        (∀ t ≥ 0, u' t ∈ LSet 1) →
        (∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u' s j) (volume.restrict (Set.Ici 0))) →
        (∀ t ≥ 0, u' t = mildCoord b β 0 (cubicAllenCahnNonlin 1) φ u' t) →
        ∀ t ≥ 0, u' t = u t) :=
  wellPosed_cubicAllenCahn hb zero_lt_one hβ0 hβ1 hφ

/-! ### 2. Delayed and Generalized Fisher–KPP Nonlinearities (`\eqref{Nonlinear2}`,
`\eqref{Nonlinear3}`) -/

/-- Generalized delayed Fisher–KPP nonlinearity $f(x, s) = s(r(x) - s^p)$ from
`\eqref{Nonlinear3}` (`main.tex`, line 715). -/
def fisherKppGenNonlin (r : ℝ → ℝ) (p x s : ℝ) : ℝ := s * (r x - s ^ p)

/-- Delayed Fisher–KPP nonlinearity $f(x, s) = s(r(x) - s)$ from `\eqref{Nonlinear2}`
(`main.tex`, line 708). -/
def fisherKppNonlin (r : ℝ → ℝ) (x s : ℝ) : ℝ := s * (r x - s)

/-- Definitional unfolding of `fisherKppGenNonlin`. -/
lemma fisherKppGenNonlin_def (r : ℝ → ℝ) (p x s : ℝ) :
    fisherKppGenNonlin r p x s = s * (r x - s ^ p) := by rfl

/-- Pointwise evaluation of `fisherKppGenNonlin`. -/
@[simp] theorem fisherKppGenNonlin_apply (r : ℝ → ℝ) (p x s : ℝ) :
    fisherKppGenNonlin r p x s = s * (r x - s ^ p) := by rfl

/-- Pointwise evaluation of `fisherKppNonlin`. -/
@[simp] theorem fisherKppNonlin_apply (r : ℝ → ℝ) (x s : ℝ) :
    fisherKppNonlin r x s = s * (r x - s) := by rfl

/-- `fisherKppNonlin r` is the `p = 1` specialization of `fisherKppGenNonlin r p`. -/
theorem fisherKppNonlin_eq_fisherKppGenNonlin_one (r : ℝ → ℝ) :
    fisherKppNonlin r = fisherKppGenNonlin r 1 := by
  ext x s; simp [fisherKppNonlin_apply, fisherKppGenNonlin_apply]

private lemma hasDerivAt_fisherKppGenNonlin {r : ℝ → ℝ} {p : ℝ} (hp : 1 ≤ p) (x : ℝ) {s : ℝ}
    (hs0 : 0 ≤ s) :
    HasDerivAt (fisherKppGenNonlin r p x) (r x - (p + 1) * s ^ p) s := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * s ^ (p - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inr hp)
  have hsub : HasDerivAt (fun t : ℝ ↦ r x - t ^ p) (-(p * s ^ (p - 1))) s := by
    simpa only [zero_sub] using (hasDerivAt_const s (r x)).fun_sub hrpow
  have hmul : HasDerivAt (fun t : ℝ ↦ t * (r x - t ^ p))
      (1 * (r x - s ^ p) + s * (-(p * s ^ (p - 1)))) s :=
    (hasDerivAt_id' s).fun_mul hsub
  have heq_deriv : 1 * (r x - s ^ p) + s * (-(p * s ^ (p - 1))) = r x - (p + 1) * s ^ p := by
    rcases hs0.eq_or_lt with rfl | hpos
    · have hp0 : p ≠ 0 := by linarith
      simp [Real.zero_rpow hp0]
    · have hpow : s * s ^ (p - 1) = s ^ p := by
        conv_lhs => arg 1; rw [← Real.rpow_one s]
        rw [← Real.rpow_add hpos]
        ring_nf
      calc 1 * (r x - s ^ p) + s * (-(p * s ^ (p - 1)))
          = r x - s ^ p - p * (s * s ^ (p - 1)) := by ring
        _ = r x - (p + 1) * s ^ p := by rw [hpow]; ring
  exact (hmul.congr_deriv heq_deriv).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (fisherKppGenNonlin_def r p x t).symm)

private lemma derivWithin_fisherKppGenNonlin {r : ℝ → ℝ} {p γ s : ℝ} (hp : 1 ≤ p) (hγ : 0 < γ)
    (hs : s ∈ Set.Icc 0 γ) (x : ℝ) :
    derivWithin (fisherKppGenNonlin r p x) (Set.Icc 0 γ) s = r x - (p + 1) * s ^ p :=
  (hasDerivAt_fisherKppGenNonlin hp x hs.1).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc hγ) s hs)

/-- Verification of all hypotheses of Theorem `MainTheorem` for `fisherKppGenNonlin r p` on
$[0, \gamma]$ ($p \ge 1$, $\gamma > 0$) with shift $\rho = (p + 2) \gamma^p$, whenever $r$ is
measurable and satisfies $-\gamma^p \le r(x) \le \gamma^p$ for all $x \in \mathbb{R}$. -/
theorem fisherKppGenNonlin_hypotheses {r : ℝ → ℝ} {p γ : ℝ} (hp : 1 ≤ p) (hγ : 0 < γ)
    (hr_meas : Measurable r) (hr_lower : ∀ x : ℝ, -γ ^ p ≤ r x)
    (hr_upper : ∀ x : ℝ, r x ≤ γ ^ p) :
    0 < (p + 2) * γ ^ p ∧
      Measurable (Function.uncurry (fisherKppGenNonlin r p)) ∧
      (∀ x : ℝ, ContDiffOn ℝ 1 (fisherKppGenNonlin r p x) (Set.Icc 0 γ)) ∧
      (∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (fisherKppGenNonlin r p x)) ∧
      (∀ x : ℝ, fisherKppGenNonlin r p x 0 = 0) ∧
      (∀ x : ℝ, 0 ≤ (p + 2) * γ ^ p +
        derivWithin (fisherKppGenNonlin r p x) (Set.Icc 0 γ) γ) ∧
      (∀ x : ℝ, fisherKppGenNonlin r p x γ ≤ 0) ∧
      ∃ L₀ : ℝ, ∀ x : ℝ, derivWithin (fisherKppGenNonlin r p x) (Set.Icc 0 γ) 0 ≤ L₀ := by
  have hgp_pos : 0 < γ ^ p := Real.rpow_pos_of_pos hγ p
  have hp_pos : 0 < p := by linarith
  refine ⟨by positivity, ?_, ?_, ?_, fun _ ↦ by simp, ?_, ?_, ⟨γ ^ p, ?_⟩⟩
  · have h2 : Measurable fun q : ℝ × ℝ ↦ r q.1 - q.2 ^ p :=
      (hr_meas.comp measurable_fst).sub (measurable_snd.pow_const p)
    exact measurable_snd.mul h2
  · intro x
    have hcd : ContDiff ℝ 1 (fisherKppGenNonlin r p x) := by
      have hrpow_c1 : ContDiff ℝ 1 (fun s : ℝ ↦ s ^ p) := by
        refine contDiff_one_iff_deriv.mpr ⟨Real.differentiable_rpow_const hp, ?_⟩
        rw [Real.deriv_rpow_const']
        exact continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
      have hsub : ContDiff ℝ 1 (fun s : ℝ ↦ r x - s ^ p) := contDiff_const.sub hrpow_c1
      exact contDiff_id.mul hsub
    exact hcd.contDiffOn
  · intro x
    have hderiv_eq : EqOn (deriv (fisherKppGenNonlin r p x))
        (fun s : ℝ ↦ r x - (p + 1) * s ^ p) (Set.Ioo 0 γ) :=
      fun s hs ↦ (hasDerivAt_fisherKppGenNonlin hp x hs.1.le).deriv
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 γ) ?_ ?_ ?_ ?_
    · exact (continuous_id.mul (continuous_const.sub
        (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le))).continuousOn
    · exact fun _ hs ↦
        (hasDerivAt_fisherKppGenNonlin hp x
          (interior_subset hs).1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      refine (differentiableOn_congr hderiv_eq).mpr fun s hs ↦ ?_
      have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * s ^ (p - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')
      have hd2 : HasDerivAt (fun t : ℝ ↦ r x - (p + 1) * t ^ p)
          (-((p + 1) * (p * s ^ (p - 1)))) s := by
        simpa only [zero_sub] using (hasDerivAt_const s (r x)).fun_sub (hd_rpow.const_mul (p + 1))
      exact hd2.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      dsimp only [Function.iterate_succ, Function.iterate_zero, Function.id_def,
        Function.comp_def]
      have hd_within : deriv (deriv (fisherKppGenNonlin r p x)) s =
          deriv (fun t : ℝ ↦ r x - (p + 1) * t ^ p) s :=
        Filter.EventuallyEq.deriv_eq
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun t ht ↦ hderiv_eq ht)
      rw [hd_within]
      have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * s ^ (p - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')
      have hd2 : HasDerivAt (fun t : ℝ ↦ r x - (p + 1) * t ^ p)
          (-((p + 1) * (p * s ^ (p - 1)))) s := by
        simpa only [zero_sub] using (hasDerivAt_const s (r x)).fun_sub (hd_rpow.const_mul (p + 1))
      rw [hd2.deriv]
      have hrpow_nn : 0 ≤ s ^ (p - 1) := Real.rpow_nonneg hs.1.le _
      have hp1_nn : 0 ≤ p + 1 := by linarith
      linarith [mul_nonneg hp1_nn (mul_nonneg hp_pos.le hrpow_nn)]
  · intro x
    rw [derivWithin_fisherKppGenNonlin hp hγ ⟨hγ.le, le_rfl⟩ x]
    have hlow := hr_lower x
    linarith
  · intro x
    rw [fisherKppGenNonlin_apply]
    exact mul_nonpos_of_nonneg_of_nonpos hγ.le (sub_nonpos.mpr (hr_upper x))
  · intro x
    rw [derivWithin_fisherKppGenNonlin hp hγ ⟨le_rfl, hγ.le⟩ x, Real.zero_rpow hp_pos.ne']
    linarith [hr_upper x]

/-- Verification of all hypotheses of Theorem `MainTheorem` for `fisherKppNonlin r` on
$[0, \gamma]$ ($\gamma > 0$) with shift $\rho = 3 \gamma$. -/
theorem fisherKppNonlin_hypotheses {r : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hr_meas : Measurable r) (hr_lower : ∀ x : ℝ, -γ ≤ r x) (hr_upper : ∀ x : ℝ, r x ≤ γ) :
    Measurable (Function.uncurry (fisherKppNonlin r)) ∧
      (∀ x : ℝ, ContDiffOn ℝ 1 (fisherKppNonlin r x) (Set.Icc 0 γ)) ∧
      (∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (fisherKppNonlin r x)) ∧
      (∀ x : ℝ, fisherKppNonlin r x 0 = 0) ∧
      (∀ x : ℝ, 0 ≤ 3 * γ + derivWithin (fisherKppNonlin r x) (Set.Icc 0 γ) γ) ∧
      (∀ x : ℝ, fisherKppNonlin r x γ ≤ 0) ∧
      ∃ L₀ : ℝ, ∀ x : ℝ, derivWithin (fisherKppNonlin r x) (Set.Icc 0 γ) 0 ≤ L₀ := by
  rw [fisherKppNonlin_eq_fisherKppGenNonlin_one]
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ := fisherKppGenNonlin_hypotheses le_rfl hγ hr_meas
    (fun x ↦ by simpa only [Real.rpow_one] using hr_lower x)
    (fun x ↦ by simpa only [Real.rpow_one] using hr_upper x)
  exact ⟨h1, h2, h3, h4,
    fun x ↦ by simpa only [Real.rpow_one, show (1 : ℝ) + 2 = 3 by norm_num] using h5 x,
    h6, h7⟩

/-- Well-posedness of `\eqref{Auxequation}` for the generalized delayed Fisher–KPP nonlinearity
`fisherKppGenNonlin r p` ($p \ge 1$) on $\mathcal{L}_\gamma$. -/
theorem wellPosed_fisherKppGen {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {r : ℝ → ℝ} {p β c γ : ℝ}
    (hp : 1 ≤ p) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hr_meas : Measurable r)
    (hr_lower : ∀ x : ℝ, -γ ^ p ≤ r x) (hr_upper : ∀ x : ℝ, r x ≤ γ ^ p)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) :
    ∃ u : ℝ → lpSeq ∞,
      (∀ t ≥ 0, u t ∈ LSet γ) ∧
      ContinuousOn u (Set.Ici 0) ∧
      (∀ t ≥ 0, u t = mildCoord b β c (fisherKppGenNonlin r p) φ u t) ∧
      (∀ u' : ℝ → lpSeq ∞,
        (∀ t ≥ 0, u' t ∈ LSet γ) →
        (∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u' s j) (volume.restrict (Set.Ici 0))) →
        (∀ t ≥ 0, u' t = mildCoord b β c (fisherKppGenNonlin r p) φ u' t) →
        ∀ t ≥ 0, u' t = u t) := by
  obtain ⟨hρ0, h1, h2, h3, h4, h5, h6, h7⟩ :=
    fisherKppGenNonlin_hypotheses hp hγ hr_meas hr_lower hr_upper
  obtain ⟨u, u1, u2, u3, _, u5⟩ :=
    mainTheorem_mild hb hβ0 hβ1 hγ hρ0 h1 h2 h3 h4 h5 h6 h7 hφ
  exact ⟨u, u1, u2, u3, u5⟩

/-- Well-posedness of `\eqref{Auxequation}` for the delayed Fisher–KPP nonlinearity
`fisherKppNonlin r` on $\mathcal{L}_\gamma$ (including classical Fisher–KPP when $r \equiv \gamma$,
Remark 4.4, line 720). -/
theorem wellPosed_fisherKpp {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {r : ℝ → ℝ} {β c γ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hr_meas : Measurable r)
    (hr_lower : ∀ x : ℝ, -γ ≤ r x) (hr_upper : ∀ x : ℝ, r x ≤ γ)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) :
    ∃ u : ℝ → lpSeq ∞,
      (∀ t ≥ 0, u t ∈ LSet γ) ∧
      ContinuousOn u (Set.Ici 0) ∧
      (∀ t ≥ 0, u t = mildCoord b β c (fisherKppNonlin r) φ u t) ∧
      (∀ u' : ℝ → lpSeq ∞,
        (∀ t ≥ 0, u' t ∈ LSet γ) →
        (∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u' s j) (volume.restrict (Set.Ici 0))) →
        (∀ t ≥ 0, u' t = mildCoord b β c (fisherKppNonlin r) φ u' t) →
        ∀ t ≥ 0, u' t = u t) := by
  rw [fisherKppNonlin_eq_fisherKppGenNonlin_one]
  exact wellPosed_fisherKppGen hb le_rfl hβ0 hβ1 hγ hr_meas
    (fun x ↦ by simpa only [Real.rpow_one] using hr_lower x)
    (fun x ↦ by simpa only [Real.rpow_one] using hr_upper x) hφ

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Logistic shifting habitat profile $r(x) = \gamma^p / (1 + e^{-x})$, satisfying
$0 < r(x) < \gamma^p$, monotonicity, smoothness, and $\lim_{x \to +\infty} r(x) = \gamma^p$. -/
def logisticHabitat (γ p x : ℝ) : ℝ := γ ^ p / (1 + Real.exp (-x))

/-- Definitional unfolding of `logisticHabitat`. -/
lemma logisticHabitat_def (γ p x : ℝ) :
    logisticHabitat γ p x = γ ^ p / (1 + Real.exp (-x)) := by rfl

/-- Pointwise evaluation of `logisticHabitat`. -/
@[simp] theorem logisticHabitat_apply (γ p x : ℝ) :
    logisticHabitat γ p x = γ ^ p / (1 + Real.exp (-x)) := by rfl

/-- Properties of `logisticHabitat`: measurability, strict positivity, upper bound $\gamma^p$,
and monotonicity. -/
theorem logisticHabitat_spec {γ p : ℝ} (hγ : 0 < γ) :
    Measurable (logisticHabitat γ p) ∧
      Monotone (logisticHabitat γ p) ∧
      (∀ x : ℝ, 0 ≤ logisticHabitat γ p x) ∧
      (∀ x : ℝ, logisticHabitat γ p x ≤ γ ^ p) := by
  have hgp : 0 < γ ^ p := Real.rpow_pos_of_pos hγ p
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont : Continuous (logisticHabitat γ p) := by
      rw [show logisticHabitat γ p = fun x : ℝ ↦ γ ^ p / (1 + Real.exp (-x)) from rfl]
      fun_prop (disch := intro _; positivity)
    exact hcont.measurable
  · intro x y hxy
    simp only [logisticHabitat_apply]
    refine div_le_div_of_nonneg_left hgp.le (by positivity) ?_
    exact add_le_add_right (Real.exp_le_exp.mpr (neg_le_neg hxy)) 1
  · intro x
    simp only [logisticHabitat_apply]
    positivity
  · intro x
    simp only [logisticHabitat_apply]
    refine div_le_self hgp.le ?_
    linarith [Real.exp_pos (-x)]

/-- The Kronecker delta initial state $\delta_0 \in \ell^\infty(\mathbb{Z})$ (`1` at `0`, `0`
elsewhere). -/
def lpDeltaZero : lpSeq ∞ :=
  ⟨fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0,
    memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; split_ifs <;> norm_num⟩⟩

/-- Coordinate evaluation of `lpDeltaZero`. -/
@[simp] theorem lpDeltaZero_apply (n : ℤ) :
    lpDeltaZero n = if n = 0 then (1 : ℝ) else 0 := by
  rw [lpDeltaZero]

/-- `lpDeltaZero` belongs to the invariant order interval $\mathcal{L}_1$, and is non-zero and
non-constant. -/
theorem lpDeltaZero_mem_LSet_one :
    lpDeltaZero ∈ LSet 1 ∧ lpDeltaZero ≠ 0 ∧ lpDeltaZero ≠ lpConstOne := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_LSet_iff]
    intro n
    rw [lpDeltaZero_apply]
    split_ifs <;> norm_num
  · intro h0
    have h := congrArg (fun x : lpSeq ∞ ↦ x 0) h0
    simp at h
  · intro h1
    have h := congrArg (fun x : lpSeq ∞ ↦ x 1) h1
    simp [lpConstOne_apply] at h

/-- Joint intended-domain instantiation of `wellPosed_fisherKppGen` on the fractional discrete
Laplacian $-(-\Delta_d)^{1/2}$, fractional Caputo order $\beta = 1 / 2$, wave speed $c = 1$,
power $p = 2$, carrying capacity $\gamma = 1$, logistic shifting habitat
`logisticHabitat 1 2`, and localized non-constant initial state `lpDeltaZero`. -/
theorem joint_wellPosed_fracLap_fisherKppGen :
    let hα0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hα1 : (1 / 2 : ℝ) < 1 := by norm_num
    ∃ u : ℝ → lpSeq ∞,
      (∀ t ≥ 0, u t ∈ LSet 1) ∧
      ContinuousOn u (Set.Ici 0) ∧
      (∀ t ≥ 0, u t = mildCoord (-fracLapKernel (1 / 2) hα0 hα1) (1 / 2) 1
        (fisherKppGenNonlin (logisticHabitat 1 2) 2) lpDeltaZero u t) ∧
      u 0 = lpDeltaZero := by
  intro hα0 hα1
  have hβ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hγ : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨hr_meas, _, hr_nn, hr_up⟩ := logisticHabitat_spec (p := 2) hγ
  obtain ⟨u, hu_mem, hu_cont, hu_mild, _⟩ :=
    wellPosed_fisherKppGen (isMarkovSemigroup_neg_fracLapKernel hα0 hα1) (by norm_num : (1 : ℝ) ≤ 2)
      hβ0 hβ1 hγ hr_meas
      (fun x ↦ by linarith [hr_nn x, show (0 : ℝ) ≤ (1 : ℝ) ^ (2 : ℝ) by norm_num])
      hr_up lpDeltaZero_mem_LSet_one.1
  refine ⟨u, hu_mem, hu_cont, hu_mild, ?_⟩
  rw [hu_mild 0 le_rfl, mildCoord_zero _ hβ0 hβ1]

/-- Joint intended-domain instantiation of `wellPosed_cubicAllenCahn` on the fractional two-step
discrete Laplacian $-(-\Delta_{dd})^{1/2}$, fractional Caputo order $\beta = 1 / 2$, wave speed
$c = 1$, amplitude $a = 1$, and localized initial state `lpDeltaZero`. -/
theorem joint_wellPosed_twoStep_allenCahn :
    let hα0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hα1 : (1 / 2 : ℝ) < 1 := by norm_num
    ∃ u : ℝ → lpSeq ∞,
      (∀ t ≥ 0, u t ∈ LSet 1) ∧
      ContinuousOn u (Set.Ici 0) ∧
      (∀ t ≥ 0, u t = mildCoord (-fracTwoStepKernel (1 / 2) hα0 hα1) (1 / 2) 1
        (cubicAllenCahnNonlin 1) lpDeltaZero u t) ∧
      u 0 = lpDeltaZero := by
  intro hα0 hα1
  have hβ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨u, hu_mem, hu_cont, hu_mild, _⟩ :=
    wellPosed_cubicAllenCahn (isMarkovSemigroup_neg_fracTwoStepKernel hα0 hα1) zero_lt_one
      hβ0 hβ1 lpDeltaZero_mem_LSet_one.1
  refine ⟨u, hu_mem, hu_cont, hu_mild, ?_⟩
  rw [hu_mild 0 le_rfl, mildCoord_zero _ hβ0 hβ1]

end Papers.arxiv_2207_14110
