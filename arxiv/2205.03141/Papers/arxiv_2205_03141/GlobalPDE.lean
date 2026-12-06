module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Burdzy, Adam J. Ostaszewski,
   "Freezing in space-time: A functional equation linked with a PDE system", arXiv:2205.03141,
   https://arxiv.org/abs/2205.03141, DOI: https://doi.org/10.1016/j.jmaa.2023.127018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03141.FreezingPDE

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.UniformSpace.Dini
import Papers.arxiv_2205_03141.Involution

/-!
# Global Freezing PDE Solutions and Uniform-Limit Stability

Formalization of the remaining remarks of Section 4 of Burdzy and Ostaszewski, *"Freezing in
space-time: A functional equation linked with a PDE system"* (`arXiv:2205.03141`):

1. **Generator inversion recovery** (Remark 4.2(iv), Eq. (4.7)): recovering
   $g(x) = x - T(x)$ as $G^{-1}(x)$ and $T(x) = x - G^{-1}(x)$ on $[-a, a]$ from the generator
   $G = \mathrm{invFunOn}(u \mapsto u - T(u), [-a, a])$ on $[-a - T(a), a - T(a)]$.
2. **Full-line freezing PDE problem** (Remark 4.2(vi)): a disproof showing that the published
   full-line statement fails without nonnegativity of $T$, global bijectivity and differentiability
   of $G = (u \mapsto u - T(u))^{-1}$ as a global freezing generator, the canonical global wave
   profile, standard deviation, and mean velocity construction, the sharp repaired global existence
   theorem on $\mathbb{R} \times \mathbb{R}$, and a concrete nonlinear rational witness
   $h(x) = x^3 + x$, $T(x) = 1 / (x^2 + 2)$.
3. **Dini and Pólya–Szegő stability of continuous freezing solutions** (Remark 4.7): Pólya–Szegő's
   uniform convergence theorem for monotone and antitone sequences on compact intervals, uniform
   limit stability of `Real.IsInvolutionOn` and `IsFreezingEqOn` on closed subsets of
   $\mathbb{R}$, monotone-sequence and monotone-involution stability theorems combining Dini's
   theorem and Pólya–Szegő's theorem on $[a, b]$, and a concrete nonlinear Zampieri sequence witness
   jointly satisfying both Dini and Pólya–Szegő hypotheses on $[-1, 1]$.

## Main declarations

- `invFunOn_invFunOn_id_sub_eq`:
  inversion identity $G^{-1}(x) = x - T(x)$ and $T(x) = x - G^{-1}(x)$ on $[-a, a]$.
- `not_exists_global_freezing_pde_solution_without_nonneg`:
  explicit full-line counterexample with $h = \mathrm{id}$ and $T(x) = -1 - \tfrac{1}{2}\sqrt{x^2
  + 1}$ refuting global freezing-time solvability without $T \ge 0$.
- `global_invFun_id_sub_spec`:
  global strict monotonicity, bijectivity, continuity, differentiability, inverse identities, and
  `IsFreezingGenerator` property for $G = (u \mapsto u - T(u))^{-1}$ on $\mathbb{R}$.
- `globalFreezingWaveProfile`, `globalFreezingStdDev`, `globalFreezingMeanVel`,
  `globalFreezingStdDev_and_globalFreezingMeanVel_spec`,
  `exists_global_freezing_pde_solution`,
  `exists_global_freezing_pde_solution_rational_witness`:
  canonical global traveling-wave construction, specification, sharp global existence theorem under
  $T \ge 0$, and nonlinear rational witness on $\mathbb{R} \times \mathbb{R}$.
- `tendstoUniformlyOn_of_monotoneOn_Icc`, `tendstoUniformlyOn_of_antitoneOn_Icc`:
  Pólya–Szegő uniform convergence theorem for monotone and antitone sequences on $[a, b]$.
- `isInvolutionOn_of_tendstoUniformlyOn`, `IsFreezingEqOn.of_tendstoUniformlyOn`,
  `IsFreezingEqOn.of_monotone_tendsto_Icc`, `IsFreezingEqOn.of_antitone_tendsto_Icc`,
  `IsFreezingEqOn.of_monotoneOn_freezingAssocMap_tendsto_Icc`,
  `IsFreezingEqOn.of_antitoneOn_freezingAssocMap_tendsto_Icc`,
  `exists_nonlinear_freezing_sequence_dini_and_polya_szego_witness`:
  closed-domain uniform-limit stability, Dini and Pólya–Szegő stability of freezing solutions on
  $[a, b]$, and a concrete nonlinear Zampieri sequence witness on $[-1, 1]$.

## Source correspondence

- `main.tex`:
  - Remark 4.2(iv) (Eq. (4.7), line 467): `invFunOn_invFunOn_id_sub_eq`.
  - Remark 4.2(vi) (line 475): `not_exists_global_freezing_pde_solution_without_nonneg`,
    `global_invFun_id_sub_spec`, `globalFreezingWaveProfile`,
    `globalFreezingStdDev`, `globalFreezingMeanVel`,
    `globalFreezingStdDev_and_globalFreezingMeanVel_spec`,
    `exists_global_freezing_pde_solution`,
    `exists_global_freezing_pde_solution_rational_witness`.
  - Remark 4.7 (lines 747–751): `tendstoUniformlyOn_of_monotoneOn_Icc`,
    `tendstoUniformlyOn_of_antitoneOn_Icc`, `isInvolutionOn_of_tendstoUniformlyOn`,
    `IsFreezingEqOn.of_tendstoUniformlyOn`, `IsFreezingEqOn.of_monotone_tendsto_Icc`,
    `IsFreezingEqOn.of_antitone_tendsto_Icc`,
    `IsFreezingEqOn.of_monotoneOn_freezingAssocMap_tendsto_Icc`,
    `IsFreezingEqOn.of_antitoneOn_freezingAssocMap_tendsto_Icc`,
    `exists_nonlinear_freezing_sequence_dini_and_polya_szego_witness`.

## Formalization Notes

- Remark 4.2(vi) (`main.tex`, line 475) inherits the omitted
  nonnegativity condition on $T$ when $[-a, a]$ is replaced by $(-\infty, \infty)$. With
  $h(x) = x$ and $T(x) = -1 - \tfrac{1}{2}\sqrt{x^2 + 1}$, all global regularity, symmetry,
  monotonicity, and derivative-bound hypotheses hold while $T(0) = -3/2 < 0$, making
  $\inf \{t \ge 0 \mid \sigma(x, t) = 0\} = T(x)$ impossible
  (`not_exists_global_freezing_pde_solution_without_nonneg`). Adding `∀ x, 0 ≤ T x` yields the
  sharp global existence theorem `exists_global_freezing_pde_solution`.
-/

public section

namespace Papers.arxiv_2205_03141

open Real

section GeneratorRecovery

/-- Recovery of $g(x) = x - T(x)$ and $T(x) = x - G^{-1}(x)$ on $[-a, a]$ from the generator
$G = \mathrm{invFunOn}(u \mapsto u - T(u), [-a, a])$ restricted to
$S = [-a - T(a), a - T(a)]$, whenever $a \ge 0$, $T$ is even and continuous on $[-a, a]$, and
$u \mapsto u - T(u)$ is strictly increasing on $[-a, a]$. -/
theorem invFunOn_invFunOn_id_sub_eq {a : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a)
    (hEven : ∀ x ∈ Set.Icc (-a) a, T (-x) = T x)
    (hCont : ContinuousOn T (Set.Icc (-a) a))
    (hMono : StrictMonoOn (fun x ↦ x - T x) (Set.Icc (-a) a))
    {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    let G := Function.invFunOn (fun u ↦ u - T u) (Set.Icc (-a) a)
    let S := Set.Icc (-a - T a) (a - T a)
    Function.invFunOn G S x = x - T x ∧ T x = x - Function.invFunOn G S x := by
  intro G S
  have hG_inj : Set.InjOn G S := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have h1 : G z₁ - T (G z₁) = z₁ := invFunOn_id_sub_sub_apply ha hEven hCont hMono hz₁
    have h2 : G z₂ - T (G z₂) = z₂ := invFunOn_id_sub_sub_apply ha hEven hCont hMono hz₂
    rw [← h1, ← h2, hEq]
  have hmem : x - T x ∈ S := by
    change x - T x ∈ Set.Icc (-a - T a) (a - T a)
    rw [← image_id_sub_eq_Icc ha hEven hCont hMono]
    exact ⟨x, hx, rfl⟩
  have hGx : G (x - T x) = x := invFunOn_id_sub_apply hMono hx
  have hInv : Function.invFunOn G S x = x - T x := by
    have h := hG_inj.leftInvOn_invFunOn hmem
    rwa [hGx] at h
  exact ⟨hInv, by linarith⟩

end GeneratorRecovery

section GlobalErratum

/-- Without $0 \le T$, all remaining full-line hypotheses on $(h, T)$ for the freezing PDE problem
are jointly satisfied by $h(x) = x$ and $T(x) = -1 - \tfrac{1}{2}\sqrt{x^2 + 1}$, yet no function
$\sigma \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ satisfies
$\inf \{t \ge 0 \mid \sigma(x, t) = 0\} = T(x)$ for every $x \in \mathbb{R}$. -/
theorem not_exists_global_freezing_pde_solution_without_nonneg :
    ∃ h T : ℝ → ℝ,
      StrictMono h ∧
      Differentiable ℝ h ∧
      (∀ x : ℝ, h (-x) = -h x) ∧
      (∀ x : ℝ, T (-x) = T x) ∧
      Differentiable ℝ T ∧
      StrictAntiOn T (Set.Ici 0) ∧
      (∀ x : ℝ, |deriv T x| < 1) ∧
      ¬ ∃ σ : ℝ × ℝ → ℝ,
        ∀ x : ℝ, sInf {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} = T x := by
  let T : ℝ → ℝ := fun x ↦ -1 - (1 / 2 : ℝ) * √(x ^ 2 + 1)
  have hT_hasDeriv : ∀ x : ℝ, HasDerivAt T (-(1 / 2 : ℝ) * (x / √(x ^ 2 + 1))) x := by
    intro x
    have hpos : 0 < x ^ 2 + 1 := by positivity
    have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1) (2 * x) x :=
      ((hasDerivAt_pow 2 x).add_const (1 : ℝ)).congr_deriv (by ring)
    have hsqrt : HasDerivAt (fun u : ℝ ↦ √(u ^ 2 + 1)) (x / √(x ^ 2 + 1)) x := by
      refine ((Real.hasDerivAt_sqrt hpos.ne').comp x hpoly).congr_deriv ?_
      have hsq_ne : √(x ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsq_ne]
    exact ((hasDerivAt_const x (-1 : ℝ)).sub (hsqrt.const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  refine ⟨id, T, strictMono_id, differentiable_id, fun _ ↦ rfl, fun x ↦ by simp [T],
    fun x ↦ (hT_hasDeriv x).differentiableAt, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [T]
    have hsqrt_lt : √(x ^ 2 + 1) < √(y ^ 2 + 1) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hx.out, hy.out])
    linarith
  · intro x
    have hpos : 0 < √(x ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [(hT_hasDeriv x).deriv, abs_mul, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hpos]
    have habs_le : |x| ≤ √(x ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hdiv_le : |x| / √(x ^ 2 + 1) ≤ 1 := (div_le_one hpos).mpr habs_le
    linarith
  · rintro ⟨σ, hσ⟩
    have h0_eq := hσ 0
    have hsInf_nonneg : 0 ≤ sInf {t : ℝ | 0 ≤ t ∧ σ (0, t) = 0} :=
      Real.sInf_nonneg fun _ ht ↦ ht.1
    have hT0 : T 0 = -(3 / 2 : ℝ) := by norm_num [T]
    linarith

end GlobalErratum

section GlobalFreezingPDE

private theorem apply_le_zero_of_even_strictAntiOn_Ici {T : ℝ → ℝ}
    (hT_even : ∀ x : ℝ, T (-x) = T x)
    (hT_anti : StrictAntiOn T (Set.Ici 0)) (x : ℝ) :
    T x ≤ T 0 := by
  have hTabs : T |x| = T x := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, hT_even x]
  rw [← hTabs]
  rcases eq_or_lt_of_le (abs_nonneg x) with heq | hlt
  · rw [← heq]
  · exact (hT_anti le_rfl (abs_nonneg x) hlt).le

/-- Global properties of $g(x) = x - T(x)$ and its global inverse $G = \mathrm{invFun}(g)$ on
$\mathbb{R}$: if $T \colon \mathbb{R} \to \mathbb{R}$ is even, differentiable, strictly decreasing
on $[0, \infty)$, nonnegative, and satisfies $|\mathrm{deriv}\, T(x)| < 1$ for all $x \in
\mathbb{R}$, then $0 \le T(x) \le T(0)$ for all $x$, $g$ is strictly increasing and bijective on
$\mathbb{R}$, and $G = \mathrm{invFun}(g)$ is strictly increasing, continuous, differentiable on
$\mathbb{R}$, satisfies $G(x - T(x)) = x$ and $G(z) - T(G(z)) = z$, and solves the global generator
functional equation $G(z - 2 G(z)) = -G(z)$. -/
theorem global_invFun_id_sub_spec {T : ℝ → ℝ}
    (hT_even : ∀ x : ℝ, T (-x) = T x)
    (hT_diff : Differentiable ℝ T)
    (hT_anti : StrictAntiOn T (Set.Ici 0))
    (hT_deriv : ∀ x : ℝ, |deriv T x| < 1)
    (hT_nonneg : ∀ x : ℝ, 0 ≤ T x) :
    let g : ℝ → ℝ := fun u ↦ u - T u
    let G : ℝ → ℝ := Function.invFun g
    (∀ x : ℝ, 0 ≤ T x ∧ T x ≤ T 0) ∧
      StrictMono g ∧
      Function.Bijective g ∧
      StrictMono G ∧
      Continuous G ∧
      Differentiable ℝ G ∧
      (∀ x : ℝ, G (x - T x) = x) ∧
      (∀ z : ℝ, G z - T (G z) = z) ∧
      IsFreezingGenerator G := by
  intro g G
  have hT_bounds : ∀ x : ℝ, 0 ≤ T x ∧ T x ≤ T 0 :=
    fun x ↦ ⟨hT_nonneg x, apply_le_zero_of_even_strictAntiOn_Ici hT_even hT_anti x⟩
  have hg_hasDeriv : ∀ x : ℝ, HasDerivAt g (1 - deriv T x) x :=
    fun x ↦ (hasDerivAt_id x).sub (hT_diff x).hasDerivAt
  have hg_mono : StrictMono g :=
    strictMono_of_deriv_pos fun x ↦ by
      rw [(hg_hasDeriv x).deriv]
      linarith [(abs_lt.mp (hT_deriv x)).2]
  have hg_cont : Continuous g := continuous_id.sub hT_diff.continuous
  have hg_surj : Function.Surjective g := by
    intro z
    have hle : z ≤ z + T 0 := by linarith [hT_nonneg 0]
    have hz_mem : z ∈ Set.Icc (g z) (g (z + T 0)) :=
      ⟨by dsimp only [g]; linarith [hT_nonneg z],
       by dsimp only [g]; linarith [(hT_bounds (z + T 0)).2]⟩
    obtain ⟨x, _, hgx⟩ := intermediate_value_Icc hle hg_cont.continuousOn hz_mem
    exact ⟨x, hgx⟩
  have hg_bij : Function.Bijective g := ⟨hg_mono.injective, hg_surj⟩
  have hG_left : ∀ x : ℝ, G (x - T x) = x := Function.leftInverse_invFun hg_bij.injective
  have hG_right : ∀ z : ℝ, G z - T (G z) = z := Function.rightInverse_invFun hg_bij.surjective
  have hG_mono : StrictMono G := fun z₁ z₂ hlt ↦ by
    by_contra hnot
    have hle : g (G z₂) ≤ g (G z₁) := hg_mono.monotone (le_of_not_gt hnot)
    rw [show g (G z₂) = z₂ from hG_right z₂, show g (G z₁) = z₁ from hG_right z₁] at hle
    linarith
  have hG_cont : Continuous G := by
    let e : ℝ ≃o ℝ := hg_mono.orderIsoOfSurjective g hg_surj
    have hG_eq : G = e.symm := by
      ext z
      apply hg_bij.injective
      change g (G z) = e (e.symm z)
      rw [show g (G z) = z from hG_right z, e.apply_symm_apply]
    rw [hG_eq]
    exact e.toHomeomorph.symm.continuous
  have hG_diff : Differentiable ℝ G := fun z ↦ by
    have hderiv_ne : 1 - deriv T (G z) ≠ 0 := by linarith [(abs_lt.mp (hT_deriv (G z))).2]
    exact ((hg_hasDeriv (G z)).of_local_left_inverse hG_cont.continuousAt hderiv_ne
      (Filter.Eventually.of_forall hG_right)).differentiableAt
  have hG_gen : IsFreezingGenerator G := by
    rw [isFreezingGenerator_iff]
    intro z
    have harg : z - 2 * G z = -G z - T (-G z) := by
      rw [hT_even (G z)]
      linarith [hG_right z]
    rw [harg, hG_left (-G z)]
  exact ⟨hT_bounds, hg_mono, hg_bij, hG_mono, hG_cont, hG_diff, hG_left, hG_right, hG_gen⟩

/-- Global traveling-wave profile $f(z) = \tfrac{1}{2} h(G(z))$ on $\mathbb{R}$, where
$G = \mathrm{invFun}(u \mapsto u - T(u))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def globalFreezingWaveProfile (h T : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * h (Function.invFun (fun u ↦ u - T u) z)

/-- Definitional unfolding of `globalFreezingWaveProfile`. -/
theorem globalFreezingWaveProfile_def (h T : ℝ → ℝ) :
    globalFreezingWaveProfile h T =
      fun z ↦ (1 / 2 : ℝ) * h (Function.invFun (fun u ↦ u - T u) z) :=
  rfl

/-- Pointwise evaluation of `globalFreezingWaveProfile`. -/
@[simp, grind =]
theorem globalFreezingWaveProfile_apply (h T : ℝ → ℝ) (z : ℝ) :
    globalFreezingWaveProfile h T z =
      (1 / 2 : ℝ) * h (Function.invFun (fun u ↦ u - T u) z) :=
  rfl

/-- Canonical global space-time standard deviation $\sigma \colon \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ defined by $f(x - t) + f(-x - t)$ for $t < T(x)$ and $0$ for $t \ge T(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def globalFreezingStdDev (h T : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 < T p.1 then
    globalFreezingWaveProfile h T (p.1 - p.2) + globalFreezingWaveProfile h T (-p.1 - p.2)
  else
    0

/-- Definitional unfolding of `globalFreezingStdDev`. -/
theorem globalFreezingStdDev_def (h T : ℝ → ℝ) (p : ℝ × ℝ) :
    globalFreezingStdDev h T p =
      if p.2 < T p.1 then
        globalFreezingWaveProfile h T (p.1 - p.2) + globalFreezingWaveProfile h T (-p.1 - p.2)
      else
        0 :=
  rfl

/-- Evaluation of `globalFreezingStdDev` in the unfrozen region $t < T(x)$. -/
theorem globalFreezingStdDev_of_lt {h T : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.2 < T p.1) :
    globalFreezingStdDev h T p =
      globalFreezingWaveProfile h T (p.1 - p.2) + globalFreezingWaveProfile h T (-p.1 - p.2) :=
  ite_eq_left hp

/-- Evaluation of `globalFreezingStdDev` in the frozen region $T(x) \le t$. -/
theorem globalFreezingStdDev_of_ge {h T : ℝ → ℝ} {p : ℝ × ℝ} (hp : T p.1 ≤ p.2) :
    globalFreezingStdDev h T p = 0 :=
  ite_eq_right (not_lt_of_ge hp)

/-- Canonical global space-time mean velocity $\mu \colon \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ defined by $f(x - t) - f(-x - t)$ for $t < T(x)$ and $h(x)$ for $t \ge T(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def globalFreezingMeanVel (h T : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 < T p.1 then
    globalFreezingWaveProfile h T (p.1 - p.2) - globalFreezingWaveProfile h T (-p.1 - p.2)
  else
    h p.1

/-- Definitional unfolding of `globalFreezingMeanVel`. -/
theorem globalFreezingMeanVel_def (h T : ℝ → ℝ) (p : ℝ × ℝ) :
    globalFreezingMeanVel h T p =
      if p.2 < T p.1 then
        globalFreezingWaveProfile h T (p.1 - p.2) - globalFreezingWaveProfile h T (-p.1 - p.2)
      else
        h p.1 :=
  rfl

/-- Evaluation of `globalFreezingMeanVel` in the unfrozen region $t < T(x)$. -/
theorem globalFreezingMeanVel_of_lt {h T : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.2 < T p.1) :
    globalFreezingMeanVel h T p =
      globalFreezingWaveProfile h T (p.1 - p.2) - globalFreezingWaveProfile h T (-p.1 - p.2) :=
  ite_eq_left hp

/-- Evaluation of `globalFreezingMeanVel` in the frozen region $T(x) \le t$. -/
theorem globalFreezingMeanVel_of_ge {h T : ℝ → ℝ} {p : ℝ × ℝ} (hp : T p.1 ≤ p.2) :
    globalFreezingMeanVel h T p = h p.1 :=
  ite_eq_right (not_lt_of_ge hp)

private theorem continuous_if_lt_of_eq_on_bdry {T : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (hT : Continuous T) (hu : Continuous u) (hv : Continuous v)
    (hbdry : ∀ x : ℝ, u (x, T x) = v (x, T x)) :
    Continuous fun p : ℝ × ℝ ↦ if p.2 < T p.1 then u p else v p := by
  have hle : Continuous fun p : ℝ × ℝ ↦ if p.2 ≤ T p.1 then u p else v p :=
    continuous_if_le continuous_snd (hT.comp continuous_fst) hu.continuousOn hv.continuousOn
      fun p hp ↦ by
        rcases p with ⟨x, t⟩
        dsimp only at hp ⊢
        rw [hp]
        exact hbdry x
  refine hle.congr fun p ↦ ?_
  rcases p with ⟨x, t⟩
  dsimp only
  rcases lt_trichotomy t (T x) with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le, ite_eq_left hlt]
  · rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _)]
    exact hbdry x
  · rw [ite_eq_right (not_le_of_gt hgt), ite_eq_right (not_lt_of_gt hgt)]

/-- Complete specification of `globalFreezingStdDev` and `globalFreezingMeanVel` on
$\mathbb{R} \times \mathbb{R}$: for odd strictly increasing differentiable $h \colon \mathbb{R} \to
\mathbb{R}$ and even nonnegative differentiable $T \colon \mathbb{R} \to \mathbb{R}$ strictly
decreasing on $[0, \infty)$ with $|\mathrm{deriv}\, T(x)| < 1$ everywhere, the canonical pair
$(\sigma, \mu)$ is globally continuous, satisfies $\sigma \ge 0$ with
$\sigma(x, t) > 0 \iff t < T(x)$, is jointly Fréchet differentiable and solves the freezing PDE
system on $\{(x, t) \mid \sigma(x, t) > 0\}$, and achieves first freezing time $T(x)$ and terminal
velocity $h(x)$ for every $x \in \mathbb{R}$. -/
theorem globalFreezingStdDev_and_globalFreezingMeanVel_spec {h T : ℝ → ℝ}
    (hh_mono : StrictMono h)
    (hh_diff : Differentiable ℝ h)
    (hh_odd : ∀ x : ℝ, h (-x) = -h x)
    (hT_even : ∀ x : ℝ, T (-x) = T x)
    (hT_diff : Differentiable ℝ T)
    (hT_anti : StrictAntiOn T (Set.Ici 0))
    (hT_deriv : ∀ x : ℝ, |deriv T x| < 1)
    (hT_nonneg : ∀ x : ℝ, 0 ≤ T x) :
    let σ := globalFreezingStdDev h T
    let μ := globalFreezingMeanVel h T
    Continuous σ ∧
      Continuous μ ∧
      (∀ x t : ℝ, 0 ≤ σ (x, t)) ∧
      (∀ x t : ℝ, 0 < σ (x, t) ↔ t < T x) ∧
      (∀ x t : ℝ, 0 < σ (x, t) →
        DifferentiableAt ℝ σ (x, t) ∧ DifferentiableAt ℝ μ (x, t) ∧
        deriv (fun s ↦ μ (x, s)) t = -deriv (fun y ↦ σ (y, t)) x ∧
        deriv (fun s ↦ σ (x, s)) t = -deriv (fun y ↦ μ (y, t)) x) ∧
      (∀ x : ℝ,
        ({t : ℝ | 0 ≤ t ∧ σ (x, t) = 0}).Nonempty ∧
        BddBelow {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} ∧
        sInf {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} = T x) ∧
      (∀ x : ℝ, μ (x, T x) = h x) := by
  intro σ μ
  obtain ⟨_, _, _, hG_mono, _, hG_diff, hG_left, _, _⟩ :=
    global_invFun_id_sub_spec hT_even hT_diff hT_anti hT_deriv hT_nonneg
  set f := globalFreezingWaveProfile h T
  have hf_diff : Differentiable ℝ f :=
    (differentiable_const (1 / 2 : ℝ)).mul (hh_diff.comp hG_diff)
  have hf_mono : StrictMono f := fun z₁ z₂ hlt ↦ by
    simp only [f, globalFreezingWaveProfile_apply]
    linarith [hh_mono (hG_mono hlt)]
  have hf_bdry : ∀ x : ℝ,
      f (x - T x) + f (-x - T x) = 0 ∧ f (x - T x) - f (-x - T x) = h x := fun x ↦ by
    have hf₁ : f (x - T x) = (1 / 2 : ℝ) * h x := by
      simp only [f, globalFreezingWaveProfile_apply, hG_left x]
    have hf₂ : f (-x - T x) = -(1 / 2 : ℝ) * h x := by
      have harg : -x - T x = -x - T (-x) := by rw [hT_even x]
      simp only [f, globalFreezingWaveProfile_apply, harg, hG_left (-x), hh_odd x]
      ring
    rw [hf₁, hf₂]
    exact ⟨by ring, by ring⟩
  have hf₁_cont : Continuous fun p : ℝ × ℝ ↦ f (p.1 - p.2) :=
    hf_diff.continuous.comp (continuous_fst.sub continuous_snd)
  have hf₂_cont : Continuous fun p : ℝ × ℝ ↦ f (-p.1 - p.2) :=
    hf_diff.continuous.comp (continuous_fst.neg.sub continuous_snd)
  have hσ_cont : Continuous σ :=
    continuous_if_lt_of_eq_on_bdry hT_diff.continuous (hf₁_cont.add hf₂_cont) continuous_const
      fun x ↦ (hf_bdry x).1
  have hμ_cont : Continuous μ :=
    continuous_if_lt_of_eq_on_bdry hT_diff.continuous (hf₁_cont.sub hf₂_cont)
      (hh_diff.continuous.comp continuous_fst) fun x ↦ (hf_bdry x).2
  have hσ_pos_iff : ∀ x t : ℝ, 0 < σ (x, t) ↔ t < T x := by
    intro x t
    rcases lt_or_ge t (T x) with hlt | hge
    · refine ⟨fun _ ↦ hlt, fun _ ↦ ?_⟩
      change 0 < globalFreezingStdDev h T (x, t)
      rw [globalFreezingStdDev_of_lt (p := (x, t)) hlt]
      linarith [hf_mono (show x - T x < x - t by linarith),
        hf_mono (show -x - T x < -x - t by linarith), (hf_bdry x).1]
    · change 0 < globalFreezingStdDev h T (x, t) ↔ t < T x
      rw [globalFreezingStdDev_of_ge (p := (x, t)) hge]
      exact ⟨fun h0 ↦ (lt_irrefl (0 : ℝ) h0).elim, fun hlt ↦ (not_lt_of_ge hge hlt).elim⟩
  have hσ_nonneg : ∀ x t : ℝ, 0 ≤ σ (x, t) := fun x t ↦ by
    rcases lt_or_ge t (T x) with hlt | hge
    · exact ((hσ_pos_iff x t).mpr hlt).le
    · change 0 ≤ globalFreezingStdDev h T (x, t)
      rw [globalFreezingStdDev_of_ge (p := (x, t)) hge]
  refine ⟨hσ_cont, hμ_cont, hσ_nonneg, hσ_pos_iff, ?_, ?_, ?_⟩
  · intro x t hσ_pos
    have ht_lt : t < T x := (hσ_pos_iff x t).mp hσ_pos
    obtain ⟨hd_tw_σ, hd_tw_μ, hpde₁, hpde₂⟩ :=
      travelingWave_freezing_pde (hf_diff (x - t)) (hf_diff (-x - t))
    have h_nhds_lt : ∀ᶠ p : ℝ × ℝ in nhds (x, t), p.2 < T p.1 :=
      continuousAt_snd.eventually_lt (hT_diff.continuous.continuousAt.comp continuousAt_fst) ht_lt
    have h_nhds_s : ∀ᶠ s : ℝ in nhds t, s < T x := isOpen_Iio.mem_nhds ht_lt
    have h_nhds_y : ∀ᶠ y : ℝ in nhds x, t < T y :=
      continuousAt_const.eventually_lt hT_diff.continuous.continuousAt ht_lt
    have hμ_s_ev : (fun s ↦ μ (x, s)) =ᶠ[nhds t] fun s ↦ f (x - s) - f (-x - s) :=
      h_nhds_s.mono fun s hs ↦ globalFreezingMeanVel_of_lt (p := (x, s)) hs
    have hσ_s_ev : (fun s ↦ σ (x, s)) =ᶠ[nhds t] fun s ↦ f (x - s) + f (-x - s) :=
      h_nhds_s.mono fun s hs ↦ globalFreezingStdDev_of_lt (p := (x, s)) hs
    have hσ_y_ev : (fun y ↦ σ (y, t)) =ᶠ[nhds x] fun y ↦ f (y - t) + f (-y - t) :=
      h_nhds_y.mono fun y hy ↦ globalFreezingStdDev_of_lt (p := (y, t)) hy
    have hμ_y_ev : (fun y ↦ μ (y, t)) =ᶠ[nhds x] fun y ↦ f (y - t) - f (-y - t) :=
      h_nhds_y.mono fun y hy ↦ globalFreezingMeanVel_of_lt (p := (y, t)) hy
    refine ⟨hd_tw_σ.congr_of_eventuallyEq (h_nhds_lt.mono fun _ hp ↦ globalFreezingStdDev_of_lt hp),
      hd_tw_μ.congr_of_eventuallyEq (h_nhds_lt.mono fun _ hp ↦ globalFreezingMeanVel_of_lt hp),
      ?_, ?_⟩
    · rw [hμ_s_ev.deriv_eq, hσ_y_ev.deriv_eq]
      exact hpde₁
    · rw [hσ_s_ev.deriv_eq, hμ_y_ev.deriv_eq]
      exact hpde₂
  · intro x
    have hTx_mem : T x ∈ {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} :=
      ⟨hT_nonneg x, globalFreezingStdDev_of_ge le_rfl⟩
    have h_least : IsLeast {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} (T x) :=
      ⟨hTx_mem, fun t ⟨_, ht0⟩ ↦ by
        by_contra hnot
        linarith [(hσ_pos_iff x t).mpr (lt_of_not_ge hnot)]⟩
    exact ⟨⟨T x, hTx_mem⟩, ⟨0, fun _ ht ↦ ht.1⟩, h_least.csInf_eq⟩
  · intro x
    exact globalFreezingMeanVel_of_ge le_rfl

/-- Full-line existence of space-time freezing PDE solutions: if $h \colon \mathbb{R} \to
\mathbb{R}$ is strictly increasing, differentiable, and odd, and $T \colon \mathbb{R} \to
\mathbb{R}$ is even, differentiable, strictly decreasing on $[0, \infty)$, nonnegative, and obeys
$|\mathrm{deriv}\, T(x)| < 1$ for all $x \in \mathbb{R}$, then there exist globally continuous
functions $\sigma, \mu \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ with $\sigma \ge 0$
solving $\partial_t \mu = -\partial_x \sigma$ and $\partial_t \sigma = -\partial_x \mu$ on
$\{(x, t) \in \mathbb{R}^2 \mid \sigma(x, t) > 0\}$ such that
$\inf \{t \ge 0 \mid \sigma(x, t) = 0\} = T(x)$ and $\mu(x, T(x)) = h(x)$ for every
$x \in \mathbb{R}$. -/
theorem exists_global_freezing_pde_solution {h T : ℝ → ℝ}
    (hh_mono : StrictMono h)
    (hh_diff : Differentiable ℝ h)
    (hh_odd : ∀ x : ℝ, h (-x) = -h x)
    (hT_even : ∀ x : ℝ, T (-x) = T x)
    (hT_diff : Differentiable ℝ T)
    (hT_anti : StrictAntiOn T (Set.Ici 0))
    (hT_deriv : ∀ x : ℝ, |deriv T x| < 1)
    (hT_nonneg : ∀ x : ℝ, 0 ≤ T x) :
    ∃ σ μ : ℝ × ℝ → ℝ,
      Continuous σ ∧
      Continuous μ ∧
      (∀ x t : ℝ, 0 ≤ σ (x, t)) ∧
      (∀ x t : ℝ, 0 < σ (x, t) →
        DifferentiableAt ℝ σ (x, t) ∧ DifferentiableAt ℝ μ (x, t) ∧
        deriv (fun s ↦ μ (x, s)) t = -deriv (fun y ↦ σ (y, t)) x ∧
        deriv (fun s ↦ σ (x, s)) t = -deriv (fun y ↦ μ (y, t)) x) ∧
      (∀ x : ℝ,
        ({t : ℝ | 0 ≤ t ∧ σ (x, t) = 0}).Nonempty ∧
        BddBelow {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} ∧
        sInf {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} = T x) ∧
      (∀ x : ℝ, μ (x, T x) = h x) := by
  obtain ⟨hσ_cont, hμ_cont, hσ_nonneg, _, hpde, hsInf, hterm⟩ :=
    globalFreezingStdDev_and_globalFreezingMeanVel_spec hh_mono hh_diff hh_odd hT_even hT_diff
      hT_anti hT_deriv hT_nonneg
  exact ⟨globalFreezingStdDev h T, globalFreezingMeanVel h T,
    hσ_cont, hμ_cont, hσ_nonneg, hpde, hsInf, hterm⟩

/-- Concrete nonlinear full-line witness: for $h(x) = x^3 + x$ and $T(x) = 1 / (x^2 + 2)$, all
hypotheses of `exists_global_freezing_pde_solution` hold and produce a globally continuous
solution $(\sigma, \mu)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_global_freezing_pde_solution_rational_witness :
    let h : ℝ → ℝ := fun x ↦ x ^ 3 + x
    let T : ℝ → ℝ := fun x ↦ 1 / (x ^ 2 + 2)
    ∃ σ μ : ℝ × ℝ → ℝ,
      Continuous σ ∧
      Continuous μ ∧
      (∀ x t : ℝ, 0 ≤ σ (x, t)) ∧
      (∀ x t : ℝ, 0 < σ (x, t) →
        DifferentiableAt ℝ σ (x, t) ∧ DifferentiableAt ℝ μ (x, t) ∧
        deriv (fun s ↦ μ (x, s)) t = -deriv (fun y ↦ σ (y, t)) x ∧
        deriv (fun s ↦ σ (x, s)) t = -deriv (fun y ↦ μ (y, t)) x) ∧
      (∀ x : ℝ,
        ({t : ℝ | 0 ≤ t ∧ σ (x, t) = 0}).Nonempty ∧
        BddBelow {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} ∧
        sInf {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} = T x) ∧
      (∀ x : ℝ, μ (x, T x) = h x) := by
  intro h T
  have hT_hasDeriv : ∀ x : ℝ, HasDerivAt T (-(2 * x) / (x ^ 2 + 2) ^ 2) x := fun x ↦ by
    have hpos : 0 < x ^ 2 + 2 := by positivity
    have hden : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 2) (2 * x) x :=
      ((hasDerivAt_pow 2 x).add_const (2 : ℝ)).congr_deriv (by ring)
    have hinv : HasDerivAt (fun u : ℝ ↦ (u ^ 2 + 2)⁻¹) (-(2 * x) / (x ^ 2 + 2) ^ 2) x :=
      hden.inv hpos.ne'
    exact hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp [T])
  refine exists_global_freezing_pde_solution ?_ (by fun_prop) (fun x ↦ by simp [h]; ring)
    (fun x ↦ by simp [T]) (fun x ↦ (hT_hasDeriv x).differentiableAt) ?_ ?_
    (fun x ↦ by positivity)
  · intro x y hxy
    simp only [h]
    have hsq : 0 ≤ x ^ 2 + x * y + y ^ 2 := by
      have h1 : x ^ 2 + x * y + y ^ 2 = (x + y / 2) ^ 2 + (3 / 4 : ℝ) * y ^ 2 := by ring
      rw [h1]; positivity
    have hdiff : (y ^ 3 + y) - (x ^ 3 + x) = (y - x) * (x ^ 2 + x * y + y ^ 2 + 1) := by ring
    nlinarith
  · intro x hx y hy hxy
    simp only [T]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [hx.out, hy.out])
  · intro x
    rw [(hT_hasDeriv x).deriv, abs_div, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < (x ^ 2 + 2) ^ 2),
      div_lt_one (by positivity : 0 < (x ^ 2 + 2) ^ 2)]
    have h1 : 2 * |x| ≤ x ^ 2 + 1 := by
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    nlinarith [sq_nonneg x]

end GlobalFreezingPDE

section MonotoneConvergenceStability

/-- **Pólya–Szegő uniform convergence theorem** for monotone functions on a compact interval: if
$a \le b$, each $f_n$ is monotone increasing on $[a, b]$, $g$ is continuous on $[a, b]$, and
$f_n(x) \to g(x)$ pointwise for all $x \in [a, b]$, then $f_n \to g$ uniformly on $[a, b]$. -/
theorem tendstoUniformlyOn_of_monotoneOn_Icc {a b : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b)
    (hf_mono : ∀ n : ℕ, MonotoneOn (f n) (Set.Icc a b))
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hlim : ∀ x ∈ Set.Icc a b, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (g x))) :
    TendstoUniformlyOn f g Filter.atTop (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases eq_or_lt_of_le hab with rfl | hlt
  · filter_upwards [Metric.tendsto_nhds.mp (hlim a ⟨le_rfl, le_rfl⟩) ε hε] with n hn x hx
    rw [le_antisymm hx.2 hx.1, dist_comm]
    exact hn
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont) (ε / 2) (half_pos hε)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hN_pos : 0 < N := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hN_gt
      linarith [div_pos (sub_pos.mpr hlt) hδ_pos]
    have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    let hstep : ℝ := (b - a) / (N : ℝ)
    have hstep_pos : 0 < hstep := div_pos (sub_pos.mpr hlt) hN_cast_pos
    have hstep_lt : hstep < δ := by
      rw [div_lt_iff₀ hN_cast_pos]
      linarith [(div_lt_iff₀ hδ_pos).mp hN_gt]
    let pt : Fin (N + 1) → ℝ := fun k ↦ a + (k.1 : ℝ) * hstep
    have hpt_mem : ∀ k : Fin (N + 1), pt k ∈ Set.Icc a b := fun k ↦ by
      have hk_le : (k.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)
      have hmul : (k.1 : ℝ) * hstep ≤ b - a := by
        calc (k.1 : ℝ) * hstep ≤ (N : ℝ) * hstep := mul_le_mul_of_nonneg_right hk_le hstep_pos.le
          _ = b - a := mul_div_cancel₀ (b - a) hN_cast_pos.ne'
      exact ⟨by dsimp only [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) k.1],
        by dsimp only [pt]; linarith⟩
    have hpt_ev :
        ∀ᶠ n in Filter.atTop, ∀ k : Fin (N + 1), dist (g (pt k)) (f n (pt k)) < ε / 2 :=
      Filter.eventually_all.mpr fun k ↦ by
        filter_upwards [Metric.tendsto_nhds.mp (hlim (pt k) (hpt_mem k)) (ε / 2) (half_pos hε)]
          with n hn
        rwa [dist_comm]
    filter_upwards [hpt_ev] with n hn x hx
    have hcell : ∃ k : Fin N, pt k.castSucc ≤ x ∧ x ≤ pt k.succ := by
      rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
      · refine ⟨⟨N - 1, Nat.sub_lt hN_pos one_pos⟩, ?_, ?_⟩
        · have hsub_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
          have hmul : ((N - 1 : ℕ) : ℝ) * hstep ≤ b - a := by
            calc ((N - 1 : ℕ) : ℝ) * hstep ≤ (N : ℝ) * hstep :=
                  mul_le_mul_of_nonneg_right hsub_le hstep_pos.le
              _ = b - a := mul_div_cancel₀ (b - a) hN_cast_pos.ne'
          dsimp only [pt, Fin.castSucc_mk]
          linarith
        · dsimp only [pt, Fin.succ_mk, hstep]
          have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
          rw [hsucc, mul_div_cancel₀ (b - a) hN_cast_pos.ne']
          linarith
      · let j : ℕ := ⌊(x - a) / hstep⌋₊
        have hq_nonneg : 0 ≤ (x - a) / hstep := div_nonneg (sub_nonneg.mpr hx.1) hstep_pos.le
        have hq_lt : (x - a) / hstep < (N : ℝ) := by
          rw [div_lt_iff₀ hstep_pos]
          dsimp only [hstep]
          rw [mul_div_cancel₀ (b - a) hN_cast_pos.ne']
          linarith
        refine ⟨⟨j, (Nat.floor_lt hq_nonneg).mpr hq_lt⟩, ?_, ?_⟩
        · dsimp only [pt, Fin.castSucc_mk]
          linarith [(le_div_iff₀ hstep_pos).mp (Nat.floor_le hq_nonneg)]
        · dsimp only [pt, Fin.succ_mk]
          have h2 : x - a < ((j + 1 : ℕ) : ℝ) * hstep := by
            rw [Nat.cast_add, Nat.cast_one]
            exact (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)
          linarith
    obtain ⟨k, hxk_lo, hxk_hi⟩ := hcell
    have hdiff_pt : pt k.succ - pt k.castSucc = hstep := by
      dsimp only [pt, Fin.val_succ, Fin.val_castSucc]
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have hg_lo : dist (g x) (g (pt k.castSucc)) < ε / 2 :=
      hδ x hx (pt k.castSucc) (hpt_mem k.castSucc) <| by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxk_lo)]; linarith
    have hg_hi : dist (g x) (g (pt k.succ)) < ε / 2 :=
      hδ x hx (pt k.succ) (hpt_mem k.succ) <| by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxk_hi)]; linarith
    have hf_lo : f n (pt k.castSucc) ≤ f n x := hf_mono n (hpt_mem k.castSucc) hx hxk_lo
    have hf_hi : f n x ≤ f n (pt k.succ) := hf_mono n hx (hpt_mem k.succ) hxk_hi
    have hn_lo := hn k.castSucc
    have hn_hi := hn k.succ
    rw [Real.dist_eq, abs_lt] at hg_lo hg_hi hn_lo hn_hi ⊢
    exact ⟨by linarith, by linarith⟩

/-- **Pólya–Szegő uniform convergence theorem** for antitone functions on a compact interval: if
$a \le b$, each $f_n$ is antitone on $[a, b]$, $g$ is continuous on $[a, b]$, and
$f_n(x) \to g(x)$ pointwise for all $x \in [a, b]$, then $f_n \to g$ uniformly on $[a, b]$. -/
theorem tendstoUniformlyOn_of_antitoneOn_Icc {a b : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b)
    (hf_anti : ∀ n : ℕ, AntitoneOn (f n) (Set.Icc a b))
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hlim : ∀ x ∈ Set.Icc a b, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (g x))) :
    TendstoUniformlyOn f g Filter.atTop (Set.Icc a b) := by
  have hneg : TendstoUniformlyOn (fun n x ↦ -f n x) (fun x ↦ -g x) Filter.atTop (Set.Icc a b) :=
    tendstoUniformlyOn_of_monotoneOn_Icc hab
      (fun n x hx y hy hxy ↦ neg_le_neg (hf_anti n hx hy hxy))
      hg_cont.neg (fun x hx ↦ (hlim x hx).neg)
  rw [Metric.tendstoUniformlyOn_iff] at hneg ⊢
  intro ε hε
  filter_upwards [hneg ε hε] with n hn x hx
  simpa only [dist_neg_neg] using hn x hx

/-- Uniform-limit stability of interval involutions on closed subsets: if $K \subseteq \mathbb{R}$
is closed, $\varphi_n \to \varphi$ uniformly on $K$, $\varphi$ is continuous on $K$, and
$\varphi_n$ is eventually an involution on $K$, then $\varphi$ is an involution on $K$. -/
theorem isInvolutionOn_of_tendstoUniformlyOn {φ_seq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {K : Set ℝ}
    (hK : IsClosed K)
    (hUnif : TendstoUniformlyOn φ_seq φ Filter.atTop K)
    (hCont : ContinuousOn φ K)
    (hInv : ∀ᶠ n in Filter.atTop, IsInvolutionOn (φ_seq n) K) :
    IsInvolutionOn φ K := by
  have hMaps : Set.MapsTo φ K K := fun x hx ↦
    hK.mem_of_tendsto (hUnif.tendsto_at hx) (hInv.mono fun _ hn ↦ hn.apply_mem hx)
  refine ⟨hMaps, fun x hx ↦ ?_⟩
  have hφxK : φ x ∈ K := hMaps hx
  have htend_comp :
      Filter.Tendsto (fun n ↦ φ_seq n (φ_seq n x)) Filter.atTop (nhds (φ (φ x))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (hCont (φ x) hφxK) (ε / 2) (half_pos hε)
    filter_upwards [hInv, Metric.tendsto_nhds.mp (hUnif.tendsto_at hx) δ hδ_pos,
      Metric.tendstoUniformlyOn_iff.mp hUnif (ε / 2) (half_pos hε)] with n hn hdx hunif
    have hyK : φ_seq n x ∈ K := hn.apply_mem hx
    have h1 : dist (φ_seq n (φ_seq n x)) (φ (φ_seq n x)) < ε / 2 := by
      rw [dist_comm]; exact hunif (φ_seq n x) hyK
    calc dist (φ_seq n (φ_seq n x)) (φ (φ x))
        ≤ dist (φ_seq n (φ_seq n x)) (φ (φ_seq n x)) +
            dist (φ (φ_seq n x)) (φ (φ x)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 (hδ hyK hdx)
      _ = ε := add_halves ε
  have htend_const : Filter.Tendsto (fun n ↦ φ_seq n (φ_seq n x)) Filter.atTop (nhds x) :=
    tendsto_const_nhds.congr' (hInv.mono fun _ hn ↦ (hn.apply_apply hx).symm)
  exact tendsto_nhds_unique htend_comp htend_const

/-- Uniform-limit stability of freezing-equation solutions on closed subsets: if $K \subseteq
\mathbb{R}$ is closed, $F_n \to F$ uniformly on $K$, $F$ is continuous on $K$, and $F_n$ is
eventually a domain-invariant solution of $F_n(x + F_n(x)) = -F_n(x)$ on $K$, then $F$ is a
domain-invariant solution of $F(x + F(x)) = -F(x)$ on $K$. -/
theorem IsFreezingEqOn.of_tendstoUniformlyOn {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {K : Set ℝ}
    (hK : IsClosed K)
    (hUnif : TendstoUniformlyOn F_seq F Filter.atTop K)
    (hCont : ContinuousOn F K)
    (hSol : ∀ᶠ n in Filter.atTop, IsFreezingEqOn (F_seq n) K) :
    IsFreezingEqOn F K := by
  rw [isFreezingEqOn_iff_isInvolutionOn_freezingAssocMap]
  have hUnifφ :
      TendstoUniformlyOn (fun n ↦ freezingAssocMap (F_seq n)) (freezingAssocMap F)
        Filter.atTop K := by
    rw [Metric.tendstoUniformlyOn_iff] at hUnif ⊢
    intro ε hε
    filter_upwards [hUnif ε hε] with n hn x hx
    simpa only [freezingAssocMap_apply, dist_add_left] using hn x hx
  exact isInvolutionOn_of_tendstoUniformlyOn hK hUnifφ (continuousOn_freezingAssocMap hCont)
    (hSol.mono fun _ hn ↦ isFreezingEqOn_iff_isInvolutionOn_freezingAssocMap.mp hn)

/-- Dini monotone-increasing stability of freezing-equation solutions on $[a, b]$: if each $F_n$
is continuous on $[a, b]$, $n \mapsto F_n(x)$ is monotone increasing for every $x \in [a, b]$,
$F_n(x) \to F(x)$ pointwise on $[a, b]$ with $F$ continuous on $[a, b]$, and $F_n$ is eventually a
domain-invariant solution on $[a, b]$, then $F$ is a domain-invariant solution on $[a, b]$. -/
theorem IsFreezingEqOn.of_monotone_tendsto_Icc {a b : ℝ} {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hCont_seq : ∀ n : ℕ, ContinuousOn (F_seq n) (Set.Icc a b))
    (hMono_seq : ∀ x ∈ Set.Icc a b, Monotone (fun n ↦ F_seq n x))
    (hCont : ContinuousOn F (Set.Icc a b))
    (hLim : ∀ x ∈ Set.Icc a b, Filter.Tendsto (fun n ↦ F_seq n x) Filter.atTop (nhds (F x)))
    (hSol : ∀ᶠ n in Filter.atTop, IsFreezingEqOn (F_seq n) (Set.Icc a b)) :
    IsFreezingEqOn F (Set.Icc a b) :=
  IsFreezingEqOn.of_tendstoUniformlyOn isClosed_Icc
    (Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hCont_seq hMono_seq hCont hLim)
    hCont hSol

/-- Dini monotone-decreasing stability of freezing-equation solutions on $[a, b]$: if each $F_n$
is continuous on $[a, b]$, $n \mapsto F_n(x)$ is antitone for every $x \in [a, b]$,
$F_n(x) \to F(x)$ pointwise on $[a, b]$ with $F$ continuous on $[a, b]$, and $F_n$ is eventually a
domain-invariant solution on $[a, b]$, then $F$ is a domain-invariant solution on $[a, b]$. -/
theorem IsFreezingEqOn.of_antitone_tendsto_Icc {a b : ℝ} {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hCont_seq : ∀ n : ℕ, ContinuousOn (F_seq n) (Set.Icc a b))
    (hAnti_seq : ∀ x ∈ Set.Icc a b, Antitone (fun n ↦ F_seq n x))
    (hCont : ContinuousOn F (Set.Icc a b))
    (hLim : ∀ x ∈ Set.Icc a b, Filter.Tendsto (fun n ↦ F_seq n x) Filter.atTop (nhds (F x)))
    (hSol : ∀ᶠ n in Filter.atTop, IsFreezingEqOn (F_seq n) (Set.Icc a b)) :
    IsFreezingEqOn F (Set.Icc a b) :=
  IsFreezingEqOn.of_tendstoUniformlyOn isClosed_Icc
    (Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hCont_seq hAnti_seq hCont hLim)
    hCont hSol

private theorem isFreezingEqOn_of_tendstoUniformlyOn_freezingAssocMap_Icc
    {a b : ℝ} {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hCont : ContinuousOn F (Set.Icc a b))
    (hUnifφ : TendstoUniformlyOn (fun n ↦ freezingAssocMap (F_seq n)) (freezingAssocMap F)
      Filter.atTop (Set.Icc a b))
    (hSol : ∀ᶠ n in Filter.atTop, IsFreezingEqOn (F_seq n) (Set.Icc a b)) :
    IsFreezingEqOn F (Set.Icc a b) := by
  rw [isFreezingEqOn_iff_isInvolutionOn_freezingAssocMap]
  exact isInvolutionOn_of_tendstoUniformlyOn isClosed_Icc hUnifφ
    (continuousOn_freezingAssocMap hCont)
    (hSol.mono fun _ hn ↦ isFreezingEqOn_iff_isInvolutionOn_freezingAssocMap.mp hn)

/-- Pólya–Szegő stability of freezing-equation solutions with monotone associated involutions on
$[a, b]$: if $a \le b$, each $\varphi_n(x) = x + F_n(x)$ is monotone increasing on $[a, b]$,
$F_n(x) \to F(x)$ pointwise on $[a, b]$ with $F$ continuous on $[a, b]$, and $F_n$ is eventually a
domain-invariant solution on $[a, b]$, then $F$ is a domain-invariant solution on $[a, b]$. -/
theorem IsFreezingEqOn.of_monotoneOn_freezingAssocMap_tendsto_Icc
    {a b : ℝ} {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hab : a ≤ b)
    (hMono : ∀ n : ℕ, MonotoneOn (freezingAssocMap (F_seq n)) (Set.Icc a b))
    (hCont : ContinuousOn F (Set.Icc a b))
    (hLim : ∀ x ∈ Set.Icc a b, Filter.Tendsto (fun n ↦ F_seq n x) Filter.atTop (nhds (F x)))
    (hSol : ∀ᶠ n in Filter.atTop, IsFreezingEqOn (F_seq n) (Set.Icc a b)) :
    IsFreezingEqOn F (Set.Icc a b) :=
  isFreezingEqOn_of_tendstoUniformlyOn_freezingAssocMap_Icc hCont
    (tendstoUniformlyOn_of_monotoneOn_Icc hab hMono (continuousOn_freezingAssocMap hCont)
      fun x hx ↦ by simpa only [freezingAssocMap_apply] using tendsto_const_nhds.add (hLim x hx))
    hSol

/-- Pólya–Szegő stability of freezing-equation solutions with antitone associated involutions on
$[a, b]$: if $a \le b$, each $\varphi_n(x) = x + F_n(x)$ is antitone on $[a, b]$,
$F_n(x) \to F(x)$ pointwise on $[a, b]$ with $F$ continuous on $[a, b]$, and $F_n$ is eventually a
domain-invariant solution on $[a, b]$, then $F$ is a domain-invariant solution on $[a, b]$. -/
theorem IsFreezingEqOn.of_antitoneOn_freezingAssocMap_tendsto_Icc
    {a b : ℝ} {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hab : a ≤ b)
    (hAnti : ∀ n : ℕ, AntitoneOn (freezingAssocMap (F_seq n)) (Set.Icc a b))
    (hCont : ContinuousOn F (Set.Icc a b))
    (hLim : ∀ x ∈ Set.Icc a b, Filter.Tendsto (fun n ↦ F_seq n x) Filter.atTop (nhds (F x)))
    (hSol : ∀ᶠ n in Filter.atTop, IsFreezingEqOn (F_seq n) (Set.Icc a b)) :
    IsFreezingEqOn F (Set.Icc a b) :=
  isFreezingEqOn_of_tendstoUniformlyOn_freezingAssocMap_Icc hCont
    (tendstoUniformlyOn_of_antitoneOn_Icc hab hAnti (continuousOn_freezingAssocMap hCont)
      fun x hx ↦ by simpa only [freezingAssocMap_apply] using tendsto_const_nhds.add (hLim x hx))
    hSol

/-- Concrete nonlinear sequence witness jointly satisfying Dini's theorem and Pólya–Szegő's theorem
on $[-1, 1]$: taking $\psi_n(u) = (n + 4)^{-1} (u^2 - 1)$, each Zampieri freezing solution
$F_n = \mathrm{freezingOfInvolution}(\mathrm{zampieriInvolution}\, 1\, \psi_n)$ is continuous and
domain-invariant on $[-1, 1]$ with $F_n(0) \neq 0$, increases monotonically in $n$ at every
$x \in [-1, 1]$, has antitone associated involution $\varphi_n$ on $[-1, 1]$, and converges
pointwise on $[-1, 1]$ to the continuous solution $F(x) = -2x$. -/
theorem exists_nonlinear_freezing_sequence_dini_and_polya_szego_witness :
    ∃ F_seq : ℕ → ℝ → ℝ,
      (∀ n : ℕ, ContinuousOn (F_seq n) (Set.Icc (-1) 1)) ∧
      (∀ n : ℕ, IsFreezingEqOn (F_seq n) (Set.Icc (-1) 1)) ∧
      (∀ n : ℕ, F_seq n 0 ≠ 0) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, Monotone (fun n ↦ F_seq n x)) ∧
      (∀ n : ℕ, AntitoneOn (freezingAssocMap (F_seq n)) (Set.Icc (-1) 1)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        Filter.Tendsto (fun n ↦ F_seq n x) Filter.atTop (nhds (-2 * x))) ∧
      IsFreezingEqOn (fun x ↦ -2 * x) (Set.Icc (-1) 1) := by
  let ψ : ℕ → ℝ → ℝ := fun n u ↦ (1 / ((n : ℝ) + 4)) * (u ^ 2 - 1)
  let φ_seq : ℕ → ℝ → ℝ := fun n ↦ zampieriInvolution 1 (ψ n)
  let F_seq : ℕ → ℝ → ℝ := fun n ↦ freezingOfInvolution (φ_seq n)
  let g : ℕ → ℝ → ℝ := fun n u ↦ u + ψ n u
  let G : ℕ → ℝ → ℝ := fun n ↦ Function.invFunOn (g n) (Set.Icc (-1) 1)
  have hψ_even : ∀ n : ℕ, ∀ u ∈ Set.Icc (-1 : ℝ) 1, ψ n (-u) = ψ n u :=
    fun n u _ ↦ by simp [ψ]
  have hψ_cont : ∀ n : ℕ, ContinuousOn (ψ n) (Set.Icc (-1 : ℝ) 1) := fun _ ↦ by fun_prop
  have hψ_diff : ∀ n : ℕ, DifferentiableOn ℝ (ψ n) (Set.Ioo (-1 : ℝ) 1) := fun _ ↦ by fun_prop
  have hψ_deriv : ∀ n : ℕ, ∀ u ∈ Set.Ioo (-1 : ℝ) 1, |deriv (ψ n) u| < 1 := by
    intro n u hu
    have h1 : HasDerivAt (fun v : ℝ ↦ v ^ 2 - 1) (2 * u) u :=
      ((hasDerivAt_pow 2 u).sub_const (1 : ℝ)).congr_deriv (by ring)
    have hd : HasDerivAt (ψ n) ((2 / ((n : ℝ) + 4)) * u) u :=
      (h1.const_mul (1 / ((n : ℝ) + 4))).congr_deriv (by ring)
    rw [hd.deriv, abs_mul, abs_of_pos (by positivity : 0 < 2 / ((n : ℝ) + 4))]
    have hcoeff : 2 / ((n : ℝ) + 4) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [abs_lt.mpr hu, abs_nonneg u]
  have hψ_one : ∀ n : ℕ, ψ n 1 = 0 := fun n ↦ by norm_num [ψ]
  have hg_mono : ∀ n : ℕ, StrictMonoOn (g n) (Set.Icc (-1) 1) :=
    fun n ↦ strictMonoOn_id_add_of_abs_deriv_lt_one (hψ_cont n) (hψ_diff n) (hψ_deriv n)
  have hg_img : ∀ n : ℕ, g n '' Set.Icc (-1) 1 = Set.Icc (-1) 1 := fun n ↦ by
    simpa only [hψ_one n, add_zero] using
      image_id_add_eq_Icc zero_le_one (hψ_even n) (hψ_cont n) (hg_mono n)
  have hG_spec : ∀ n : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      G n x ∈ Set.Icc (-1) 1 ∧ g n (G n x) = x := fun n x hx ↦
    Function.invFunOn_pos (by rwa [← Set.mem_image, hg_img n])
  have hF_eq : ∀ n : ℕ, ∀ x : ℝ, F_seq n x = -2 * G n x := fun n x ↦ by
    simp only [F_seq, φ_seq, freezingOfInvolution_apply, zampieriInvolution_def, G, g]
    ring
  have hZamp : ∀ n : ℕ,
      ContinuousOn (φ_seq n) (Set.Icc (-1) 1) ∧
      StrictAntiOn (φ_seq n) (Set.Icc (-1) 1) ∧
      IsInvolutionOn (φ_seq n) (Set.Icc (-1) 1) ∧
      ContinuousOn (F_seq n) (Set.Icc (-1) 1) ∧
      IsFreezingEqOn (F_seq n) (Set.Icc (-1) 1) := fun n ↦ by
    simpa only [hψ_one n, add_zero, φ_seq, F_seq] using
      isInvolutionOn_zampieriInvolution_of_abs_deriv_lt_one zero_lt_one
        (hψ_cont n) (hψ_diff n) (hψ_even n) (hψ_deriv n)
  have hCont_seq : ∀ n : ℕ, ContinuousOn (F_seq n) (Set.Icc (-1) 1) :=
    fun n ↦ (hZamp n).2.2.2.1
  have hSol_seq : ∀ n : ℕ, IsFreezingEqOn (F_seq n) (Set.Icc (-1) 1) :=
    fun n ↦ (hZamp n).2.2.2.2
  have hAnti_seq : ∀ n : ℕ, AntitoneOn (freezingAssocMap (F_seq n)) (Set.Icc (-1) 1) := fun n ↦ by
    simpa only [F_seq, freezingAssocMap_freezingOfInvolution] using (hZamp n).2.1.antitoneOn
  have hNonzero : ∀ n : ℕ, F_seq n 0 ≠ 0 := fun n hzero ↦ by
    rw [hF_eq n 0] at hzero
    have heq := (hG_spec n 0 ⟨by norm_num, by norm_num⟩).2
    rw [show G n 0 = 0 by linarith] at heq
    dsimp only [g, ψ] at heq
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 4) by positivity]
  have hMono_n : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Monotone (fun n ↦ F_seq n x) := by
    intro x hx m n hmn
    dsimp only
    rw [hF_eq m x, hF_eq n x]
    obtain ⟨hum, hgm⟩ := hG_spec m x hx
    obtain ⟨hun, hgn⟩ := hG_spec n x hx
    have hle_g : g m (G m x) ≤ g n (G m x) := by
      dsimp only [g, ψ]
      have hsq_nonpos : (G m x) ^ 2 - 1 ≤ 0 := by nlinarith [hum.1, hum.2]
      have hdiv_le : 1 / ((n : ℝ) + 4) ≤ 1 / ((m : ℝ) + 4) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
      nlinarith
    have hGn_le_Gm : G n x ≤ G m x := by
      by_contra hnot
      linarith [hg_mono n hum hun (lt_of_not_ge hnot)]
    linarith
  have hLim : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Filter.Tendsto (fun n ↦ F_seq n x) Filter.atTop (nhds (-2 * x)) := by
    intro x hx
    have hG_lim : Filter.Tendsto (fun n ↦ G n x) Filter.atTop (nhds x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨hun, hgn⟩ := hG_spec n x hx
      have hdiff : G n x - x = -ψ n (G n x) := by dsimp only [g] at hgn; linarith
      rw [Real.dist_eq, hdiff, abs_neg]
      dsimp only [ψ]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) + 4))]
      have habs_sq : |(G n x) ^ 2 - 1| ≤ 1 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (G n x)], by nlinarith [hun.1, hun.2]⟩
      have hlt_eps : 1 / ((n : ℝ) + 4) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h1 : 1 < ε * (N : ℝ) := by linarith [(div_lt_iff₀ hε).mp hN]
        nlinarith
      nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 4) by positivity]
    exact (hG_lim.const_mul (-2 : ℝ)).congr fun n ↦ (hF_eq n x).symm
  have hLim_sol : IsFreezingEqOn (fun x ↦ -2 * x) (Set.Icc (-1) 1) :=
    IsFreezingEqOn.of_monotone_tendsto_Icc hCont_seq hMono_n (by fun_prop) hLim
      (Filter.Eventually.of_forall hSol_seq)
  exact ⟨F_seq, hCont_seq, hSol_seq, hNonzero, hMono_n, hAnti_seq, hLim, hLim_sol⟩

end MonotoneConvergenceStability

end Papers.arxiv_2205_03141
