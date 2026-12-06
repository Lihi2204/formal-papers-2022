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

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Mixed Progressive/Simultaneous Freezing PDE Example

Formalization of Example 4.6 (lines 654–745) of Burdzy and Ostaszewski,
*"Freezing in space-time: A functional equation linked with a PDE system"* (`arXiv:2205.03141`),
covering the mixed piecewise-linear freezing example on $[-2, 2]$, formal disproof of the
constant-$1$ terminal velocity typo, functional-equation involution correspondence, five-region
formulas and initial profiles, direct verification of the freezing PDE system on all five open
regions (smooth progressive approximations are formalized in `MixedFreezingApprox.lean`).

## Main declarations

- `mixedT`, `mixedGInv`, `mixedWaveProfile`, `mixedStdDev`, `mixedMeanVel`:
  piecewise-linear freezing time $T$, generator $g^{-1}$, wave profile $f$, standard deviation
  $\sigma$, and mean velocity $\mu$ on $[-2, 2]$.
- `not_mixed_const_one_terminal_profile`:
  disproof of the source typo $h \equiv 1$ on line 657 and justification of the repaired $h(x) = x$.
- `mixedGInv_eq_invFunOn`, `mixedFreezingF_and_involution_spec`:
  inversion identity $g^{-1} = \mathrm{invFunOn}(x \mapsto x - T(x), [-2, 2])$ and properties of
  $F(x) = -g^{-1}(2x)$ and $\varphi(x) = x + F(x)$ (including $\varphi([-1, -3/4]) = [1/4, 1]$ and
  $\varphi([-3/4, 1/4]) = [-3/4, 1/4]$).
- `mixedStdDev_and_mixedMeanVel_five_regions`,
  `mixedStdDev_and_mixedMeanVel_zero_five_regions`,
  `mixedStdDev_and_mixedMeanVel_spec`:
  explicit five-region space-time and $t = 0$ formulas, continuity, nonnegativity, positivity
  characterization, first freezing time, terminal velocity, and direct verification of the PDE
  system on the open interiors of all five regions.

## Source correspondence

- `main.tex`:
  - Example 4.6 (lines 654–745).

## Formalization Notes

- **Example 4.6 (line 657)**: writes $h(x) \equiv 1$, which is neither odd nor
  strictly increasing, yields $\tfrac{1}{2} h(g^{-1}(x - T(x))) + \tfrac{1}{2} h(g^{-1}(-x - T(x)))
  = 1 \neq 0$, and contradicts lines 700, 731 ($f(z) = \tfrac{1}{2} g^{-1}(z)$ and $\mu(0, 1/2) =
  0 \neq 1$, refuted in `not_mixed_const_one_terminal_profile`). Restoring $h(x) = x$ matches
  every displayed formula in lines 667–737.
-/

public section

namespace Papers.arxiv_2205_03141

open Real

section MixedExample

/-- Mixed progressive/simultaneous freezing-time profile on $[-2, 2]$: equal to $1 - |x| / 2$ for
$|x| \ge 1$ and $1 / 2$ for $|x| < 1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mixedT (x : ℝ) : ℝ :=
  if 1 ≤ |x| then 1 - |x| / 2 else 1 / 2

/-- Definitional unfolding of `mixedT`. -/
theorem mixedT_def : mixedT = fun x ↦ if 1 ≤ |x| then 1 - |x| / 2 else 1 / 2 :=
  rfl

/-- Evaluation of `mixedT` for $1 \le |x|$. -/
theorem mixedT_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : mixedT x = 1 - |x| / 2 :=
  ite_eq_left hx

/-- Evaluation of `mixedT` for $|x| < 1$. -/
theorem mixedT_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : mixedT x = 1 / 2 :=
  ite_eq_right (not_le_of_gt hx)

/-- Piecewise-linear inverse $g^{-1}$ of $x \mapsto x - \mathrm{mixedT}(x)$: equal to
$\tfrac{2}{3}(z + 1)$ for $z \ge 1/2$, $z + 1/2$ for $-3/2 < z < 1/2$, and $2(z + 1)$ for
$z \le -3/2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mixedGInv (z : ℝ) : ℝ :=
  if 1 / 2 ≤ z then (2 / 3) * (z + 1) else if -3 / 2 < z then z + 1 / 2 else 2 * (z + 1)

/-- Definitional unfolding of `mixedGInv`. -/
theorem mixedGInv_def :
    mixedGInv =
      fun z ↦
        if 1 / 2 ≤ z then (2 / 3) * (z + 1) else if -3 / 2 < z then z + 1 / 2 else 2 * (z + 1) :=
  rfl

/-- Traveling-wave profile $f(z) = \tfrac{1}{2} \mathrm{mixedGInv}(z)$ for mixed freezing with
repaired terminal velocity $h(x) = x$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mixedWaveProfile (z : ℝ) : ℝ :=
  (1 / 2) * mixedGInv z

/-- Definitional unfolding of `mixedWaveProfile`. -/
theorem mixedWaveProfile_def : mixedWaveProfile = fun z ↦ (1 / 2) * mixedGInv z :=
  rfl

/-- Pointwise evaluation of `mixedWaveProfile`. -/
@[simp, grind =]
theorem mixedWaveProfile_apply (z : ℝ) : mixedWaveProfile z = (1 / 2) * mixedGInv z :=
  rfl

/-- Space-time standard deviation $\sigma(x, t)$ for mixed freezing on $[-2, 2]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mixedStdDev (p : ℝ × ℝ) : ℝ :=
  if p.2 < mixedT p.1 then mixedWaveProfile (p.1 - p.2) + mixedWaveProfile (-p.1 - p.2) else 0

/-- Definitional unfolding of `mixedStdDev`. -/
theorem mixedStdDev_def (p : ℝ × ℝ) :
    mixedStdDev p =
      if p.2 < mixedT p.1 then
        mixedWaveProfile (p.1 - p.2) + mixedWaveProfile (-p.1 - p.2)
      else
        0 :=
  rfl

/-- Evaluation of `mixedStdDev` in the unfrozen region $t < \mathrm{mixedT}(x)$. -/
theorem mixedStdDev_of_lt {p : ℝ × ℝ} (hp : p.2 < mixedT p.1) :
    mixedStdDev p = mixedWaveProfile (p.1 - p.2) + mixedWaveProfile (-p.1 - p.2) :=
  ite_eq_left hp

/-- Evaluation of `mixedStdDev` in the frozen region $\mathrm{mixedT}(x) \le t$. -/
theorem mixedStdDev_of_ge {p : ℝ × ℝ} (hp : mixedT p.1 ≤ p.2) :
    mixedStdDev p = 0 :=
  ite_eq_right (not_lt_of_ge hp)

/-- Space-time mean velocity $\mu(x, t)$ for mixed freezing on $[-2, 2]$ with terminal velocity
$h(x) = x$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mixedMeanVel (p : ℝ × ℝ) : ℝ :=
  if p.2 < mixedT p.1 then mixedWaveProfile (p.1 - p.2) - mixedWaveProfile (-p.1 - p.2) else p.1

/-- Definitional unfolding of `mixedMeanVel`. -/
theorem mixedMeanVel_def (p : ℝ × ℝ) :
    mixedMeanVel p =
      if p.2 < mixedT p.1 then
        mixedWaveProfile (p.1 - p.2) - mixedWaveProfile (-p.1 - p.2)
      else
        p.1 :=
  rfl

/-- Evaluation of `mixedMeanVel` in the unfrozen region $t < \mathrm{mixedT}(x)$. -/
theorem mixedMeanVel_of_lt {p : ℝ × ℝ} (hp : p.2 < mixedT p.1) :
    mixedMeanVel p = mixedWaveProfile (p.1 - p.2) - mixedWaveProfile (-p.1 - p.2) :=
  ite_eq_left hp

/-- Evaluation of `mixedMeanVel` in the frozen region $\mathrm{mixedT}(x) \le t$. -/
theorem mixedMeanVel_of_ge {p : ℝ × ℝ} (hp : mixedT p.1 ≤ p.2) :
    mixedMeanVel p = p.1 :=
  ite_eq_right (not_lt_of_ge hp)

private theorem mixedT_even (x : ℝ) : mixedT (-x) = mixedT x := by
  simp [mixedT_def]

private theorem mixedT_eq_min (x : ℝ) : mixedT x = min (1 / 2) (1 - |x| / 2) := by
  by_cases h : 1 ≤ |x|
  · rw [mixedT_of_one_le_abs h, min_eq_right (by linarith)]
  · rw [mixedT_of_abs_lt_one (lt_of_not_ge h), min_eq_left (by linarith)]

/-- Absolute-value representation of `mixedT x` used for smooth mollification. -/
theorem mixedT_eq_abs_form (x : ℝ) :
    mixedT x = 3 / 4 - |x| / 4 - |(|x| - 1)| / 4 := by
  by_cases h : 1 ≤ |x|
  · rw [mixedT_of_one_le_abs h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · have hlt : |x| < 1 := lt_of_not_ge h
    rw [mixedT_of_abs_lt_one hlt, abs_of_neg (sub_neg.mpr hlt)]
    ring

private theorem mixedGInv_eq_min (z : ℝ) :
    mixedGInv z = min (2 * (z + 1)) (min (z + 1 / 2) ((2 / 3) * (z + 1))) := by
  change (if 1 / 2 ≤ z then (2 / 3) * (z + 1) else if -3 / 2 < z then z + 1 / 2 else 2 * (z + 1)) =
    min (2 * (z + 1)) (min (z + 1 / 2) ((2 / 3) * (z + 1)))
  by_cases h1 : 1 / 2 ≤ z
  · rw [ite_eq_left h1, min_eq_right (by linarith : (2 / 3) * (z + 1) ≤ z + 1 / 2),
      min_eq_right (by linarith)]
  · rw [ite_eq_right h1]
    by_cases h2 : -3 / 2 < z
    · rw [ite_eq_left h2, min_eq_left (by linarith : z + 1 / 2 ≤ (2 / 3) * (z + 1)),
        min_eq_right (by linarith)]
    · rw [ite_eq_right h2, min_eq_left (le_min (by linarith) (by linarith))]

/-- Formula for `mixedGInv z` on `z ≤ -3 / 2`. -/
theorem mixedGInv_of_le_neg_three_halves {z : ℝ} (hz : z ≤ -3 / 2) :
    mixedGInv z = 2 * (z + 1) := by
  rw [mixedGInv_eq_min, min_eq_left (le_min (by linarith) (by linarith))]

/-- Formula for `mixedGInv z` on `[-3 / 2, 1 / 2]`. -/
theorem mixedGInv_of_Icc {z : ℝ} (hz : z ∈ Set.Icc (-3 / 2) (1 / 2)) :
    mixedGInv z = z + 1 / 2 := by
  rw [mixedGInv_eq_min, min_eq_left (by linarith [hz.2] : z + 1 / 2 ≤ (2 / 3) * (z + 1)),
    min_eq_right (by linarith [hz.1])]

/-- Formula for `mixedGInv z` on `1 / 2 ≤ z`. -/
theorem mixedGInv_of_ge_one_half {z : ℝ} (hz : 1 / 2 ≤ z) :
    mixedGInv z = (2 / 3) * (z + 1) := by
  rw [mixedGInv_eq_min, min_eq_right (by linarith : (2 / 3) * (z + 1) ≤ z + 1 / 2),
    min_eq_right (by linarith)]

private theorem mixedWaveProfile_of_le_neg_three_halves {z : ℝ} (hz : z ≤ -3 / 2) :
    mixedWaveProfile z = z + 1 := by
  rw [mixedWaveProfile_apply, mixedGInv_of_le_neg_three_halves hz]
  ring

private theorem mixedWaveProfile_of_Icc {z : ℝ} (hz : z ∈ Set.Icc (-3 / 2) (1 / 2)) :
    mixedWaveProfile z = (1 / 2) * z + 1 / 4 := by
  rw [mixedWaveProfile_apply, mixedGInv_of_Icc hz]
  ring

/-- Formula for `mixedWaveProfile z` on `1 / 2 ≤ z`. -/
theorem mixedWaveProfile_of_ge_one_half {z : ℝ} (hz : 1 / 2 ≤ z) :
    mixedWaveProfile z = (1 / 3) * z + 1 / 3 := by
  rw [mixedWaveProfile_apply, mixedGInv_of_ge_one_half hz]
  ring

/-- Left-inverse identity `mixedGInv (x - mixedT x) = x` for all `x : ℝ`. -/
theorem mixedGInv_sub_mixedT (x : ℝ) :
    mixedGInv (x - mixedT x) = x := by
  rcases le_or_gt x (-1) with hx1 | hx1
  · have habs : 1 ≤ |x| := by rw [abs_of_neg (by linarith)]; linarith
    have hT : mixedT x = 1 + x / 2 := by
      rw [mixedT_of_one_le_abs habs, abs_of_neg (by linarith)]; ring
    rw [hT, mixedGInv_of_le_neg_three_halves (by linarith)]
    ring
  · rcases lt_or_ge x 1 with hx2 | hx2
    · have habs : |x| < 1 := abs_lt.mpr ⟨hx1, hx2⟩
      rw [mixedT_of_abs_lt_one habs, mixedGInv_of_Icc ⟨by linarith, by linarith⟩]
      ring
    · have habs : 1 ≤ |x| := by rw [abs_of_nonneg (by linarith)]; exact hx2
      have hT : mixedT x = 1 - x / 2 := by
        rw [mixedT_of_one_le_abs habs, abs_of_nonneg (by linarith)]
      rw [hT, mixedGInv_of_ge_one_half (by linarith)]
      ring

private theorem sub_mixedT_mixedGInv (z : ℝ) :
    mixedGInv z - mixedT (mixedGInv z) = z := by
  rcases le_or_gt z (-3 / 2) with hz1 | hz1
  · have hG : mixedGInv z = 2 * (z + 1) := mixedGInv_of_le_neg_three_halves hz1
    have habs : 1 ≤ |mixedGInv z| := by
      rw [hG, abs_of_neg (by linarith)]; linarith
    rw [mixedT_of_one_le_abs habs, hG, abs_of_neg (by linarith)]
    ring
  · rcases le_or_gt z (1 / 2) with hz2 | hz2
    · have hG : mixedGInv z = z + 1 / 2 := mixedGInv_of_Icc ⟨hz1.le, hz2⟩
      rcases eq_or_lt_of_le hz2 with rfl | hz2_lt
      · norm_num [hG, mixedT_def]
      · have habs : |mixedGInv z| < 1 := by
          rw [hG, abs_lt]; exact ⟨by linarith, by linarith⟩
        rw [mixedT_of_abs_lt_one habs, hG]
        ring
    · have hG : mixedGInv z = (2 / 3) * (z + 1) := mixedGInv_of_ge_one_half hz2.le
      have habs : 1 ≤ |mixedGInv z| := by
        rw [hG, abs_of_pos (by linarith)]; linarith
      rw [mixedT_of_one_le_abs habs, hG, abs_of_pos (by linarith)]
      ring

/-- Boundary sum `0` and difference `x` of `mixedWaveProfile` along `t = mixedT x`. -/
theorem mixedWaveProfile_boundary_sum_and_sub (x : ℝ) :
    mixedWaveProfile (x - mixedT x) + mixedWaveProfile (-x - mixedT x) = 0 ∧
      mixedWaveProfile (x - mixedT x) - mixedWaveProfile (-x - mixedT x) = x := by
  have h1 : mixedWaveProfile (x - mixedT x) = (1 / 2) * x := by
    rw [mixedWaveProfile_apply, mixedGInv_sub_mixedT]
  have h2 : mixedWaveProfile (-x - mixedT x) = -(1 / 2) * x := by
    have harg : -x - mixedT x = -x - mixedT (-x) := by rw [mixedT_even]
    rw [harg, mixedWaveProfile_apply, mixedGInv_sub_mixedT]
    ring
  rw [h1, h2]
  exact ⟨by ring, by ring⟩

private theorem mixedStdDev_and_mixedMeanVel_of_le_mixedT {x t : ℝ} (ht : t ≤ mixedT x) :
    mixedStdDev (x, t) = mixedWaveProfile (x - t) + mixedWaveProfile (-x - t) ∧
      mixedMeanVel (x, t) = mixedWaveProfile (x - t) - mixedWaveProfile (-x - t) := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact ⟨mixedStdDev_of_lt (p := (x, t)) hlt, mixedMeanVel_of_lt (p := (x, t)) hlt⟩
  · obtain ⟨hsum, hsub⟩ := mixedWaveProfile_boundary_sum_and_sub x
    rw [mixedStdDev_of_ge (p := (x, mixedT x)) le_rfl,
      mixedMeanVel_of_ge (p := (x, mixedT x)) le_rfl]
    exact ⟨hsum.symm, hsub.symm⟩

/-- Disproof of the constant-$1$ terminal profile typo $h \equiv 1$ for mixed freezing on
$[-2, 2]$: the constant function $1$ is neither odd nor strictly increasing on $[-2, 2]$, produces
boundary wave sum $\tfrac{1}{2} h(g^{-1}(x - T(x))) + \tfrac{1}{2} h(g^{-1}(-x - T(x))) = 1 \neq 0$,
and disagrees with $\mathrm{mixedMeanVel}(0, \mathrm{mixedT}(0)) = 0$. -/
theorem not_mixed_const_one_terminal_profile :
    let h_const : ℝ → ℝ := fun _ ↦ 1
    (¬ ∀ x ∈ Set.Icc (-2 : ℝ) 2, h_const (-x) = -h_const x) ∧
      (¬ StrictMonoOn h_const (Set.Icc (-2 : ℝ) 2)) ∧
      (∀ x : ℝ,
        (1 / 2 : ℝ) * h_const (mixedGInv (x - mixedT x)) +
          (1 / 2 : ℝ) * h_const (mixedGInv (-x - mixedT x)) = 1 ∧
        (1 / 2 : ℝ) * h_const (mixedGInv (x - mixedT x)) +
          (1 / 2 : ℝ) * h_const (mixedGInv (-x - mixedT x)) ≠ 0) ∧
      mixedMeanVel (0, mixedT 0) = 0 ∧
      mixedMeanVel (0, mixedT 0) ≠ h_const 0 := by
  intro h_const
  refine ⟨?_, ?_, fun x ↦ ⟨by norm_num [h_const], by norm_num [h_const]⟩,
    mixedMeanVel_of_ge (p := (0, mixedT 0)) le_rfl, ?_⟩
  · intro hodd
    have h0 := hodd 0 ⟨by norm_num, by norm_num⟩
    norm_num [h_const] at h0
  · intro hmono
    have hlt := hmono (a := (-1 : ℝ)) ⟨by norm_num, by norm_num⟩
      (b := (1 : ℝ)) ⟨by norm_num, by norm_num⟩ (by norm_num)
    norm_num [h_const] at hlt
  · rw [mixedMeanVel_of_ge (p := (0, mixedT 0)) le_rfl]
    norm_num [h_const]

/-- On $[-2, 2]$, `mixedGInv` coincides with
`Function.invFunOn (fun x ↦ x - mixedT x) (Set.Icc (-2) 2)`. -/
theorem mixedGInv_eq_invFunOn {z : ℝ} (hz : z ∈ Set.Icc (-2) 2) :
    mixedGInv z = Function.invFunOn (fun x ↦ x - mixedT x) (Set.Icc (-2) 2) z := by
  have hinj : Set.InjOn (fun x ↦ x - mixedT x) (Set.Icc (-2) 2) := by
    intro x _ y _ hxy
    have h := congrArg mixedGInv hxy
    simpa only [mixedGInv_sub_mixedT] using h
  have hmem : mixedGInv z ∈ Set.Icc (-2) 2 := by
    rcases le_or_gt z (-3 / 2) with hz1 | hz1
    · rw [mixedGInv_of_le_neg_three_halves hz1]
      exact ⟨by linarith [hz.1], by linarith⟩
    · rcases le_or_gt z (1 / 2) with hz2 | hz2
      · rw [mixedGInv_of_Icc ⟨hz1.le, hz2⟩]
        exact ⟨by linarith, by linarith⟩
      · rw [mixedGInv_of_ge_one_half hz2.le]
        exact ⟨by linarith, by linarith [hz.2]⟩
  have hleft := hinj.leftInvOn_invFunOn hmem
  change Function.invFunOn (fun x ↦ x - mixedT x) (Set.Icc (-2) 2)
    (mixedGInv z - mixedT (mixedGInv z)) = mixedGInv z at hleft
  rw [sub_mixedT_mixedGInv] at hleft
  exact hleft.symm

/-- Functional-equation and involution properties for $F(x) = -\mathrm{mixedGInv}(2x)$ and
$\varphi = \mathrm{freezingAssocMap}(F)$: $F$ solves $F(x + F(x)) = -F(x)$ globally on $\mathbb{R}$
and as a domain-invariant solution on $[-1, 1]$, $\varphi$ is an involution on $[-1, 1]$,
$\varphi([-1, -3/4]) = [1/4, 1]$, and $\varphi([-3/4, 1/4]) = [-3/4, 1/4]$. -/
theorem mixedFreezingF_and_involution_spec :
    let F : ℝ → ℝ := fun x ↦ -mixedGInv (2 * x)
    let φ : ℝ → ℝ := freezingAssocMap F
    IsFreezingEq F ∧
      IsFreezingEqOn F (Set.Icc (-1) 1) ∧
      IsInvolutionOn φ (Set.Icc (-1) 1) ∧
      φ '' Set.Icc (-1) (-3 / 4) = Set.Icc (1 / 4) 1 ∧
      φ '' Set.Icc (-3 / 4) (1 / 4) = Set.Icc (-3 / 4) (1 / 4) := by
  intro F φ
  have hφ_lo : ∀ x ≤ (-3 / 4 : ℝ), φ x = -3 * x - 2 := fun x hx ↦ by
    dsimp only [φ, F]
    rw [freezingAssocMap_apply, mixedGInv_of_le_neg_three_halves (by linarith)]
    ring
  have hφ_mid : ∀ x ∈ Set.Icc (-3 / 4 : ℝ) (1 / 4), φ x = -x - 1 / 2 := fun x hx ↦ by
    dsimp only [φ, F]
    rw [freezingAssocMap_apply, mixedGInv_of_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    ring
  have hφ_hi : ∀ x : ℝ, 1 / 4 ≤ x → φ x = -(1 / 3) * x - 2 / 3 := fun x hx ↦ by
    dsimp only [φ, F]
    rw [freezingAssocMap_apply, mixedGInv_of_ge_one_half (by linarith)]
    ring
  have hφ_invol_all : ∀ x : ℝ, φ (φ x) = x := fun x ↦ by
    rcases le_or_gt x (-3 / 4) with hx1 | hx1
    · have h1 := hφ_lo x hx1
      rw [h1, hφ_hi (-3 * x - 2) (by linarith)]
      ring
    · rcases le_or_gt x (1 / 4) with hx2 | hx2
      · have h1 := hφ_mid x ⟨hx1.le, hx2⟩
        rw [h1, hφ_mid (-x - 1 / 2) ⟨by linarith, by linarith⟩]
        ring
      · have h1 := hφ_hi x hx2.le
        rw [h1, hφ_lo (-(1 / 3) * x - 2 / 3) (by linarith)]
        ring
  have hGlobal : IsFreezingEq F := by
    rw [isFreezingEq_iff]
    intro x
    have h := hφ_invol_all x
    dsimp only [φ] at h
    rw [freezingAssocMap_apply, freezingAssocMap_apply] at h
    linarith
  have hMaps : Set.MapsTo φ (Set.Icc (-1) 1) (Set.Icc (-1) 1) := by
    intro x hx
    rcases le_or_gt x (-3 / 4) with hx1 | hx1
    · rw [hφ_lo x hx1]; exact ⟨by linarith, by linarith [hx.1]⟩
    · rcases le_or_gt x (1 / 4) with hx2 | hx2
      · rw [hφ_mid x ⟨hx1.le, hx2⟩]; exact ⟨by linarith, by linarith⟩
      · rw [hφ_hi x hx2.le]; exact ⟨by linarith [hx.2], by linarith⟩
  have hInv : IsInvolutionOn φ (Set.Icc (-1) 1) := ⟨hMaps, fun x _ ↦ hφ_invol_all x⟩
  have hOn : IsFreezingEqOn F (Set.Icc (-1) 1) :=
    isFreezingEqOn_iff_isInvolutionOn_freezingAssocMap.mpr hInv
  refine ⟨hGlobal, hOn, hInv, ?_, ?_⟩
  · ext y
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      rw [hφ_lo x hx2]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨-(1 / 3) * y - 2 / 3, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hφ_lo (-(1 / 3) * y - 2 / 3) (by linarith)]
      ring
  · ext y
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hφ_mid x hx]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨-y - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hφ_mid (-y - 1 / 2) ⟨by linarith, by linarith⟩]
      ring

/-- Explicit piecewise-linear formulas for `mixedStdDev` and `mixedMeanVel` across all
five space-time regions inside $\{ (x, t) \mid t \le 1/2,\, t \le 1 - |x|/2 \}$. -/
theorem mixedStdDev_and_mixedMeanVel_five_regions {x t : ℝ}
    (ht_half : t ≤ 1 / 2) (ht_bd : t ≤ 1 - |x| / 2) :
    ((x + 3 / 2 ≤ t ∧ t ≤ -x - 1 / 2) →
      mixedStdDev (x, t) = (2 / 3) * x - (4 / 3) * t + 4 / 3 ∧
      mixedMeanVel (x, t) = (4 / 3) * x - (2 / 3) * t + 2 / 3) ∧
    ((x - 1 / 2 ≤ t ∧ t ≤ x + 3 / 2 ∧ t ≤ -x - 1 / 2) →
      mixedStdDev (x, t) = (1 / 6) * x - (5 / 6) * t + 7 / 12 ∧
      mixedMeanVel (x, t) = (5 / 6) * x - (1 / 6) * t - 1 / 12) ∧
    ((x - 1 / 2 ≤ t ∧ t ≤ x + 3 / 2 ∧ -x - 1 / 2 ≤ t ∧ t ≤ -x + 3 / 2) →
      mixedStdDev (x, t) = 1 / 2 - t ∧
      mixedMeanVel (x, t) = x) ∧
    ((t ≤ x - 1 / 2 ∧ -x - 1 / 2 ≤ t ∧ t ≤ -x + 3 / 2) →
      mixedStdDev (x, t) = -(1 / 6) * x - (5 / 6) * t + 7 / 12 ∧
      mixedMeanVel (x, t) = (5 / 6) * x + (1 / 6) * t + 1 / 12) ∧
    ((-x + 3 / 2 ≤ t ∧ t ≤ x - 1 / 2) →
      mixedStdDev (x, t) = -(2 / 3) * x - (4 / 3) * t + 4 / 3 ∧
      mixedMeanVel (x, t) = (4 / 3) * x + (2 / 3) * t - 2 / 3) := by
  have ht_le : t ≤ mixedT x := by
    rw [mixedT_eq_min]
    exact le_min ht_half ht_bd
  obtain ⟨hσ, hμ⟩ := mixedStdDev_and_mixedMeanVel_of_le_mixedT ht_le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rw [hσ, hμ, mixedWaveProfile_of_le_neg_three_halves (by linarith),
      mixedWaveProfile_of_ge_one_half (by linarith)]
    exact ⟨by ring, by ring⟩
  · rintro ⟨h1, h2, h3⟩
    rw [hσ, hμ, mixedWaveProfile_of_Icc ⟨by linarith, by linarith⟩,
      mixedWaveProfile_of_ge_one_half (by linarith)]
    exact ⟨by ring, by ring⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [hσ, hμ, mixedWaveProfile_of_Icc ⟨by linarith, by linarith⟩,
      mixedWaveProfile_of_Icc ⟨by linarith, by linarith⟩]
    exact ⟨by ring, by ring⟩
  · rintro ⟨h1, h2, h3⟩
    rw [hσ, hμ, mixedWaveProfile_of_ge_one_half (by linarith),
      mixedWaveProfile_of_Icc ⟨by linarith, by linarith⟩]
    exact ⟨by ring, by ring⟩
  · rintro ⟨h1, h2⟩
    rw [hσ, hμ, mixedWaveProfile_of_ge_one_half (by linarith),
      mixedWaveProfile_of_le_neg_three_halves (by linarith)]
    exact ⟨by ring, by ring⟩

/-- Initial-time ($t = 0$) piecewise-linear formulas for `mixedStdDev` and `mixedMeanVel`
across all five subintervals of $[-2, 2]$. -/
theorem mixedStdDev_and_mixedMeanVel_zero_five_regions {x : ℝ} (hx : |x| ≤ 2) :
    (x ≤ -3 / 2 →
      mixedStdDev (x, 0) = (2 / 3) * x + 4 / 3 ∧ mixedMeanVel (x, 0) = (4 / 3) * x + 2 / 3) ∧
    ((-3 / 2 ≤ x ∧ x ≤ -1 / 2) →
      mixedStdDev (x, 0) = (1 / 6) * x + 7 / 12 ∧ mixedMeanVel (x, 0) = (5 / 6) * x - 1 / 12) ∧
    ((-1 / 2 ≤ x ∧ x ≤ 1 / 2) →
      mixedStdDev (x, 0) = 1 / 2 ∧ mixedMeanVel (x, 0) = x) ∧
    ((1 / 2 ≤ x ∧ x ≤ 3 / 2) →
      mixedStdDev (x, 0) = -(1 / 6) * x + 7 / 12 ∧ mixedMeanVel (x, 0) = (5 / 6) * x + 1 / 12) ∧
    (3 / 2 ≤ x →
      mixedStdDev (x, 0) = -(2 / 3) * x + 4 / 3 ∧ mixedMeanVel (x, 0) = (4 / 3) * x - 2 / 3) := by
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ :=
    mixedStdDev_and_mixedMeanVel_five_regions (x := x) (t := 0) (by norm_num) (by linarith)
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hσ, hμ⟩ := hr1 ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hσ, hμ⟩ := hr2 ⟨by linarith, by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hσ, hμ⟩ := hr3 ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact ⟨by linarith, hμ⟩
  · obtain ⟨hσ, hμ⟩ := hr4 ⟨by linarith, by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hσ, hμ⟩ := hr5 ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩

/-- `mixedWaveProfile` is strictly increasing on `ℝ`. -/
theorem strictMono_mixedWaveProfile : StrictMono mixedWaveProfile := by
  intro z₁ z₂ hlt
  rcases le_or_gt z₂ (-3 / 2) with h2 | h2
  · rw [mixedWaveProfile_of_le_neg_three_halves (hlt.le.trans h2),
      mixedWaveProfile_of_le_neg_three_halves h2]
    linarith
  · rcases le_or_gt z₂ (1 / 2) with h2' | h2'
    · rw [mixedWaveProfile_of_Icc ⟨h2.le, h2'⟩]
      rcases le_or_gt z₁ (-3 / 2) with h1 | h1
      · rw [mixedWaveProfile_of_le_neg_three_halves h1]; linarith
      · rw [mixedWaveProfile_of_Icc ⟨h1.le, hlt.le.trans h2'⟩]; linarith
    · rw [mixedWaveProfile_of_ge_one_half h2'.le]
      rcases le_or_gt z₁ (-3 / 2) with h1 | h1
      · rw [mixedWaveProfile_of_le_neg_three_halves h1]; linarith
      · rcases le_or_gt z₁ (1 / 2) with h1' | h1'
        · rw [mixedWaveProfile_of_Icc ⟨h1.le, h1'⟩]; linarith
        · rw [mixedWaveProfile_of_ge_one_half h1'.le]; linarith

private theorem continuous_mixedT : Continuous mixedT := by
  have hc : Continuous fun x : ℝ ↦ min (1 / 2 : ℝ) (1 - |x| / 2) := by fun_prop
  exact hc.congr fun x ↦ (mixedT_eq_min x).symm

private theorem continuous_mixedWaveProfile : Continuous mixedWaveProfile := by
  have hc : Continuous fun z : ℝ ↦
      (1 / 2 : ℝ) * min (2 * (z + 1)) (min (z + 1 / 2) ((2 / 3) * (z + 1))) := by fun_prop
  exact hc.congr fun z ↦ by rw [mixedWaveProfile_apply, mixedGInv_eq_min]

private theorem differentiableAt_mixedWaveProfile {z : ℝ} (h1 : z ≠ -3 / 2) (h2 : z ≠ 1 / 2) :
    DifferentiableAt ℝ mixedWaveProfile z := by
  rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
  · refine (differentiableAt_id.add (differentiableAt_const (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt1] with w hw
    exact mixedWaveProfile_of_le_neg_three_halves hw.le
  · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · refine (((differentiableAt_const (1 / 2 : ℝ)).mul differentiableAt_id).add
          (differentiableAt_const (1 / 4 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩] with w hw
      exact mixedWaveProfile_of_Icc (Set.Ioo_subset_Icc_self hw)
    · refine (((differentiableAt_const (1 / 3 : ℝ)).mul differentiableAt_id).add
          (differentiableAt_const (1 / 3 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt2] with w hw
      exact mixedWaveProfile_of_ge_one_half hw.le

private theorem continuous_if_lt_bdry {T : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (hT : Continuous T) (hu : Continuous u) (hv : Continuous v)
    (hbdry : ∀ x : ℝ, u (x, T x) = v (x, T x)) :
    Continuous fun p : ℝ × ℝ ↦ if p.2 < T p.1 then u p else v p := by
  have hle : Continuous fun p : ℝ × ℝ ↦ if p.2 ≤ T p.1 then u p else v p :=
    continuous_if_le continuous_snd (hT.comp continuous_fst) hu.continuousOn hv.continuousOn
      fun p hp ↦ by rcases p with ⟨x, t⟩; dsimp only at hp ⊢; rw [hp]; exact hbdry x
  refine hle.congr fun p ↦ ?_
  rcases p with ⟨x, t⟩
  rcases lt_trichotomy t (T x) with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le, ite_eq_left hlt]
  · rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _)]; exact hbdry x
  · rw [ite_eq_right (not_le_of_gt hgt), ite_eq_right (not_lt_of_gt hgt)]

/-- Local PDE verification on `{p | p.2 < T p.1}` for traveling-wave `if`-cutoff pairs. -/
theorem travelingWave_if_lt_pde {f T : ℝ → ℝ} {σ μ : ℝ × ℝ → ℝ}
    (hT : Continuous T) {x t : ℝ} (ht : t < T x)
    (hf₁ : DifferentiableAt ℝ f (x - t)) (hf₂ : DifferentiableAt ℝ f (-x - t))
    (hσ_eq : ∀ p : ℝ × ℝ, p.2 < T p.1 → σ p = f (p.1 - p.2) + f (-p.1 - p.2))
    (hμ_eq : ∀ p : ℝ × ℝ, p.2 < T p.1 → μ p = f (p.1 - p.2) - f (-p.1 - p.2)) :
    DifferentiableAt ℝ σ (x, t) ∧ DifferentiableAt ℝ μ (x, t) ∧
      deriv (fun s ↦ μ (x, s)) t = -deriv (fun y ↦ σ (y, t)) x ∧
      deriv (fun s ↦ σ (x, s)) t = -deriv (fun y ↦ μ (y, t)) x := by
  obtain ⟨hd_σ, hd_μ, hpde₁, hpde₂⟩ := travelingWave_freezing_pde hf₁ hf₂
  have h_lt : ∀ᶠ p : ℝ × ℝ in nhds (x, t), p.2 < T p.1 :=
    continuousAt_snd.eventually_lt (hT.continuousAt.comp continuousAt_fst) ht
  have h_s : ∀ᶠ s : ℝ in nhds t, s < T x := isOpen_Iio.mem_nhds ht
  have h_y : ∀ᶠ y : ℝ in nhds x, t < T y := continuousAt_const.eventually_lt hT.continuousAt ht
  have h_μs : (fun s ↦ μ (x, s)) =ᶠ[nhds t] fun s ↦ f (x - s) - f (-x - s) :=
    h_s.mono fun s hs ↦ hμ_eq (x, s) hs
  have h_σy : (fun y ↦ σ (y, t)) =ᶠ[nhds x] fun y ↦ f (y - t) + f (-y - t) :=
    h_y.mono fun y hy ↦ hσ_eq (y, t) hy
  have h_σs : (fun s ↦ σ (x, s)) =ᶠ[nhds t] fun s ↦ f (x - s) + f (-x - s) :=
    h_s.mono fun s hs ↦ hσ_eq (x, s) hs
  have h_μy : (fun y ↦ μ (y, t)) =ᶠ[nhds x] fun y ↦ f (y - t) - f (-y - t) :=
    h_y.mono fun y hy ↦ hμ_eq (y, t) hy
  refine ⟨hd_σ.congr_of_eventuallyEq (h_lt.mono fun p hp ↦ hσ_eq p hp),
    hd_μ.congr_of_eventuallyEq (h_lt.mono fun p hp ↦ hμ_eq p hp), ?_, ?_⟩
  · rw [h_μs.deriv_eq, h_σy.deriv_eq]; exact hpde₁
  · rw [h_σs.deriv_eq, h_μy.deriv_eq]; exact hpde₂

/-- Complete specification of mixed progressive/simultaneous freezing on $[-2, 2]$: continuity on
$[-2, 2] \times \mathbb{R}$, nonnegativity, strict positivity iff $t < \mathrm{mixedT}(x)$, first
freezing time $\inf \{t \ge 0 \mid \sigma(x, t) = 0\} = \mathrm{mixedT}(x)$, terminal velocity
$\mu(x, \mathrm{mixedT}(x)) = x$, and direct verification of the freezing PDE system on the open
interiors of all five space-time regions in $(-2, 2) \times \mathbb{R}$ where $\sigma > 0$. -/
theorem mixedStdDev_and_mixedMeanVel_spec :
    ContinuousOn mixedStdDev (Set.Icc (-2) 2 ×ˢ Set.univ) ∧
      ContinuousOn mixedMeanVel (Set.Icc (-2) 2 ×ˢ Set.univ) ∧
      (∀ x ∈ Set.Icc (-2) 2, ∀ t : ℝ, 0 ≤ mixedStdDev (x, t)) ∧
      (∀ x ∈ Set.Icc (-2) 2, ∀ t : ℝ, 0 < mixedStdDev (x, t) ↔ t < mixedT x) ∧
      (∀ x ∈ Set.Icc (-2) 2,
        ({t : ℝ | 0 ≤ t ∧ mixedStdDev (x, t) = 0}).Nonempty ∧
        BddBelow {t : ℝ | 0 ≤ t ∧ mixedStdDev (x, t) = 0} ∧
        sInf {t : ℝ | 0 ≤ t ∧ mixedStdDev (x, t) = 0} = mixedT x ∧
        mixedMeanVel (x, mixedT x) = x) ∧
      (∀ x ∈ Set.Ioo (-2) 2, ∀ t : ℝ, t < mixedT x →
        ((x + 3 / 2 < t ∧ t < -x - 1 / 2) ∨
          (x - 1 / 2 < t ∧ t < x + 3 / 2 ∧ t < -x - 1 / 2) ∨
          (x - 1 / 2 < t ∧ t < x + 3 / 2 ∧ -x - 1 / 2 < t ∧ t < -x + 3 / 2) ∨
          (t < x - 1 / 2 ∧ -x - 1 / 2 < t ∧ t < -x + 3 / 2) ∨
          (-x + 3 / 2 < t ∧ t < x - 1 / 2)) →
        DifferentiableAt ℝ mixedStdDev (x, t) ∧
        DifferentiableAt ℝ mixedMeanVel (x, t) ∧
        deriv (fun s ↦ mixedMeanVel (x, s)) t = -deriv (fun y ↦ mixedStdDev (y, t)) x ∧
        deriv (fun s ↦ mixedStdDev (x, s)) t = -deriv (fun y ↦ mixedMeanVel (y, t)) x) := by
  have hf₁ : Continuous fun p : ℝ × ℝ ↦ mixedWaveProfile (p.1 - p.2) :=
    continuous_mixedWaveProfile.comp (continuous_fst.sub continuous_snd)
  have hf₂ : Continuous fun p : ℝ × ℝ ↦ mixedWaveProfile (-p.1 - p.2) :=
    continuous_mixedWaveProfile.comp (continuous_fst.neg.sub continuous_snd)
  have hσ_cont_all : Continuous mixedStdDev :=
    (continuous_if_lt_bdry continuous_mixedT (hf₁.add hf₂) continuous_const
      fun x ↦ (mixedWaveProfile_boundary_sum_and_sub x).1).congr fun p ↦ rfl
  have hμ_cont_all : Continuous mixedMeanVel :=
    (continuous_if_lt_bdry continuous_mixedT (hf₁.sub hf₂) continuous_fst
      fun x ↦ (mixedWaveProfile_boundary_sum_and_sub x).2).congr fun p ↦ rfl
  have hσ_pos_iff : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ t : ℝ, 0 < mixedStdDev (x, t) ↔ t < mixedT x := by
    intro x _ t
    rcases lt_or_ge t (mixedT x) with hlt | hge
    · refine ⟨fun _ ↦ hlt, fun _ ↦ ?_⟩
      rw [mixedStdDev_of_lt (p := (x, t)) hlt]
      linarith [strictMono_mixedWaveProfile (show x - mixedT x < x - t by linarith),
        strictMono_mixedWaveProfile (show -x - mixedT x < -x - t by linarith),
        (mixedWaveProfile_boundary_sum_and_sub x).1]
    · rw [mixedStdDev_of_ge (p := (x, t)) hge]
      exact ⟨fun h0 ↦ (lt_irrefl (0 : ℝ) h0).elim, fun hlt ↦ (not_lt_of_ge hge hlt).elim⟩
  have hσ_nonneg : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ t : ℝ, 0 ≤ mixedStdDev (x, t) := fun x hx t ↦ by
    rcases lt_or_ge t (mixedT x) with hlt | hge
    · exact ((hσ_pos_iff x hx t).mpr hlt).le
    · rw [mixedStdDev_of_ge (p := (x, t)) hge]
  refine ⟨hσ_cont_all.continuousOn, hμ_cont_all.continuousOn, hσ_nonneg, hσ_pos_iff, ?_, ?_⟩
  · intro x hx
    have hTx_nonneg : 0 ≤ mixedT x := by
      rw [mixedT_eq_min]; exact le_min (by norm_num) (by linarith [abs_le.mpr hx])
    have hTx_mem : mixedT x ∈ {t : ℝ | 0 ≤ t ∧ mixedStdDev (x, t) = 0} :=
      ⟨hTx_nonneg, mixedStdDev_of_ge (p := (x, mixedT x)) le_rfl⟩
    have h_least : IsLeast {t : ℝ | 0 ≤ t ∧ mixedStdDev (x, t) = 0} (mixedT x) :=
      ⟨hTx_mem, fun t ⟨_, ht0⟩ ↦ by
        by_contra hnot; linarith [(hσ_pos_iff x hx t).mpr (lt_of_not_ge hnot)]⟩
    exact ⟨⟨mixedT x, hTx_mem⟩, ⟨0, fun _ ht ↦ ht.1⟩, h_least.csInf_eq,
      mixedMeanVel_of_ge (p := (x, mixedT x)) le_rfl⟩
  · intro x _ t ht hreg
    have hne : (x - t ≠ -3 / 2 ∧ x - t ≠ 1 / 2) ∧ (-x - t ≠ -3 / 2 ∧ -x - t ≠ 1 / 2) := by
      rcases hreg with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact travelingWave_if_lt_pde continuous_mixedT ht
      (differentiableAt_mixedWaveProfile hne.1.1 hne.1.2)
      (differentiableAt_mixedWaveProfile hne.2.1 hne.2.2)
      (fun _ hp ↦ mixedStdDev_of_lt hp) (fun _ hp ↦ mixedMeanVel_of_lt hp)

end MixedExample

end Papers.arxiv_2205_03141
