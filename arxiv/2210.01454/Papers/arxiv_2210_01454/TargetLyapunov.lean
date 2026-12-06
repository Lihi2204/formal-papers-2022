module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Cenk Demir, Miroslav Krstic,
   "Event-Triggered Safe Stabilizing Boundary Control for the Stefan PDE System with Actuator
   Dynamics", arXiv:2210.01454 (v1), https://arxiv.org/abs/2210.01454. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01454.BacksteppingKernels
public import Papers.arxiv_2210_01454.ControlAndTriggering

import PaperLib.Analysis.PDE.OnePhaseStefan.MaximumPrinciple
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge

/-!
# Target PDE-ODE System and Lyapunov Dissipation Analysis

Formalizes the time-dependent PDE-ODE target system (`\eqref{tarPDE}`–`\eqref{tarODE}`) from
Section III-B and the target Lyapunov functional $V(t)$ together with its exact time derivative and
dissipation inequality (`\eqref{app:lyap}`–`\eqref{app:dotV2}`) from Section IV-B of Koga, Demir,
and Krstic (`arXiv:2210.01454v1`) along classical solutions `PDE.IsOnePhaseStefanSolution` of the
one-phase Stefan free-boundary problem, under standard Lean axioms.

## Main declarations

* Space-time target profiles and continuity: `stefanTargetW`, `stefanTargetWX`,
  `continuousOn_stefanTargetW_slice`, `continuousOn_stefanTargetW`, `continuousOn_stefanTargetWX`,
  `hasDerivWithinAt_stefanTargetW_space`, `hasDerivAt_stefanTargetW_space`,
  `hasDerivAt_stefanTargetWX_space`.
* Target PDE-ODE equations (`\eqref{tarPDE}`–`\eqref{tarODE}`): `stefanTargetW_interface_eq`,
  `hasDerivWithinAt_stefanRefError_target`, `hasDerivAt_stefanRefError_target`,
  `stefanTargetWX_zero_eq_tarBC2`, `hasDerivAt_stefanTargetW_time`,
  `exists_stefanTargetW_derivatives`.
* Target Lyapunov functional and dissipation (`\eqref{app:lyap}`–`\eqref{app:dotV2}`):
  `stefanTargetLyapunov`, `stefanTargetLyapunov_nonneg`, `continuousOn_stefanTargetLyapunov`,
  `stefanTargetGrowthA`, `stefanTargetGrowthA_pos`, `stefanTargetDecayB`, `stefanTargetDecayB_pos`,
  `stefanTargetEpsStar`, `stefanTargetEpsStar_pos`, `stefanTargetEpsStar_le_sqrt_div`,
  `hasDerivAt_stefanTargetLyapunov`, `hasDerivAt_stefanTargetLyapunov_le`,
  `deriv_stefanTargetLyapunov_le`, `exists_epsStar_stefanTargetLyapunov_deriv_le`.

## Source correspondence

Labels refer to `tex/{ControlDesign,Analysis}.tex`
(`arXiv:2210.01454v1`): `\label{tarPDE}`, `\label{tarODE}`
(`ControlDesign.tex`); `\label{app:lyap}`, `\label{app:dotV2}` (`Analysis.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_01454

open Filter MeasureTheory PDE Set intervalIntegral
open scoped Topology

/-! ### 1. Space-Time Target Field, Spatial Derivative Profile, and Joint Continuity -/

section TargetProfiles

/-- Space-time target PDE field $w(x, t) =
\mathrm{stefanBackstepFwd}(\alpha, \beta, c_1, \varepsilon, s(t), h(\cdot, t), X(t))(x)$. -/
noncomputable def stefanTargetW (α β Tm sr c₁ ε : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (x t : ℝ) : ℝ :=
  stefanBackstepFwd α β c₁ ε (s t) (fun y ↦ stefanTempOffset Tm T y t) (stefanRefError sr s t) x
theorem stefanTargetW_def (α β Tm sr c₁ ε : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    stefanTargetW α β Tm sr c₁ ε T s = fun x t ↦ stefanBackstepFwd α β c₁ ε (s t)
      (fun y ↦ stefanTempOffset Tm T y t) (stefanRefError sr s t) x := rfl
@[simp, grind =] theorem stefanTargetW_apply (α β Tm sr c₁ ε : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (x t : ℝ) : stefanTargetW α β Tm sr c₁ ε T s x t = stefanBackstepFwd α β c₁ ε (s t)
      (fun y ↦ stefanTempOffset Tm T y t) (stefanRefError sr s t) x := rfl

/-- Space-time first spatial derivative profile $w_x(x, t) = \mathrm{stefanBackstepFwdX}(\alpha,
\beta, c_1, \varepsilon, s(t), h(\cdot, t), T_x(\cdot, t), X(t))(x)$ of `stefanTargetW`. -/
noncomputable def stefanTargetWX (α β Tm sr c₁ ε : ℝ) (T Tx : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  stefanBackstepFwdX α β c₁ ε (s t) (fun y ↦ stefanTempOffset Tm T y t) (fun y ↦ Tx y t)
    (stefanRefError sr s t) x
theorem stefanTargetWX_def (α β Tm sr c₁ ε : ℝ) (T Tx : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    stefanTargetWX α β Tm sr c₁ ε T Tx s = fun x t ↦ stefanBackstepFwdX α β c₁ ε (s t)
      (fun y ↦ stefanTempOffset Tm T y t) (fun y ↦ Tx y t) (stefanRefError sr s t) x := rfl
@[simp, grind =] theorem stefanTargetWX_apply (α β Tm sr c₁ ε : ℝ) (T Tx : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (x t : ℝ) : stefanTargetWX α β Tm sr c₁ ε T Tx s x t = stefanBackstepFwdX α β c₁ ε (s t)
      (fun y ↦ stefanTempOffset Tm T y t) (fun y ↦ Tx y t) (stefanRefError sr s t) x := rfl

private lemma eq_of_hasDerivWithinAt_Icc {f : ℝ → ℝ} {a b x d₁ d₂ : ℝ} (hab : a < b)
    (hx : x ∈ Icc a b) (h₁ : HasDerivWithinAt f d₁ (Icc a b) x)
    (h₂ : HasDerivWithinAt f d₂ (Icc a b) x) : d₁ = d₂ :=
  (h₁.derivWithin (uniqueDiffOn_Icc hab x hx)).symm.trans
    (h₂.derivWithin (uniqueDiffOn_Icc hab x hx))

private lemma integral_sub_left_of_continuousOn {g : ℝ → ℝ} (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (hg : ContinuousOn g (Icc a c)) :
    (∫ y in a..c, g y) - (∫ y in a..b, g y) = ∫ y in b..c, g y := by
  have h1 := (hg.mono (Icc_subset_Icc_right hbc)).intervalIntegrable_of_Icc (μ := volume) hab
  have h2 := (hg.mono (Icc_subset_Icc_left hab)).intervalIntegrable_of_Icc (μ := volume) hbc
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma abs_integral_le_mul_sub {g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hM : ∀ y ∈ Icc a b, |g y| ≤ M) : |∫ y in a..b, g y| ≤ M * (b - a) := by
  rw [← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const (f := g) (a := a) (b := b) (C := M) fun y hy ↦ by
    rw [uIoc_of_le hab] at hy; simpa only [Real.norm_eq_abs] using hM y ⟨hy.1.le, hy.2⟩
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hb

private lemma exists_clamped_slab_box {s : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t₁ u : ℝ} (htu : t₁ ≤ u)
    (hs : ContinuousOn s (Icc t₁ u)) (hs_nn : ∀ τ ∈ Icc t₁ u, 0 ≤ s τ)
    (hf : ContinuousOn (Function.uncurry f) (stefanSlab s t₁ u)) :
    ∃ B : ℝ, 0 ≤ B ∧ MapsTo s (Icc t₁ u) (Icc 0 B) ∧
      ContinuousOn (Function.uncurry fun y τ ↦ f (max 0 (min y (s τ))) τ)
        (Icc 0 B ×ˢ Icc t₁ u) := by
  obtain ⟨tmax, _, htmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₁, left_mem_Icc.mpr htu⟩ hs
  refine ⟨max 0 (s tmax), le_max_left 0 _,
    fun τ hτ ↦ ⟨hs_nn τ hτ, (isMaxOn_iff.mp htmax τ hτ).trans (le_max_right 0 _)⟩, ?_⟩
  have hs_snd : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2) (Icc 0 (max 0 (s tmax)) ×ˢ Icc t₁ u) :=
    hs.comp continuousOn_snd mapsTo_snd_prod
  exact hf.comp ((continuousOn_const.sup (continuousOn_fst.inf hs_snd)).prodMk continuousOn_snd)
    fun p hp ↦ ⟨hp.2, le_max_left _ _, max_le (hs_nn p.2 hp.2) (min_le_right _ _)⟩

private lemma continuousOn_slab_shift_integral {K s : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (hK : Continuous K) (hs : ContinuousOn s (Icc t₁ t₂))
    (hs_nn : ∀ t ∈ Icc t₁ t₂, 0 ≤ s t)
    (hu : ContinuousOn (Function.uncurry u) (stefanSlab s t₁ t₂)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in p.1..(s p.2), K (p.1 - y) * u y p.2)
      (stefanSlab s t₁ t₂) := by
  obtain ⟨B, _, hs_mem, huc⟩ := exists_clamped_slab_box ht hs hs_nn hu
  refine ((continuousOn_volterra_shift_prod hK.continuousOn huc hs hs_mem).mono
    fun p (hp : p ∈ stefanSlab s t₁ t₂) ↦ ⟨⟨hp.2.1, hp.2.2.trans (hs_mem hp.1).2⟩, hp.1⟩).congr
    fun ⟨x, τ⟩ hp ↦ integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hp.2.2] at hy; dsimp only; rw [min_eq_left hy.2, max_eq_right (hp.2.1.trans hy.1)]

private lemma continuousOn_slab_upper_integral {s : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t₁ u : ℝ}
    (htu : t₁ ≤ u) (hs : ContinuousOn s (Icc t₁ u)) (hs_nn : ∀ τ ∈ Icc t₁ u, 0 ≤ s τ)
    (hf : ContinuousOn (Function.uncurry f) (stefanSlab s t₁ u)) :
    ContinuousOn (fun τ ↦ ∫ y in (0 : ℝ)..(s τ), f y τ) (Icc t₁ u) := by
  obtain ⟨B, h0B, hs_mem, hfc⟩ := exists_clamped_slab_box htu hs hs_nn hf
  refine (continuousOn_integral_upper_of_continuousOn hfc ⟨le_rfl, h0B⟩ hs hs_mem).congr
    fun τ hτ ↦ integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le (hs_nn τ hτ)] at hy; rw [min_eq_left hy.2, max_eq_right hy.1]

private lemma continuousOn_retracted_slab_integral {s : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {t₁ u δ₀ : ℝ} (htu : t₁ ≤ u) (hδ₀ : 0 ≤ δ₀) (hs : ContinuousOn s (Icc t₁ u))
    (h2δ₀ : ∀ τ ∈ Icc t₁ u, 2 * δ₀ ≤ s τ)
    (hf : ContinuousOn (Function.uncurry f) (stefanSlab s t₁ u)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ y in q.1..(s q.2 - q.1), f y q.2) (Icc 0 δ₀ ×ˢ Icc t₁ u) := by
  obtain ⟨B, _, hs_mem, hfc⟩ :=
    exists_clamped_slab_box htu hs (fun τ hτ ↦ by linarith [h2δ₀ τ hτ]) hf
  let fc : ℝ → ℝ → ℝ := fun y τ ↦ f (max 0 (min y (s τ))) τ
  have hvol : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in p.1..(s p.2), fc y p.2) (Icc 0 B ×ˢ Icc t₁ u) :=
    (continuousOn_volterra_shift_prod (K := fun _ ↦ (1 : ℝ)) continuousOn_const hfc hs hs_mem).congr
      fun ⟨_, _⟩ _ ↦ integral_congr fun _ _ ↦ (one_mul _).symm
  have hm1 : MapsTo (fun q : ℝ × ℝ ↦ q) (Icc 0 δ₀ ×ˢ Icc t₁ u) (Icc 0 B ×ˢ Icc t₁ u) :=
    fun ⟨d, τ⟩ ⟨hd, hτ⟩ ↦ ⟨⟨hd.1, by linarith [hd.2, h2δ₀ τ hτ, (hs_mem hτ).2]⟩, hτ⟩
  have hm2 : MapsTo (fun q : ℝ × ℝ ↦ (s q.2 - q.1, q.2))
      (Icc 0 δ₀ ×ˢ Icc t₁ u) (Icc 0 B ×ˢ Icc t₁ u) :=
    fun ⟨d, τ⟩ ⟨hd, hτ⟩ ↦ ⟨⟨by linarith [hd.2, h2δ₀ τ hτ], by linarith [hd.1, (hs_mem hτ).2]⟩, hτ⟩
  refine ((hvol.comp continuousOn_id hm1).sub (hvol.comp
    (((hs.comp continuousOn_snd mapsTo_snd_prod).sub continuousOn_fst).prodMk continuousOn_snd)
      hm2)).congr fun ⟨d, τ⟩ ⟨hd, hτ⟩ ↦ ?_
  have hsub := integral_sub_left_of_continuousOn (g := fun y ↦ fc y τ) d (s τ - d) (s τ)
    (by linarith [hd.2, h2δ₀ τ hτ]) (by linarith [hd.1])
    (hfc.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦
      ⟨⟨hd.1.trans hy.1, hy.2.trans (hs_mem hτ).2⟩, hτ⟩)
  have hcongr : (∫ y in d..(s τ - d), f y τ) = ∫ y in d..(s τ - d), fc y τ :=
    integral_congr fun y hy ↦ by
      rw [uIcc_of_le (by linarith [hd.2, h2δ₀ τ hτ])] at hy; dsimp only [fc]
      rw [min_eq_left (by linarith [hd.1, hy.2]), max_eq_right (hd.1.trans hy.1)]
  dsimp only [Function.comp_apply, id_eq, Pi.sub_apply]; linarith

/-- Spatial slice continuity of `stefanTargetW` on $[0, s(t)]$ at $t \ge 0$. -/
theorem continuousOn_stefanTargetW_slice
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ stefanTargetW α β Tm sr c₁ ε T s x t) (Icc 0 (s t)) := by
  simp_rw [stefanTargetW_apply]
  exact continuousOn_stefanBackstepFwd α β c₁ ε (hsol.s_nonneg ht)
    ((hsol.continuousOn_T_slice ht).sub continuousOn_const) (stefanRefError sr s t)

/-- Joint space-time continuity of `stefanTargetW` on `stefanClosedDomain s` (including $t = 0$). -/
theorem continuousOn_stefanTargetW
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) :
    ContinuousOn (Function.uncurry (stefanTargetW α β Tm sr c₁ ε T s)) (stefanClosedDomain s) := by
  rintro ⟨x₀, t₀⟩ hp₀
  set b : ℝ := t₀ + 1
  have ht₀_lt : t₀ < b := by dsimp [b]; linarith
  have hs_Icc : ContinuousOn s (Icc 0 b) := hsol.continuousOn_s.mono Icc_subset_Ici_self
  have hh_slab : ContinuousOn (Function.uncurry (stefanTempOffset Tm T)) (stefanSlab s 0 b) :=
    (hsol.continuousOn_T.mono (stefanSlab_subset_stefanClosedDomain le_rfl)).sub continuousOn_const
  have hint_slab := continuousOn_slab_shift_integral (hp₀.1.trans ht₀_lt.le)
    (continuous_stefanFwdKernel c₁ β ε) hs_Icc (fun t ht ↦ hsol.s_nonneg ht.1) hh_slab
  have hs_slab : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2) (stefanSlab s 0 b) :=
    hs_Icc.comp continuousOn_snd fun _ hp ↦ hp.1
  have hbnd_slab := (((continuous_stefanFwdKernel c₁ β ε).continuousOn.comp
    (continuousOn_fst.sub hs_slab) fun _ _ ↦ mem_univ _).mul (hs_slab.sub
      (continuousOn_const : ContinuousOn (fun _ ↦ sr) _)))
  have hw_slab : ContinuousOn (Function.uncurry (stefanTargetW α β Tm sr c₁ ε T s))
      (stefanSlab s 0 b) :=
    ((hh_slab.sub (hint_slab.const_mul (β / α))).sub hbnd_slab).congr fun ⟨_, _⟩ _ ↦ rfl
  exact (hw_slab (x₀, t₀) ⟨⟨hp₀.1, ht₀_lt.le⟩, hp₀.2⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨univ ×ˢ Iio b, isOpen_univ.prod isOpen_Iio, ⟨trivial, ht₀_lt⟩,
      fun _ ⟨hp_open, hp_dom⟩ ↦ ⟨⟨hp_dom.1, hp_open.2.le⟩, hp_dom.2⟩⟩)

/-- Joint continuity of `stefanTargetWX` on `stefanPosTimeDomain s` under continuous flux $q_c$. -/
theorem continuousOn_stefanTargetWX
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T Tx : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) (hq : ContinuousOn qc (Ioi 0))
    (hTx : ∀ t > 0, ∀ x ∈ Icc 0 (s t), HasDerivWithinAt (fun y ↦ T y t) (Tx x t) (Icc 0 (s t)) x) :
    ContinuousOn (Function.uncurry (stefanTargetWX α β Tm sr c₁ ε T Tx s))
      (stefanPosTimeDomain s) := by
  obtain ⟨Tx₀, _, _, hTx₀_pos, _, _, _, _, hTx₀_rel, _, _⟩ :=
    hsol.exists_derivatives_of_continuousOn_q hq
  have hTx_pos : ContinuousOn (Function.uncurry Tx) (stefanPosTimeDomain s) :=
    hTx₀_pos.congr fun ⟨x, t⟩ ⟨ht, hx⟩ ↦
      eq_of_hasDerivWithinAt_Icc (hsol.s_pos ht.le) hx (hTx t ht x hx) (hTx₀_rel t ht x hx)
  rintro ⟨x₀, t₀⟩ hp₀
  set a : ℝ := t₀ / 2; set b : ℝ := t₀ + 1
  have ha_pos : 0 < a := half_pos hp₀.1
  have ht₀_a : a < t₀ := half_lt_self hp₀.1
  have ht₀_b : t₀ < b := by dsimp [b]; linarith
  have hs_Icc := hsol.continuousOn_s.mono fun t (ht : t ∈ Icc a b) ↦ ha_pos.le.trans ht.1
  have hh_slab : ContinuousOn (Function.uncurry (stefanTempOffset Tm T)) (stefanSlab s a b) :=
    (hsol.continuousOn_T.mono (stefanSlab_subset_stefanClosedDomain ha_pos.le)).sub
      continuousOn_const
  have hint_slab : ContinuousOn
      (fun p : ℝ × ℝ ↦ ∫ y in p.1..(s p.2), stefanTempOffset Tm T y p.2) (stefanSlab s a b) :=
    (continuousOn_slab_shift_integral (ht₀_a.trans ht₀_b).le
      (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
      hs_Icc (fun t ht ↦ hsol.s_nonneg (ha_pos.le.trans ht.1)) hh_slab).congr
      fun _ _ ↦ integral_congr fun _ _ ↦ (one_mul _).symm
  have hs_slab : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2) (stefanSlab s a b) :=
    hs_Icc.comp continuousOn_snd fun _ hp ↦ hp.1
  have hwx_slab : ContinuousOn (Function.uncurry (stefanTargetWX α β Tm sr c₁ ε T Tx s))
      (stefanSlab s a b) :=
    ((((hTx_pos.mono (stefanSlab_subset_stefanPosTimeDomain ha_pos)).sub
      (hh_slab.const_mul (β * ε / α))).sub (hint_slab.const_mul (c₁ / α))).sub
      ((hs_slab.sub continuousOn_const).const_mul (c₁ / β))).congr fun ⟨_, _⟩ _ ↦ rfl
  exact (hwx_slab (x₀, t₀) ⟨⟨ht₀_a.le, ht₀_b.le⟩, hp₀.2⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨univ ×ˢ Ioo a b, isOpen_univ.prod isOpen_Ioo, ⟨trivial, ht₀_a, ht₀_b⟩,
      fun _ ⟨hp_open, hp_dom⟩ ↦ ⟨⟨hp_open.2.1.le, hp_open.2.2.le⟩, hp_dom.2⟩⟩)

/-- Relative first spatial derivative of `stefanTargetW` within $[0, s(t)]$ ($\beta > 0$). -/
theorem hasDerivWithinAt_stefanTargetW_space
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T Tx : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hβ : 0 < β)
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) {x t : ℝ} (ht : 0 ≤ t)
    (hx : x ∈ Icc 0 (s t)) (hTx : HasDerivWithinAt (fun y ↦ T y t) (Tx x t) (Icc 0 (s t)) x) :
    HasDerivWithinAt (fun y ↦ stefanTargetW α β Tm sr c₁ ε T s y t)
      (stefanTargetWX α β Tm sr c₁ ε T Tx s x t) (Icc 0 (s t)) x := by
  simp_rw [stefanTargetW_apply, stefanTargetWX_apply]
  exact hasDerivWithinAt_stefanBackstepFwd α hβ c₁ ε
    ((hsol.continuousOn_T_slice ht).sub continuousOn_const) (stefanRefError sr s t) hx
    (hTx.sub_const Tm)

/-- Two-sided first spatial derivative of `stefanTargetW` at interior points $x \in (0, s(t))$. -/
theorem hasDerivAt_stefanTargetW_space
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T Tx : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hβ : 0 < β)
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) {x t : ℝ} (ht : 0 ≤ t)
    (hx : x ∈ Ioo 0 (s t)) (hTx : HasDerivAt (fun y ↦ T y t) (Tx x t) x) :
    HasDerivAt (fun y ↦ stefanTargetW α β Tm sr c₁ ε T s y t)
      (stefanTargetWX α β Tm sr c₁ ε T Tx s x t) x :=
  (hasDerivWithinAt_stefanTargetW_space hβ hsol ht (Ioo_subset_Icc_self hx)
    hTx.hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Two-sided second spatial derivative of `stefanTargetW` at interior points $x \in (0, s(t))$. -/
theorem hasDerivAt_stefanTargetWX_space
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T Tx Txx : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) {x t : ℝ} (ht : 0 ≤ t)
    (hx : x ∈ Ioo 0 (s t)) (hTx : HasDerivAt (fun y ↦ T y t) (Tx x t) x)
    (hTxx : HasDerivAt (fun y ↦ Tx y t) (Txx x t) x) :
    HasDerivAt (fun y ↦ stefanTargetWX α β Tm sr c₁ ε T Tx s y t)
      (Txx x t - (β * ε / α) * Tx x t + (c₁ / α) * stefanTempOffset Tm T x t) x := by
  simp_rw [stefanTargetWX_apply]
  exact hasDerivAt_stefanBackstepFwdX α β c₁ ε (hxx := fun y ↦ Txx y t)
    ((hsol.continuousOn_T_slice ht).sub continuousOn_const) (stefanRefError sr s t) hx
    (hTx.sub_const Tm) hTxx

end TargetProfiles

/-! ### 2. Complete Target PDE-ODE System (`\eqref{tarPDE}`–`\eqref{tarODE}`) -/

section TargetSystem

/-- Target moving-interface Dirichlet condition (`\eqref{tarBC1}`): $w(s(t), t) = \varepsilon X(t)$
for all $t \ge 0$ along any classical Stefan solution. -/
theorem stefanTargetW_interface_eq
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) {t : ℝ} (ht : 0 ≤ t) :
    stefanTargetW α β Tm sr c₁ ε T s (s t) t = ε * stefanRefError sr s t := by
  rw [stefanTargetW_apply]
  exact stefanBackstepFwd_self_of_eq_zero α β c₁ ε (s t) (stefanRefError sr s t)
    (by rw [stefanTempOffset_apply, hsol.interface_eq ht, sub_self])

/-- Relative target reference-error ODE (`\eqref{tarODE}`) within $[0, \infty)$:
$\dot X(t) = -c_1 X(t) - \beta w_x(s(t), t)$ for all $t \ge 0$ and $\beta > 0$. -/
theorem hasDerivWithinAt_stefanRefError_target
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T Tx : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hβ : 0 < β)
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) {t : ℝ} (ht : 0 ≤ t)
    (hTx : HasDerivWithinAt (fun y ↦ T y t) (Tx (s t) t) (Icc 0 (s t)) (s t)) :
    HasDerivWithinAt (stefanRefError sr s)
      (-c₁ * stefanRefError sr s t - β * stefanTargetWX α β Tm sr c₁ ε T Tx s (s t) t)
      (Ici 0) t := by
  obtain ⟨Tx₀, _, _, _, _, _, _, _, hstefan, _⟩ := hsol.exists_derivatives
  have hTx_eq := eq_of_hasDerivWithinAt_Icc (hsol.s_pos ht) ⟨hsol.s_nonneg ht, le_rfl⟩ hTx
    (hstefan t ht).1
  have hs_d : HasDerivWithinAt (stefanRefError sr s) (-β * Tx (s t) t) (Ici 0) t := by
    rw [hTx_eq]; simpa [stefanRefError_def] using (hstefan t ht).2.sub_const sr
  refine hs_d.congr_deriv ?_; rw [stefanTargetWX_apply]
  exact neg_beta_mul_hx_self_eq α hβ c₁ ε (s t) (fun y ↦ Tx y t) (stefanRefError sr s t)
    (by rw [stefanTempOffset_apply, hsol.interface_eq ht, sub_self])

/-- Two-sided target reference-error ODE (`\eqref{tarODE}`) at $t > 0$ ($\beta > 0$). -/
theorem hasDerivAt_stefanRefError_target
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T Tx : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hβ : 0 < β)
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) {t : ℝ} (ht : 0 < t)
    (hTx : HasDerivWithinAt (fun y ↦ T y t) (Tx (s t) t) (Icc 0 (s t)) (s t)) :
    HasDerivAt (stefanRefError sr s)
      (-c₁ * stefanRefError sr s t - β * stefanTargetWX α β Tm sr c₁ ε T Tx s (s t) t) t :=
  (hasDerivWithinAt_stefanRefError_target hβ hsol ht.le hTx).hasDerivAt (Ici_mem_nhds ht)

/-- Target left-boundary Robin/Volterra condition (`\eqref{tarBC2}`) at $x = 0$ and $t > 0$ in the
underdamped gain regime $0 < \varepsilon < 2\sqrt{\alpha c_1}/\beta$ under continuous flux $q_c$. -/
theorem stefanTargetWX_zero_eq_tarBC2
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T Tx : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hc₁ : 0 < c₁) (hε : 0 < ε)
    (hε_lt : ε < 2 * Real.sqrt (α * c₁) / β)
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s)
    (hq : ContinuousOn qc (Ioi 0)) {t : ℝ} (ht : 0 < t)
    (hTx : HasDerivWithinAt (fun y ↦ T y t) (Tx 0 t) (Icc 0 (s t)) 0) :
    stefanTargetWX α β Tm sr c₁ ε T Tx s 0 t = stefanBarrierH3 α β k Tm sr c₁ T s qc t / k -
      (β / α) * ε * stefanBackstepInv α β c₁ ε (s t)
        (fun y ↦ stefanTargetW α β Tm sr c₁ ε T s y t) (stefanRefError sr s t) 0 := by
  obtain ⟨Tx₀, _, _, _, _, _, _, _, hTx₀_rel, _, hfk⟩ :=
    hsol.exists_derivatives_of_continuousOn_q hq
  have hTx0_eq := eq_of_hasDerivWithinAt_Icc (hsol.s_pos ht.le) ⟨le_rfl, hsol.s_nonneg ht.le⟩
    hTx (hTx₀_rel t ht 0 ⟨le_rfl, hsol.s_nonneg ht.le⟩)
  have hhx0 : Tx 0 t = -qc t / k := by rw [hTx0_eq, eq_div_iff hk.ne']; linarith [hfk t ht]
  have hh₃ : stefanBarrierH3 α β k Tm sr c₁ T s qc t =
      -qc t - c₁ * ((k / α) * (∫ y in (0 : ℝ)..(s t), stefanTempOffset Tm T y t) +
        (k / β) * stefanRefError sr s t) := by
    rw [stefanBarrierH3_apply, stefanEnergyDeficit_apply]
    simp only [stefanTempOffset_apply, stefanRefError_apply]; ring
  have hh_slice : ContinuousOn (fun y ↦ stefanTempOffset Tm T y t) (Icc 0 (s t)) :=
    (hsol.continuousOn_T_slice ht.le).sub continuousOn_const
  rw [stefanTargetWX_apply]
  simpa only [stefanTargetW_apply] using stefanBackstepFwdX_zero_eq_tarBC2 hk hα hβ hc₁ hε hε_lt
    (hsol.s_nonneg ht.le) hh_slice (stefanRefError sr s t) hhx0 hh₃

private lemma eq_integral_of_retracted_family {a b δ₀ C : ℝ} {I : ℝ → ℝ → ℝ} {H : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hδ₀ : 0 < δ₀) (hC : 0 ≤ C) (hH : ContinuousOn H (Icc 0 δ₀ ×ˢ Icc a b))
    (hftc : ∀ δ ∈ Ioo 0 δ₀, I δ b - I δ a = ∫ τ in a..b, H (δ, τ))
    (herr : ∀ δ ∈ Ioo 0 δ₀, ∀ τ ∈ Icc a b, |I 0 τ - I δ τ| ≤ C * δ) :
    I 0 b - I 0 a = ∫ τ in a..b, H (0, τ) := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hba1 : 0 < b - a + 1 := by linarith
  have hC1 : 0 < C + 1 := by positivity
  set η : ℝ := ε / (2 * (b - a + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δH, hδH, hH_unif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH) η hη
  set δ : ℝ := min (δ₀ / 2) (min (δH / 2) (η / (2 * (C + 1))))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (lt_min (half_pos hδH) (div_pos hη (by positivity)))
  have hδ_lt0 : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  have hδ_ltH : δ < δH :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδH)
  have hδ_C : δ ≤ η / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_mem : δ ∈ Ioo 0 δ₀ := ⟨hδ_pos, hδ_lt0⟩
  have hH0_cont : ContinuousOn (fun τ ↦ H (0, τ)) (Icc a b) :=
    hH.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨⟨le_rfl, hδ₀.le⟩, hτ⟩
  have hHδ_cont : ContinuousOn (fun τ ↦ H (δ, τ)) (Icc a b) :=
    hH.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨⟨hδ_pos.le, hδ_lt0.le⟩, hτ⟩
  have hint_sub : |(∫ τ in a..b, H (δ, τ)) - ∫ τ in a..b, H (0, τ)| ≤ η * (b - a) := by
    rw [← integral_sub (hHδ_cont.intervalIntegrable_of_Icc hab)
      (hH0_cont.intervalIntegrable_of_Icc hab)]
    refine abs_integral_le_mul_sub hab fun τ hτ ↦ ?_
    have hd : dist (δ, τ) (0, τ) < δH := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
        abs_of_pos hδ_pos]; exact hδ_ltH
    simpa only [Real.dist_eq] using
      (hH_unif (δ, τ) ⟨⟨hδ_pos.le, hδ_lt0.le⟩, hτ⟩ (0, τ) ⟨⟨le_rfl, hδ₀.le⟩, hτ⟩ hd).le
  have h2C : 2 * C * δ ≤ η :=
    (by nlinarith : 2 * C * δ ≤ 2 * (C + 1) * (η / (2 * (C + 1)))).trans_eq
      (by field_simp [hC1.ne'])
  have hsum : η + η * (b - a) = ε / 2 := by dsimp [η]; field_simp [hba1.ne']; ring
  rw [Real.dist_eq, show (I 0 b - I 0 a) - (∫ τ in a..b, H (0, τ)) =
    ((I 0 b - I δ b) - (I 0 a - I δ a)) +
      ((∫ τ in a..b, H (δ, τ)) - ∫ τ in a..b, H (0, τ)) by rw [← hftc δ hδ_mem]; ring]
  linarith [abs_add_le ((I 0 b - I δ b) - (I 0 a - I δ a))
    ((∫ τ in a..b, H (δ, τ)) - ∫ τ in a..b, H (0, τ)),
    abs_sub (I 0 b - I δ b) (I 0 a - I δ a), herr δ hδ_mem b ⟨hab, le_rfl⟩,
    herr δ hδ_mem a ⟨le_rfl, hab⟩]

private lemma hasDerivAt_of_sub_eq_integral {f g : ℝ → ℝ} {t₁ t₂ t : ℝ} (ht : t ∈ Ioo t₁ t₂)
    (hg : ContinuousOn g (Icc t₁ t₂)) (hsub : ∀ u ∈ Icc t₁ t₂, f u - f t₁ = ∫ τ in t₁..u, g τ) :
    HasDerivAt f (g t) t := by
  have hg_at : ContinuousAt g t := (hg t ⟨ht.1.le, ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hd : HasDerivAt (fun u ↦ f t₁ + ∫ τ in t₁..u, g τ) (g t) t := by
    simpa using (integral_hasDerivAt_right
      ((hg.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hg_at).const_add
        (f t₁)
  exact hd.congr_of_eventuallyEq (by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu; linarith [hsub u hu])

private lemma kernel_temp_integral_sub_eq
    {α β k Tm s₀ c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T Tx Txx Tt : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s)
    (hTxx : ContinuousOn (Function.uncurry Txx) (stefanOpenDomain s))
    (hTt : ContinuousOn (Function.uncurry Tt) (stefanOpenDomain s))
    (hTx_rlat : ContinuousOn (Function.uncurry Tx) (stefanRightLateralDomain s))
    (hTx_s : ContinuousOn (fun t ↦ Tx (s t) t) (Ici 0))
    (hint : ∀ t > 0, ∀ y ∈ Ioo 0 (s t),
      HasDerivAt (fun z ↦ T z t) (Tx y t) y ∧ HasDerivAt (fun z ↦ Tx z t) (Txx y t) y ∧
      HasDerivAt (fun τ ↦ T y τ) (Tt y t) t ∧ Tt y t = α * Txx y t)
    (hstefan : ∀ t ≥ 0, HasDerivWithinAt (fun y ↦ T y t) (Tx (s t) t) (Icc 0 (s t)) (s t) ∧
      HasDerivWithinAt s (-β * Tx (s t) t) (Ici 0) t)
    {x t₁ u η₀ : ℝ} (ht₁ : 0 < t₁) (htu : t₁ ≤ u) (hx_pos : 0 < x) (hη₀ : 0 < η₀)
    (hx_lt : ∀ τ ∈ Icc t₁ u, x + η₀ < s τ) :
    (∫ y in x..(s u), stefanFwdKernel c₁ β ε (x - y) * (T y u - Tm)) -
      (∫ y in x..(s t₁), stefanFwdKernel c₁ β ε (x - y) * (T y t₁ - Tm)) =
      ∫ τ in t₁..u, α * (stefanFwdKernel c₁ β ε (x - s τ) * Tx (s τ) τ +
        ε * Tx x τ - c₁ * β⁻¹ * (T x τ - Tm)) := by
  let φ := stefanFwdKernel c₁ β ε
  let Φ : ℝ → ℝ → ℝ := fun y τ ↦ φ (x - y) * (T y τ - Tm)
  let Φt : ℝ → ℝ → ℝ := fun y τ ↦ φ (x - y) * Tt y τ
  let s' : ℝ → ℝ := fun τ ↦ -β * Tx (s τ) τ
  have hs_Icc : ContinuousOn s (Icc t₁ u) :=
    hsol.continuousOn_s.mono fun τ (hτ : τ ∈ Icc t₁ u) ↦ ht₁.le.trans hτ.1
  have hs'_Icc : ContinuousOn s' (Icc t₁ u) :=
    (hTx_s.mono fun τ (hτ : τ ∈ Icc t₁ u) ↦ ht₁.le.trans hτ.1).const_mul (-β)
  let Kx : Set (ℝ × ℝ) := stefanSlab s t₁ u ∩ (Ici x ×ˢ univ)
  have hKx_comp : IsCompact Kx :=
    (isCompact_stefanSlab htu hs_Icc).inter_right (isClosed_Ici.prod isClosed_univ)
  have hT_Kx : ContinuousOn (Function.uncurry T) Kx :=
    hsol.continuousOn_T.mono fun p ⟨hp_s, _⟩ ↦ stefanSlab_subset_stefanClosedDomain ht₁.le hp_s
  have hTx_Kx : ContinuousOn (Function.uncurry Tx) Kx :=
    hTx_rlat.mono fun p ⟨hp_s, hp_x⟩ ↦ ⟨ht₁.trans_le hp_s.1.1, hx_pos.trans_le hp_x.1, hp_s.2.2⟩
  have hΦ_Kx : ContinuousOn (Function.uncurry Φ) Kx :=
    (((continuous_stefanFwdKernel c₁ β ε).comp
      (continuous_const.sub continuous_fst)).continuousOn).mul (hT_Kx.sub continuousOn_const)
  set δ₀ : ℝ := min (x / 2) (η₀ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hx_pos) (half_pos hη₀)
  let H : ℝ × ℝ → ℝ := fun q ↦ Φ (s q.2 - q.1) q.2 * s' q.2 +
    α * (φ (x - (s q.2 - q.1)) * Tx (s q.2 - q.1) q.2 + ε * Tx x q.2 +
      c₁ * β⁻¹ * (T (s q.2 - q.1) q.2 - T x q.2))
  have hsd_maps : MapsTo (fun q : ℝ × ℝ ↦ (s q.2 - q.1, q.2)) (Icc 0 δ₀ ×ˢ Icc t₁ u) Kx := by
    rintro ⟨d, τ⟩ ⟨hd, hτ⟩
    have hx_le : x ≤ s τ - d := by
      have : d ≤ η₀ / 2 := hd.2.trans (min_le_right _ _); linarith [hx_lt τ hτ]
    exact ⟨⟨hτ, hx_pos.le.trans hx_le, by linarith [hd.1]⟩, hx_le, trivial⟩
  have hx_maps : MapsTo (fun q : ℝ × ℝ ↦ (x, q.2)) (Icc 0 δ₀ ×ˢ Icc t₁ u) Kx :=
    fun ⟨_, τ⟩ ⟨_, hτ⟩ ↦ ⟨⟨hτ, hx_pos.le, by linarith [hx_lt τ hτ]⟩, le_rfl, trivial⟩
  have hsd_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (s q.2 - q.1, q.2)) (Icc 0 δ₀ ×ˢ Icc t₁ u) :=
    ((hs_Icc.comp continuousOn_snd mapsTo_snd_prod).sub continuousOn_fst).prodMk continuousOn_snd
  have hx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (x, q.2)) (Icc 0 δ₀ ×ˢ Icc t₁ u) :=
    continuousOn_const.prodMk continuousOn_snd
  have hH_cont : ContinuousOn H (Icc 0 δ₀ ×ˢ Icc t₁ u) :=
    ((hΦ_Kx.comp hsd_cont hsd_maps).mul (hs'_Icc.comp continuousOn_snd mapsTo_snd_prod)).add
      (continuousOn_const.mul ((((((continuous_stefanFwdKernel c₁ β ε).continuousOn.comp
        (continuousOn_const.sub (continuous_fst.comp_continuousOn hsd_cont))
          fun _ _ ↦ mem_univ _).mul (hTx_Kx.comp hsd_cont hsd_maps))).add
            (continuousOn_const.mul (hTx_Kx.comp hx_cont hx_maps))).add
              (continuousOn_const.mul ((hT_Kx.comp hsd_cont hsd_maps).sub
                (hT_Kx.comp hx_cont hx_maps)))))
  obtain ⟨pΦ, _, hpΦ⟩ := hKx_comp.exists_isMaxOn
    ⟨(x, t₁), ⟨⟨left_mem_Icc.mpr htu, hx_pos.le, by linarith [hx_lt t₁ ⟨le_rfl, htu⟩]⟩,
      le_rfl, trivial⟩⟩ (continuous_abs.comp_continuousOn hΦ_Kx)
  set MΦ : ℝ := |Function.uncurry Φ pΦ|
  have hΦ_bd : ∀ p ∈ Kx, |Φ p.1 p.2| ≤ MΦ := fun p hp ↦ isMaxOn_iff.mp hpΦ p hp
  have hftc_δ : ∀ δ ∈ Ioo 0 δ₀,
      (∫ y in x..(s u - δ), Φ y u) - (∫ y in x..(s t₁ - δ), Φ y t₁) = ∫ τ in t₁..u, H (δ, τ) := by
    intro δ ⟨hδ_pos, hδ_lt0⟩
    have hδ_lt_x : δ < x := (lt_of_lt_of_le hδ_lt0 (min_le_left _ _)).trans (half_lt_self hx_pos)
    have h2δ_lt : ∀ τ ∈ Icc t₁ u, 2 * δ < s τ := fun τ hτ ↦ by
      have : δ < x / 2 := lt_of_lt_of_le hδ_lt0 (min_le_left _ _); linarith [hx_lt τ hτ]
    have hx_lt_sδ : ∀ τ ∈ Icc t₁ u, x < s τ - δ := fun τ hτ ↦ by
      have : δ < η₀ / 2 := lt_of_lt_of_le hδ_lt0 (min_le_right _ _); linarith [hx_lt τ hτ]
    have hΦ_open : ContinuousOn (Function.uncurry Φ) (stefanOpenDomain s) :=
      (((continuous_stefanFwdKernel c₁ β ε).comp
        (continuous_const.sub continuous_fst)).continuousOn).mul
        ((hsol.continuousOn_T.mono (stefanOpenDomain_subset_stefanClosedDomain s)).sub
          continuousOn_const)
    have hΦt_open : ContinuousOn (Function.uncurry Φt) (stefanOpenDomain s) :=
      (((continuous_stefanFwdKernel c₁ β ε).comp
        (continuous_const.sub continuous_fst)).continuousOn).mul hTt
    have hdΦ : ∀ τ ∈ Icc t₁ u, ∀ y ∈ Ioo 0 (s τ), HasDerivAt (fun v ↦ Φ y v) (Φt y τ) τ :=
      fun τ hτ y hy ↦ ((hint τ (ht₁.trans_le hτ.1) y hy).2.2.1.sub_const Tm).const_mul (φ (x - y))
    have hretract := integral_retracted_upper_sub_eq ht₁ htu hδ_pos hs_Icc
      (fun τ hτ ↦ (hstefan τ (ht₁.le.trans hτ.1)).2.mono
        fun v (hv : v ∈ Icc t₁ u) ↦ ht₁.le.trans hv.1) hs'_Icc h2δ_lt hΦ_open hΦt_open hdΦ
    have hbox_open : Icc δ x ×ˢ Icc t₁ u ⊆ stefanOpenDomain s :=
      fun ⟨y, τ⟩ ⟨hy, hτ⟩ ↦ ⟨ht₁.trans_le hτ.1, hδ_pos.trans_le hy.1,
        hy.2.trans_lt (by linarith [hx_lt τ hτ])⟩
    have hfixed_sub : (∫ y in δ..x, Φ y u) - (∫ y in δ..x, Φ y t₁) =
        ∫ τ in t₁..u, ∫ y in δ..x, Φt y τ := by
      rcases eq_or_lt_of_le htu with rfl | htu_lt
      · simp
      have hΦ_box : ContinuousOn (Function.uncurry Φ) (Icc δ x ×ˢ Icc t₁ u) :=
        hΦ_open.mono hbox_open
      have hΦt_box : ContinuousOn (Function.uncurry Φt) (Icc δ x ×ˢ Icc t₁ u) :=
        hΦt_open.mono hbox_open
      have hx_mem : x ∈ Icc δ x := ⟨hδ_lt_x.le, le_rfl⟩
      have hδ_mem : δ ∈ Icc δ x := ⟨le_rfl, hδ_lt_x.le⟩
      exact (integral_eq_sub_of_hasDerivAt_of_le htu_lt.le
        (continuousOn_integral_upper_of_continuousOn hΦ_box hδ_mem continuousOn_const
          fun _ _ ↦ hx_mem)
        (fun τ hτ ↦ ((hasDerivWithinAt_integral_upper_of_continuousOn hΦ_box hΦt_box
          (fun y hy v hv ↦ (hdΦ v hv y (hbox_open (a := (y, v)) ⟨hy, hv⟩).2).hasDerivWithinAt)
          hδ_mem ⟨hτ.1.le, hτ.2.le⟩ (Eventually.of_forall fun _ ↦ hx_mem)
          (hasDerivWithinAt_const τ (Icc t₁ u) x)).congr_deriv (by ring)).hasDerivAt
          (Icc_mem_nhds hτ.1 hτ.2))
        ((continuousOn_integral_upper_of_continuousOn hΦt_box hδ_mem continuousOn_const
          fun _ _ ↦ hx_mem).intervalIntegrable_of_Icc htu_lt.le)).symm
    have hsplit_Φ : ∀ τ ∈ Icc t₁ u,
        (∫ y in δ..(s τ - δ), Φ y τ) - (∫ y in δ..x, Φ y τ) = ∫ y in x..(s τ - δ), Φ y τ :=
      fun τ hτ ↦ integral_sub_left_of_continuousOn δ x (s τ - δ) hδ_lt_x.le (hx_lt_sδ τ hτ).le
        (hΦ_open.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦
          ⟨ht₁.trans_le hτ.1, hδ_pos.trans_le hy.1, hy.2.trans_lt (by linarith)⟩)
    have hsplit_Φt : ∀ τ ∈ Icc t₁ u,
        (∫ y in δ..(s τ - δ), Φt y τ) - (∫ y in δ..x, Φt y τ) = ∫ y in x..(s τ - δ), Φt y τ :=
      fun τ hτ ↦ integral_sub_left_of_continuousOn δ x (s τ - δ) hδ_lt_x.le (hx_lt_sδ τ hτ).le
        (hΦt_open.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦
          ⟨ht₁.trans_le hτ.1, hδ_pos.trans_le hy.1, hy.2.trans_lt (by linarith)⟩)
    have hibp : ∀ τ ∈ Icc t₁ u,
        Φ (s τ - δ) τ * s' τ + (∫ y in x..(s τ - δ), Φt y τ) = H (δ, τ) := fun τ hτ ↦ by
      have hle : x ≤ s τ - δ := (hx_lt_sδ τ hτ).le
      let F_anti : ℝ → ℝ := fun y ↦ φ (x - y) * Tx y τ + c₁ * β⁻¹ * T y τ
      have hsub_K : MapsTo (fun y ↦ (y, τ)) (Icc x (s τ - δ)) Kx :=
        fun y hy ↦ ⟨⟨hτ, hx_pos.le.trans hy.1, hy.2.trans (by linarith)⟩, hy.1, trivial⟩
      have hF_anti_cont : ContinuousOn F_anti (Icc x (s τ - δ)) :=
        ((((continuous_stefanFwdKernel c₁ β ε).comp
          (continuous_const.sub continuous_id)).continuousOn).mul
            (hTx_Kx.comp (continuousOn_id.prodMk continuousOn_const) hsub_K)).add
          (continuousOn_const.mul (hT_Kx.comp (continuousOn_id.prodMk continuousOn_const) hsub_K))
      have hF_anti_deriv : ∀ y ∈ Ioo x (s τ - δ), HasDerivAt F_anti (φ (x - y) * Txx y τ) y :=
        fun y hy ↦ by
          have hy_open : y ∈ Ioo 0 (s τ) := ⟨hx_pos.trans hy.1, hy.2.trans (by linarith)⟩
          have hdφ : HasDerivAt (fun z ↦ φ (x - z)) (-(c₁ * β⁻¹)) y :=
            (((hasDerivAt_stefanFwdKernel c₁ β ε (x - y)).comp y
              ((hasDerivAt_const y x).sub (hasDerivAt_id y))).congr_of_eventuallyEq
              (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
          exact (((hdφ.mul (hint τ (ht₁.trans_le hτ.1) y hy_open).2.1).add
            ((hint τ (ht₁.trans_le hτ.1) y hy_open).1.const_mul (c₁ * β⁻¹))).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      have hφTxx_int : IntervalIntegrable (fun y ↦ φ (x - y) * Txx y τ) volume x (s τ - δ) :=
        ContinuousOn.intervalIntegrable_of_Icc hle
          ((((continuous_stefanFwdKernel c₁ β ε).comp
            (continuous_const.sub continuous_id)).continuousOn).mul
            (hTxx.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦
              ⟨ht₁.trans_le hτ.1, hx_pos.trans_le hy.1, hy.2.trans_lt (by linarith)⟩))
      have hftc := integral_eq_sub_of_hasDerivAt_of_le hle hF_anti_cont hF_anti_deriv hφTxx_int
      have hpde : (∫ y in x..(s τ - δ), Φt y τ) = α * ∫ y in x..(s τ - δ), φ (x - y) * Txx y τ := by
        rw [← intervalIntegral.integral_const_mul]
        refine integral_congr fun y hy ↦ ?_; rw [uIcc_of_le hle] at hy; dsimp only [Φt]
        rw [(hint τ (ht₁.trans_le hτ.1) y
          ⟨hx_pos.trans_le hy.1, hy.2.trans_lt (by linarith)⟩).2.2.2]; ring
      rw [hpde, hftc]; dsimp only [F_anti, H, φ]; rw [sub_self, stefanFwdKernel_zero]; ring
    have hHδ_cont := hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ (hτ : τ ∈ Icc t₁ u) ↦ ⟨⟨hδ_pos.le, hδ_lt0.le⟩, hτ⟩
    have hg2_cont := continuousOn_integral_upper_of_continuousOn (hΦt_open.mono hbox_open)
      ⟨le_rfl, hδ_lt_x.le⟩ continuousOn_const fun _ _ ↦ ⟨hδ_lt_x.le, le_rfl⟩
    have hg1_eq : EqOn (fun τ ↦ Φ (s τ - δ) τ * s' τ + ∫ y in δ..(s τ - δ), Φt y τ)
        (fun τ ↦ H (δ, τ) + ∫ y in δ..x, Φt y τ) (Icc t₁ u) :=
      fun τ hτ ↦ by linarith [hsplit_Φt τ hτ, hibp τ hτ]
    have hg1_int :=
      ((hHδ_cont.add hg2_cont).congr hg1_eq).intervalIntegrable_of_Icc (μ := volume) htu
    have hg2_int := hg2_cont.intervalIntegrable_of_Icc (μ := volume) htu
    have hdiff_int : (∫ τ in t₁..u, (Φ (s τ - δ) τ * s' τ + ∫ y in δ..(s τ - δ), Φt y τ)) -
        (∫ τ in t₁..u, ∫ y in δ..x, Φt y τ) = ∫ τ in t₁..u, H (δ, τ) := by
      rw [← integral_sub hg1_int hg2_int]
      exact integral_congr fun τ hτ ↦ by rw [uIcc_of_le htu] at hτ; linarith [hg1_eq hτ]
    linarith [hsplit_Φ u ⟨htu, le_rfl⟩, hsplit_Φ t₁ ⟨le_rfl, htu⟩, hretract, hfixed_sub, hdiff_int]
  have herr_δ : ∀ δ ∈ Ioo 0 δ₀, ∀ τ ∈ Icc t₁ u,
      |(∫ y in x..(s τ - 0), Φ y τ) - ∫ y in x..(s τ - δ), Φ y τ| ≤ MΦ * δ := by
    intro δ ⟨hδ_pos, hδ_lt0⟩ τ hτ; simp only [sub_zero]
    have hx_lt_sδ : x < s τ - δ := by
      have : δ < η₀ / 2 := lt_of_lt_of_le hδ_lt0 (min_le_right _ _); linarith [hx_lt τ hτ]
    rw [integral_sub_left_of_continuousOn (g := fun y ↦ Φ y τ) x (s τ - δ) (s τ) hx_lt_sδ.le
      (by linarith) (hΦ_Kx.comp (continuousOn_id.prodMk continuousOn_const)
        fun y hy ↦ ⟨⟨hτ, hx_pos.le.trans hy.1, hy.2⟩, hy.1, trivial⟩)]
    exact (abs_integral_le_mul_sub (by linarith) fun y hy ↦
      hΦ_bd (y, τ) ⟨⟨hτ, hx_pos.le.trans (hx_lt_sδ.le.trans hy.1), hy.2⟩,
        hx_lt_sδ.le.trans hy.1, trivial⟩).trans_eq (by ring)
  have hmain := eq_integral_of_retracted_family (I := fun d τ ↦ ∫ y in x..(s τ - d), Φ y τ)
    htu hδ₀_pos (abs_nonneg _) hH_cont hftc_δ herr_δ
  simp only [sub_zero] at hmain; rw [hmain]
  refine integral_congr fun τ hτ ↦ ?_; rw [uIcc_of_le htu] at hτ; dsimp only [H, Φ, φ]
  rw [sub_zero, hsol.interface_eq (ht₁.le.trans hτ.1)]; ring

/-- Interior target parabolic PDE (`\eqref{tarPDE}`): for $\alpha, \beta > 0$ and $(x, t) \in
\mathrm{stefanOpenDomain}\ s$, $\tau \mapsto w(x, \tau)$ has derivative
$\alpha w_{xx}(x, t) + \dot s(t) c_1 \beta^{-1} X(t)$ at $t$. -/
theorem hasDerivAt_stefanTargetW_time
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T Tx Txx : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s)
    {x t : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 (s t))
    (hTx : ∀ y ∈ Ioo 0 (s t), HasDerivAt (fun z ↦ T z t) (Tx y t) y)
    (hTxx : HasDerivAt (fun y ↦ Tx y t) (Txx x t) x) :
    HasDerivAt (fun τ ↦ stefanTargetW α β Tm sr c₁ ε T s x τ)
      (α * (Txx x t - (β * ε / α) * Tx x t + (c₁ / α) * stefanTempOffset Tm T x t) +
        deriv s t * (c₁ * β⁻¹) * stefanRefError sr s t) t := by
  obtain ⟨Tx₀, Txx₀, Tt₀, hTxx₀_cont, hTt₀_cont, hTx₀_rlat, hTx₀_s, hint₀, hstefan₀, _⟩ :=
    hsol.exists_derivatives
  have hTx_eq_Ioo : ∀ y ∈ Ioo 0 (s t), Tx y t = Tx₀ y t :=
    fun y hy ↦ (hTx y hy).unique (hint₀ t ht y hy).1
  have hTxx_eq : Txx x t = Txx₀ x t :=
    (hTxx.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact (hTx_eq_Ioo y hy).symm)).unique
      (hint₀ t ht x hx).2.1
  set η₀ : ℝ := (s t - x) / 2
  have hη₀ : 0 < η₀ := half_pos (sub_pos.mpr hx.2)
  obtain ⟨ρ₁, hρ₁, hs_ball⟩ := Metric.eventually_nhds_iff.mp
    (((hsol.continuousOn_s t ht.le).continuousAt (Ici_mem_nhds ht)).eventually
      (Ioi_mem_nhds (by dsimp [η₀]; linarith [hx.2] : x + η₀ < s t)))
  set ρ : ℝ := min (t / 2) (ρ₁ / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos ht) (half_pos hρ₁)
  set t₁ : ℝ := t - ρ; set t₂ : ℝ := t + ρ
  have ht₁_pos : 0 < t₁ := by have : ρ ≤ t / 2 := min_le_left _ _; dsimp [t₁]; linarith
  have ht_Ioo : t ∈ Ioo t₁ t₂ := ⟨by dsimp [t₁]; linarith, by dsimp [t₂]; linarith⟩
  have hx_lt_Icc : ∀ τ ∈ Icc t₁ t₂, x + η₀ < s τ := fun τ hτ ↦ hs_ball (by
    rw [Real.dist_eq]; have : ρ ≤ ρ₁ / 2 := min_le_right _ _
    exact (abs_sub_le_iff.mpr ⟨by dsimp [t₂] at hτ; linarith [hτ.2],
      by dsimp [t₁] at hτ; linarith [hτ.1]⟩).trans_lt (by linarith))
  let J : ℝ → ℝ := fun τ ↦ ∫ y in x..(s τ), stefanFwdKernel c₁ β ε (x - y) * (T y τ - Tm)
  let G : ℝ → ℝ := fun τ ↦ α * (stefanFwdKernel c₁ β ε (x - s τ) * Tx₀ (s τ) τ +
    ε * Tx₀ x τ - c₁ * β⁻¹ * (T x τ - Tm))
  have hs_Icc : ContinuousOn s (Icc t₁ t₂) :=
    hsol.continuousOn_s.mono fun τ (hτ : τ ∈ Icc t₁ t₂) ↦ ht₁_pos.le.trans hτ.1
  have hG_cont : ContinuousOn G (Icc t₁ t₂) :=
    continuousOn_const.mul ((((((continuous_stefanFwdKernel c₁ β ε).continuousOn.comp
      (continuousOn_const.sub hs_Icc) fun _ _ ↦ mem_univ _).mul
        (hTx₀_s.mono fun τ (hτ : τ ∈ Icc t₁ t₂) ↦ ht₁_pos.le.trans hτ.1))).add
      (continuousOn_const.mul (hTx₀_rlat.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ (hτ : τ ∈ Icc t₁ t₂) ↦
          ⟨ht₁_pos.trans_le hτ.1, hx.1, by dsimp only [id_eq]; linarith [hx_lt_Icc τ hτ]⟩))).sub
      (continuousOn_const.mul (((hsol.continuousOn_T.comp
        (continuousOn_const.prodMk continuousOn_id) fun τ (hτ : τ ∈ Icc t₁ t₂) ↦
          ⟨ht₁_pos.le.trans hτ.1, hx.1.le,
            by dsimp only [id_eq]; linarith [hx_lt_Icc τ hτ]⟩)).sub continuousOn_const)))
  have hdJ : HasDerivAt J (G t) t := hasDerivAt_of_sub_eq_integral ht_Ioo hG_cont fun u hu ↦
    kernel_temp_integral_sub_eq hsol hTxx₀_cont hTt₀_cont hTx₀_rlat hTx₀_s hint₀ hstefan₀
      ht₁_pos hu.1 hx.1 hη₀ fun τ hτ ↦ hx_lt_Icc τ ⟨hτ.1, hτ.2.trans hu.2⟩
  have hs_deriv : HasDerivAt s (-β * Tx₀ (s t) t) t :=
    (hstefan₀ t ht.le).2.hasDerivAt (Ici_mem_nhds ht)
  have hd1 : HasDerivAt (fun τ ↦ stefanTempOffset Tm T x τ) (α * Txx₀ x t) t := by
    simp_rw [stefanTempOffset_apply]
    exact (hint₀ t ht x hx).2.2.2 ▸ (hint₀ t ht x hx).2.2.1.sub_const Tm
  have hd_φs : HasDerivAt (fun τ ↦ stefanFwdKernel c₁ β ε (x - s τ))
      (-(c₁ * β⁻¹) * (-β * Tx₀ (s t) t)) t := by
    have hd := (hasDerivAt_stefanFwdKernel c₁ β ε (x - s t)).comp t
      ((hasDerivAt_const t x).sub hs_deriv)
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hd_X : HasDerivAt (stefanRefError sr s) (-β * Tx₀ (s t) t) t := by
    simpa [stefanRefError_def] using hs_deriv.sub_const sr
  refine (((hd1.sub (hdJ.const_mul (β / α))).sub (hd_φs.mul hd_X)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · simp [stefanTargetW_apply, stefanBackstepFwd_apply, stefanTempOffset_apply, J]
  · dsimp only [G]; rw [hTx_eq_Ioo x hx, hTxx_eq, hs_deriv.deriv, stefanTempOffset_apply]
    field_simp [hα.ne', hβ.ne']; ring

/-- Bundled spatial and temporal derivative witnesses for `stefanTargetW` along any classical
Stefan solution ($\alpha, \beta > 0$), establishing `\eqref{tarPDE}`, `\eqref{tarBC1}`, and
`\eqref{tarODE}`. -/
theorem exists_stefanTargetW_derivatives
    {α β k Tm s₀ : ℝ} (sr c₁ ε : ℝ) {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) :
    ∃ Tx Txx : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry Tx) (stefanRightLateralDomain s) ∧
      ContinuousOn (Function.uncurry Txx) (stefanOpenDomain s) ∧
      (∀ t > 0, ∀ x ∈ Ioo 0 (s t),
        HasDerivAt (fun y ↦ T y t) (Tx x t) x ∧ HasDerivAt (fun y ↦ Tx y t) (Txx x t) x ∧
        HasDerivAt (fun y ↦ stefanTargetW α β Tm sr c₁ ε T s y t)
          (stefanTargetWX α β Tm sr c₁ ε T Tx s x t) x ∧
        HasDerivAt (fun y ↦ stefanTargetWX α β Tm sr c₁ ε T Tx s y t)
          (Txx x t - (β * ε / α) * Tx x t + (c₁ / α) * stefanTempOffset Tm T x t) x ∧
        HasDerivAt (fun τ ↦ stefanTargetW α β Tm sr c₁ ε T s x τ)
          (α * (Txx x t - (β * ε / α) * Tx x t + (c₁ / α) * stefanTempOffset Tm T x t) +
            deriv s t * (c₁ * β⁻¹) * stefanRefError sr s t) t) ∧
      (∀ t ≥ 0, stefanTargetW α β Tm sr c₁ ε T s (s t) t = ε * stefanRefError sr s t ∧
        HasDerivWithinAt (fun y ↦ stefanTargetW α β Tm sr c₁ ε T s y t)
          (stefanTargetWX α β Tm sr c₁ ε T Tx s (s t) t) (Icc 0 (s t)) (s t) ∧
        HasDerivWithinAt (stefanRefError sr s)
          (-c₁ * stefanRefError sr s t - β * stefanTargetWX α β Tm sr c₁ ε T Tx s (s t) t)
          (Ici 0) t) := by
  obtain ⟨Tx, Txx, _, hTxx, _, hTx_rlat, _, hint, hstefan, _⟩ := hsol.exists_derivatives
  refine ⟨Tx, Txx, hTx_rlat, hTxx, fun t ht x hx ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hd1, hd2, _, _⟩ := hint t ht x hx
    exact ⟨hd1, hd2, hasDerivAt_stefanTargetW_space hβ hsol ht.le hx hd1,
      hasDerivAt_stefanTargetWX_space hsol ht.le hx hd1 hd2,
      hasDerivAt_stefanTargetW_time hα hβ hsol ht hx (fun y hy ↦ (hint t ht y hy).1) hd2⟩
  · exact ⟨stefanTargetW_interface_eq hsol ht,
      hasDerivWithinAt_stefanTargetW_space hβ hsol ht ⟨hsol.s_nonneg ht, le_rfl⟩ (hstefan t ht).1,
      hasDerivWithinAt_stefanRefError_target hβ hsol ht (hstefan t ht).1⟩

end TargetSystem

/-! ### 3. Target Lyapunov Functional and Dissipation (`\eqref{app:lyap}`–`\eqref{app:dotV2}`) -/

section TargetLyapunov

/-- Coupled PDE-ODE target Lyapunov functional (`\eqref{app:lyap}`)
$V(t) = \frac{1}{2\alpha}\int_0^{s(t)} w(x, t)^2\,\mathrm{d}x +
\frac{\varepsilon}{2\beta} X(t)^2$. -/
noncomputable def stefanTargetLyapunov (α β Tm sr c₁ ε : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  (1 / (2 * α)) * (∫ x in (0 : ℝ)..(s t), stefanTargetW α β Tm sr c₁ ε T s x t ^ 2) +
    (ε / (2 * β)) * stefanRefError sr s t ^ 2
theorem stefanTargetLyapunov_def (α β Tm sr c₁ ε : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    stefanTargetLyapunov α β Tm sr c₁ ε T s = fun t ↦
      (1 / (2 * α)) * (∫ x in (0 : ℝ)..(s t), stefanTargetW α β Tm sr c₁ ε T s x t ^ 2) +
        (ε / (2 * β)) * stefanRefError sr s t ^ 2 := rfl
@[simp, grind =] theorem stefanTargetLyapunov_apply (α β Tm sr c₁ ε : ℝ) (T : ℝ → ℝ → ℝ)
    (s : ℝ → ℝ) (t : ℝ) : stefanTargetLyapunov α β Tm sr c₁ ε T s t =
      (1 / (2 * α)) * (∫ x in (0 : ℝ)..(s t), stefanTargetW α β Tm sr c₁ ε T s x t ^ 2) +
        (ε / (2 * β)) * stefanRefError sr s t ^ 2 := rfl

/-- Nonnegativity $V(t) \ge 0$ of `stefanTargetLyapunov` ($\alpha, \beta > 0$, $\varepsilon,
s(t) \ge 0$). -/
theorem stefanTargetLyapunov_nonneg {α β : ℝ} (Tm sr c₁ : ℝ) {ε : ℝ} (T : ℝ → ℝ → ℝ) {s : ℝ → ℝ}
    {t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 ≤ ε) (hs : 0 ≤ s t) :
    0 ≤ stefanTargetLyapunov α β Tm sr c₁ ε T s t := by
  rw [stefanTargetLyapunov_apply]
  exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg hs fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (div_nonneg hε (by positivity)) (sq_nonneg _))

/-- Continuity of $t \mapsto V(t)$ on $[0, \infty)$ along any classical Stefan solution. -/
theorem continuousOn_stefanTargetLyapunov
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) :
    ContinuousOn (stefanTargetLyapunov α β Tm sr c₁ ε T s) (Ici 0) := by
  intro t₀ ht₀; set b : ℝ := t₀ + 1
  have ht₀_lt : t₀ < b := by dsimp [b]; linarith
  have hs_Icc : ContinuousOn s (Icc 0 b) := hsol.continuousOn_s.mono Icc_subset_Ici_self
  have hint_cont := continuousOn_slab_upper_integral
    (f := fun x t ↦ stefanTargetW α β Tm sr c₁ ε T s x t ^ 2)
    (mem_Ici.mp ht₀ |>.trans ht₀_lt.le) hs_Icc (fun t ht ↦ hsol.s_nonneg ht.1)
    ((((continuousOn_stefanTargetW (sr := sr) (c₁ := c₁) (ε := ε) hsol).mono
      (stefanSlab_subset_stefanClosedDomain le_rfl)).pow 2).congr fun ⟨_, _⟩ _ ↦ rfl)
  have hV_Icc : ContinuousOn (stefanTargetLyapunov α β Tm sr c₁ ε T s) (Icc 0 b) :=
    ((hint_cont.const_mul (1 / (2 * α))).add
      (((hs_Icc.sub continuousOn_const).pow 2).const_mul (ε / (2 * β)))).congr fun _ _ ↦ rfl
  exact (hV_Icc t₀ ⟨ht₀, ht₀_lt.le⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht₀_lt, fun _ ⟨hτb, hτ0⟩ ↦ ⟨hτ0, hτb.le⟩⟩)

/-- Moving-boundary growth coefficient $a = \frac{2\beta\varepsilon}{\alpha}\max\bigl\{1,
\frac{\alpha c_1^2 s_r}{2\beta^3\varepsilon^3}\bigr\}$ in `\eqref{app:dotV2}`. -/
noncomputable def stefanTargetGrowthA (α β c₁ sr ε : ℝ) : ℝ :=
  (2 * β * ε / α) * max 1 (α * c₁ ^ 2 * sr / (2 * β ^ 3 * ε ^ 3))
theorem stefanTargetGrowthA_def (α β c₁ sr ε : ℝ) : stefanTargetGrowthA α β c₁ sr ε =
    (2 * β * ε / α) * max 1 (α * c₁ ^ 2 * sr / (2 * β ^ 3 * ε ^ 3)) := rfl
@[simp, grind =] theorem stefanTargetGrowthA_apply (α β c₁ sr ε : ℝ) :
    stefanTargetGrowthA α β c₁ sr ε =
      (2 * β * ε / α) * max 1 (α * c₁ ^ 2 * sr / (2 * β ^ 3 * ε ^ 3)) := rfl

/-- Strict positivity $a > 0$ of `stefanTargetGrowthA` for $\alpha, \beta, \varepsilon > 0$. -/
theorem stefanTargetGrowthA_pos {α β : ℝ} (c₁ sr : ℝ) {ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) : 0 < stefanTargetGrowthA α β c₁ sr ε := by
  rw [stefanTargetGrowthA_apply]
  exact mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- Target Lyapunov exponential decay rate $b = \frac{1}{8}\min\bigl\{\frac{\alpha}{s_r^2},
c_1\bigr\}$ in `\eqref{app:dotV2}`. -/
noncomputable def stefanTargetDecayB (α c₁ sr : ℝ) : ℝ := (1 / 8 : ℝ) * min (α / sr ^ 2) c₁
theorem stefanTargetDecayB_def (α c₁ sr : ℝ) :
    stefanTargetDecayB α c₁ sr = (1 / 8 : ℝ) * min (α / sr ^ 2) c₁ := rfl
@[simp, grind =] theorem stefanTargetDecayB_apply (α c₁ sr : ℝ) :
    stefanTargetDecayB α c₁ sr = (1 / 8 : ℝ) * min (α / sr ^ 2) c₁ := rfl

/-- Strict positivity $b > 0$ of `stefanTargetDecayB` for $\alpha, c_1, s_r > 0$. -/
theorem stefanTargetDecayB_pos {α c₁ sr : ℝ} (hα : 0 < α) (hc₁ : 0 < c₁) (hsr : 0 < sr) :
    0 < stefanTargetDecayB α c₁ sr := by
  rw [stefanTargetDecayB_apply]; exact mul_pos (by positivity) (lt_min (by positivity) hc₁)

/-- Explicit positive coupling threshold $\varepsilon^*(\alpha, \beta, c_1, s_r) > 0$ ensuring the
target Lyapunov dissipation inequality `\eqref{app:dotV2}` on $(0, \varepsilon^*)$. -/
noncomputable def stefanTargetEpsStar (α β c₁ sr : ℝ) : ℝ :=
  min (Real.sqrt (α * c₁) / β)
    (min (3 / (8 * (2 * β * sr / α + β ^ 2 * sr / α ^ 2 + 9 * c₁ * sr ^ 3 / α)))
      (15 * c₁ / (16 * β * (3 / (8 * sr) + 3 * Real.sqrt (α * c₁) / α + 9 * c₁ * sr / α +
        (2 * β / α + β ^ 2 / α ^ 2 + 9 * c₁ * sr ^ 2 / α) * (Real.sqrt (α * c₁) / β)))))
theorem stefanTargetEpsStar_def (α β c₁ sr : ℝ) : stefanTargetEpsStar α β c₁ sr =
    min (Real.sqrt (α * c₁) / β)
      (min (3 / (8 * (2 * β * sr / α + β ^ 2 * sr / α ^ 2 + 9 * c₁ * sr ^ 3 / α)))
        (15 * c₁ / (16 * β * (3 / (8 * sr) + 3 * Real.sqrt (α * c₁) / α + 9 * c₁ * sr / α +
          (2 * β / α + β ^ 2 / α ^ 2 + 9 * c₁ * sr ^ 2 / α) * (Real.sqrt (α * c₁) / β))))) := rfl
@[simp, grind =] theorem stefanTargetEpsStar_apply (α β c₁ sr : ℝ) :
    stefanTargetEpsStar α β c₁ sr = min (Real.sqrt (α * c₁) / β)
      (min (3 / (8 * (2 * β * sr / α + β ^ 2 * sr / α ^ 2 + 9 * c₁ * sr ^ 3 / α)))
        (15 * c₁ / (16 * β * (3 / (8 * sr) + 3 * Real.sqrt (α * c₁) / α + 9 * c₁ * sr / α +
          (2 * β / α + β ^ 2 / α ^ 2 + 9 * c₁ * sr ^ 2 / α) * (Real.sqrt (α * c₁) / β))))) := rfl

/-- Strict positivity $\varepsilon^* > 0$ of `stefanTargetEpsStar` for $\alpha, \beta, c_1,
s_r > 0$. -/
theorem stefanTargetEpsStar_pos {α β c₁ sr : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hsr : 0 < sr) : 0 < stefanTargetEpsStar α β c₁ sr := by
  have hsqrt : 0 < Real.sqrt (α * c₁) := Real.sqrt_pos.mpr (mul_pos hα hc₁)
  rw [stefanTargetEpsStar_apply]
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- Half-range gain bound $\varepsilon^* \le \sqrt{\alpha c_1} / \beta$. -/
theorem stefanTargetEpsStar_le_sqrt_div (α β c₁ sr : ℝ) :
    stefanTargetEpsStar α β c₁ sr ≤ Real.sqrt (α * c₁) / β := min_le_left _ _

private lemma target_energy_integral_sub_eq
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T Tx : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s)
    (hq : ContinuousOn qc (Ioi 0))
    (hTx : ∀ τ > 0, ∀ x ∈ Icc 0 (s τ), HasDerivWithinAt (fun y ↦ T y τ) (Tx x τ) (Icc 0 (s τ)) x)
    {t₁ u : ℝ} (ht₁ : 0 < t₁) (htu : t₁ ≤ u) :
    (1 / (2 * α)) * (∫ x in (0 : ℝ)..(s u), stefanTargetW α β Tm sr c₁ ε T s x u ^ 2) -
      (1 / (2 * α)) * (∫ x in (0 : ℝ)..(s t₁), stefanTargetW α β Tm sr c₁ ε T s x t₁ ^ 2) =
      ∫ τ in t₁..u, ((1 / (2 * α)) * stefanTargetW α β Tm sr c₁ ε T s (s τ) τ ^ 2 * deriv s τ +
        stefanTargetW α β Tm sr c₁ ε T s (s τ) τ *
          stefanTargetWX α β Tm sr c₁ ε T Tx s (s τ) τ -
        stefanTargetW α β Tm sr c₁ ε T s 0 τ * stefanTargetWX α β Tm sr c₁ ε T Tx s 0 τ -
        (∫ x in (0 : ℝ)..(s τ), stefanTargetWX α β Tm sr c₁ ε T Tx s x τ ^ 2) +
        (deriv s τ * c₁ / (α * β)) * stefanRefError sr s τ *
          ∫ x in (0 : ℝ)..(s τ), stefanTargetW α β Tm sr c₁ ε T s x τ) := by
  obtain ⟨Tx₀, Txx₀, _, hTx₀_pos, hTxx₀_open, _, hTx₀_s, hint₀, hTx₀_rel, hstefan₀, _⟩ :=
    hsol.exists_derivatives_of_continuousOn_q hq
  let s' : ℝ → ℝ := fun τ ↦ -β * Tx₀ (s τ) τ
  have hs'_eq_deriv : ∀ τ > 0, deriv s τ = s' τ :=
    fun τ hτ ↦ ((hstefan₀ τ hτ.le).2.hasDerivAt (Ici_mem_nhds hτ)).deriv
  have hs_Icc : ContinuousOn s (Icc t₁ u) :=
    hsol.continuousOn_s.mono fun τ (hτ : τ ∈ Icc t₁ u) ↦ ht₁.le.trans hτ.1
  have hs'_Icc : ContinuousOn s' (Icc t₁ u) :=
    (hTx₀_s.mono fun τ (hτ : τ ∈ Icc t₁ u) ↦ ht₁.le.trans hτ.1).const_mul (-β)
  let K : Set (ℝ × ℝ) := stefanSlab s t₁ u
  have hw_K : ContinuousOn (Function.uncurry (stefanTargetW α β Tm sr c₁ ε T s)) K :=
    (continuousOn_stefanTargetW hsol).mono (stefanSlab_subset_stefanClosedDomain ht₁.le)
  have hwx_K : ContinuousOn (Function.uncurry (stefanTargetWX α β Tm sr c₁ ε T Tx s)) K :=
    (continuousOn_stefanTargetWX hsol hq hTx).mono (stefanSlab_subset_stefanPosTimeDomain ht₁)
  obtain ⟨tmin, htmin_mem, htmin_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t₁, left_mem_Icc.mpr htu⟩ hs_Icc
  set δ₀ : ℝ := s tmin / 3
  have hs_min_pos : 0 < s tmin := hsol.s_pos (ht₁.le.trans htmin_mem.1)
  have hδ₀_pos : 0 < δ₀ := div_pos hs_min_pos (by positivity)
  have h2δ₀_lt : ∀ τ ∈ Icc t₁ u, 2 * δ₀ < s τ := fun τ hτ ↦ by
    have := isMinOn_iff.mp htmin_le τ hτ; dsimp [δ₀]; linarith
  let H : ℝ × ℝ → ℝ := fun q ↦
    (1 / (2 * α)) * stefanTargetW α β Tm sr c₁ ε T s (s q.2 - q.1) q.2 ^ 2 * s' q.2 +
      stefanTargetW α β Tm sr c₁ ε T s (s q.2 - q.1) q.2 *
        stefanTargetWX α β Tm sr c₁ ε T Tx s (s q.2 - q.1) q.2 -
      stefanTargetW α β Tm sr c₁ ε T s q.1 q.2 * stefanTargetWX α β Tm sr c₁ ε T Tx s q.1 q.2 -
      (∫ y in q.1..(s q.2 - q.1), stefanTargetWX α β Tm sr c₁ ε T Tx s y q.2 ^ 2) +
      (s' q.2 * c₁ / (α * β)) * stefanRefError sr s q.2 *
        ∫ y in q.1..(s q.2 - q.1), stefanTargetW α β Tm sr c₁ ε T s y q.2
  have hsd_maps : MapsTo (fun q : ℝ × ℝ ↦ (s q.2 - q.1, q.2)) (Icc 0 δ₀ ×ˢ Icc t₁ u) K :=
    fun ⟨d, τ⟩ ⟨hd, hτ⟩ ↦ ⟨hτ, by linarith [hd.2, h2δ₀_lt τ hτ], by linarith [hd.1]⟩
  have hd_maps : MapsTo (fun q : ℝ × ℝ ↦ (q.1, q.2)) (Icc 0 δ₀ ×ˢ Icc t₁ u) K :=
    fun ⟨d, τ⟩ ⟨hd, hτ⟩ ↦ ⟨hτ, hd.1, by linarith [hd.2, h2δ₀_lt τ hτ]⟩
  have hsd_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (s q.2 - q.1, q.2)) (Icc 0 δ₀ ×ˢ Icc t₁ u) :=
    ((hs_Icc.comp continuousOn_snd mapsTo_snd_prod).sub continuousOn_fst).prodMk continuousOn_snd
  have hH_cont : ContinuousOn H (Icc 0 δ₀ ×ˢ Icc t₁ u) :=
    ((((((hw_K.comp hsd_cont hsd_maps).pow 2).const_mul (1 / (2 * α))).mul
      (hs'_Icc.comp continuousOn_snd mapsTo_snd_prod)).add
        ((hw_K.comp hsd_cont hsd_maps).mul (hwx_K.comp hsd_cont hsd_maps))).sub
          ((hw_K.comp continuousOn_id hd_maps).mul (hwx_K.comp continuousOn_id hd_maps)) |>.sub
      (continuousOn_retracted_slab_integral
        (f := fun y τ ↦ stefanTargetWX α β Tm sr c₁ ε T Tx s y τ ^ 2)
        htu hδ₀_pos.le hs_Icc (fun τ hτ ↦ (h2δ₀_lt τ hτ).le)
        ((hwx_K.pow 2).congr fun ⟨_, _⟩ _ ↦ rfl)) |>.add
      (((((hs'_Icc.comp continuousOn_snd mapsTo_snd_prod).mul_const c₁).div_const (α * β)).mul
        ((hs_Icc.comp continuousOn_snd mapsTo_snd_prod).sub continuousOn_const)).mul
          (continuousOn_retracted_slab_integral htu hδ₀_pos.le hs_Icc
            (fun τ hτ ↦ (h2δ₀_lt τ hτ).le) hw_K))).congr fun ⟨_, _⟩ _ ↦ rfl
  let Φ : ℝ → ℝ → ℝ := fun y τ ↦ (1 / (2 * α)) * stefanTargetW α β Tm sr c₁ ε T s y τ ^ 2
  let wt : ℝ → ℝ → ℝ := fun y τ ↦
    α * (Txx₀ y τ - (β * ε / α) * Tx₀ y τ + (c₁ / α) * stefanTempOffset Tm T y τ) +
      s' τ * (c₁ * β⁻¹) * stefanRefError sr s τ
  let Φt : ℝ → ℝ → ℝ := fun y τ ↦ (1 / α) * stefanTargetW α β Tm sr c₁ ε T s y τ * wt y τ
  have hΦ_K : ContinuousOn (Function.uncurry Φ) K :=
    ((hw_K.pow 2).const_mul (1 / (2 * α))).congr fun ⟨_, _⟩ _ ↦ rfl
  obtain ⟨pΦ, _, hpΦ⟩ := (isCompact_stefanSlab htu hs_Icc).exists_isMaxOn
    ⟨(0, t₁), ⟨left_mem_Icc.mpr htu, le_rfl, hsol.s_nonneg ht₁.le⟩⟩
    (continuous_abs.comp_continuousOn hΦ_K)
  set MΦ : ℝ := |Function.uncurry Φ pΦ|
  have hΦ_bd : ∀ p ∈ K, |Φ p.1 p.2| ≤ MΦ := fun p hp ↦ isMaxOn_iff.mp hpΦ p hp
  have hftc_δ : ∀ δ ∈ Ioo 0 δ₀,
      (∫ y in δ..(s u - δ), Φ y u) - (∫ y in δ..(s t₁ - δ), Φ y t₁) = ∫ τ in t₁..u, H (δ, τ) := by
    intro δ ⟨hδ_pos, hδ_lt0⟩
    have h2δ_lt : ∀ τ ∈ Icc t₁ u, 2 * δ < s τ :=
      fun τ hτ ↦ (mul_lt_mul_of_pos_left hδ_lt0 two_pos).trans (h2δ₀_lt τ hτ)
    have hw_open := (continuousOn_stefanTargetW (sr := sr) (c₁ := c₁) (ε := ε) hsol).mono
      (stefanOpenDomain_subset_stefanClosedDomain s)
    have hΦ_open : ContinuousOn (Function.uncurry Φ) (stefanOpenDomain s) :=
      ((hw_open.pow 2).const_mul (1 / (2 * α))).congr fun ⟨_, _⟩ _ ↦ rfl
    have hwt_open : ContinuousOn (Function.uncurry wt) (stefanOpenDomain s) :=
      (((((hTxx₀_open.sub ((hTx₀_pos.mono (stefanOpenDomain_subset_stefanPosTimeDomain s)).const_mul
        (β * ε / α))).add (((hsol.continuousOn_T.mono
          (stefanOpenDomain_subset_stefanClosedDomain s)).sub continuousOn_const).const_mul
            (c₁ / α))).const_mul α)).add
        ((((hTx₀_s.const_mul (-β)).comp continuousOn_snd
          fun _ (hp : _ ∈ stefanOpenDomain s) ↦ hp.1.le).mul_const (c₁ * β⁻¹)).mul
          ((hsol.continuousOn_s.comp continuousOn_snd
            fun _ (hp : _ ∈ stefanOpenDomain s) ↦ hp.1.le).sub continuousOn_const))).congr
          fun ⟨_, _⟩ _ ↦ rfl
    have hΦt_open : ContinuousOn (Function.uncurry Φt) (stefanOpenDomain s) :=
      ((hw_open.const_mul (1 / α)).mul hwt_open).congr fun ⟨_, _⟩ _ ↦ rfl
    have hdΦ : ∀ τ ∈ Icc t₁ u, ∀ y ∈ Ioo 0 (s τ), HasDerivAt (fun v ↦ Φ y v) (Φt y τ) τ :=
      fun τ hτ y hy ↦ by
        have hτ_pos : 0 < τ := ht₁.trans_le hτ.1
        have hdw := hasDerivAt_stefanTargetW_time (sr := sr) (c₁ := c₁) (ε := ε) hα hβ hsol
          hτ_pos hy (fun z hz ↦ (hint₀ τ hτ_pos z hz).1) (hint₀ τ hτ_pos y hy).2.1
        rw [hs'_eq_deriv τ hτ_pos] at hdw
        exact (((hdw.mul hdw).const_mul (1 / (2 * α))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by dsimp only [Φ, Pi.mul_apply]; ring)).congr_deriv (by
            dsimp only [Φt, wt]; set wy := stefanTargetW α β Tm sr c₁ ε T s y τ
            field_simp [hα.ne']; ring)
    rw [integral_retracted_upper_sub_eq ht₁ htu hδ_pos hs_Icc
      (fun τ hτ ↦ (hstefan₀ τ (ht₁.le.trans hτ.1)).2.mono
        fun v (hv : v ∈ Icc t₁ u) ↦ ht₁.le.trans hv.1) hs'_Icc h2δ_lt hΦ_open hΦt_open hdΦ]
    refine integral_congr fun τ hτ ↦ ?_; rw [uIcc_of_le htu] at hτ
    have hτ_pos : 0 < τ := ht₁.trans_le hτ.1
    have hle : δ ≤ s τ - δ := by linarith [h2δ_lt τ hτ]
    have hTx_eq_τ : ∀ y ∈ Icc 0 (s τ), Tx y τ = Tx₀ y τ := fun y hy ↦
      eq_of_hasDerivWithinAt_Icc (hsol.s_pos hτ_pos.le) hy (hTx τ hτ_pos y hy)
        (hTx₀_rel τ hτ_pos y hy)
    let wxx : ℝ → ℝ :=
      fun y ↦ Txx₀ y τ - (β * ε / α) * Tx₀ y τ + (c₁ / α) * stefanTempOffset Tm T y τ
    have hsub_K : MapsTo (fun y ↦ (y, τ)) (Icc δ (s τ - δ)) K :=
      fun y hy ↦ ⟨hτ, hδ_pos.le.trans hy.1, hy.2.trans (by linarith)⟩
    have hsub_open : MapsTo (fun y ↦ (y, τ)) (Icc δ (s τ - δ)) (stefanOpenDomain s) :=
      fun y hy ↦ ⟨hτ_pos, hδ_pos.trans_le hy.1, hy.2.trans_lt (by linarith)⟩
    have hw_slice : ContinuousOn (fun y ↦ stefanTargetW α β Tm sr c₁ ε T s y τ)
        (Icc δ (s τ - δ)) := (continuousOn_stefanTargetW_slice hsol hτ_pos.le).mono
      fun y hy ↦ ⟨hδ_pos.le.trans hy.1, hy.2.trans (by linarith)⟩
    have hwx_slice : ContinuousOn (fun y ↦ stefanTargetWX α β Tm sr c₁ ε T Tx s y τ)
        (Icc δ (s τ - δ)) :=
      (hwx_K.comp (continuousOn_id.prodMk continuousOn_const) hsub_K).congr fun _ _ ↦ rfl
    have hwwx_deriv : ∀ y ∈ Ioo δ (s τ - δ),
        HasDerivAt (fun z ↦ stefanTargetW α β Tm sr c₁ ε T s z τ *
            stefanTargetWX α β Tm sr c₁ ε T Tx s z τ)
          (stefanTargetWX α β Tm sr c₁ ε T Tx s y τ ^ 2 +
            stefanTargetW α β Tm sr c₁ ε T s y τ * wxx y) y := fun y hy ↦ by
      have hy_open : y ∈ Ioo 0 (s τ) := ⟨hδ_pos.trans hy.1, hy.2.trans (by linarith)⟩
      have hdw_y := hasDerivAt_stefanTargetW_space (sr := sr) (c₁ := c₁) (ε := ε) hβ hsol
        hτ_pos.le hy_open
        ((hTx_eq_τ y (Ioo_subset_Icc_self hy_open)).symm ▸ (hint₀ τ hτ_pos y hy_open).1)
      have hdwx_y : HasDerivAt (fun z ↦ stefanTargetWX α β Tm sr c₁ ε T Tx s z τ) (wxx y) y :=
        (hasDerivAt_stefanTargetWX_space (sr := sr) (c₁ := c₁) (ε := ε) hsol hτ_pos.le hy_open
          (hint₀ τ hτ_pos y hy_open).1 (hint₀ τ hτ_pos y hy_open).2.1).congr_of_eventuallyEq (by
            filter_upwards [Ioo_mem_nhds hy_open.1 hy_open.2] with z hz
            simp only [stefanTargetWX_apply, stefanBackstepFwdX_apply,
              hTx_eq_τ z (Ioo_subset_Icc_self hz)])
      exact ((hdw_y.mul hdwx_y).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hwxx_cont : ContinuousOn wxx (Icc δ (s τ - δ)) :=
      (((hTxx₀_open.comp (continuousOn_id.prodMk continuousOn_const) hsub_open).sub
        (((hTx₀_pos.mono (stefanOpenDomain_subset_stefanPosTimeDomain s)).comp
          (continuousOn_id.prodMk continuousOn_const) hsub_open).const_mul (β * ε / α))).add
        ((((hsol.continuousOn_T.mono (stefanOpenDomain_subset_stefanClosedDomain s)).comp
          (continuousOn_id.prodMk continuousOn_const) hsub_open).sub
          continuousOn_const).const_mul (c₁ / α))).congr fun _ _ ↦ rfl
    have hwx2_int : IntervalIntegrable
        (fun y ↦ stefanTargetWX α β Tm sr c₁ ε T Tx s y τ ^ 2) volume δ (s τ - δ) :=
      (hwx_slice.pow 2).intervalIntegrable_of_Icc hle
    have hwwxx_int : IntervalIntegrable
        (fun y ↦ stefanTargetW α β Tm sr c₁ ε T s y τ * wxx y) volume δ (s τ - δ) :=
      (hw_slice.mul hwxx_cont).intervalIntegrable_of_Icc hle
    have hw_int := hw_slice.intervalIntegrable_of_Icc (μ := volume) hle
    have hftc := integral_eq_sub_of_hasDerivAt_of_le hle (hw_slice.mul hwx_slice) hwwx_deriv
      (hwx2_int.add hwwxx_int)
    rw [integral_add hwx2_int hwwxx_int] at hftc
    set c_lin : ℝ := (s' τ * c₁ / (α * β)) * stefanRefError sr s τ
    have hΦt_eq : (∫ y in δ..(s τ - δ), Φt y τ) =
        (∫ y in δ..(s τ - δ), stefanTargetW α β Tm sr c₁ ε T s y τ * wxx y) +
          c_lin * ∫ y in δ..(s τ - δ), stefanTargetW α β Tm sr c₁ ε T s y τ := by
      have hpt : (fun y ↦ Φt y τ) = fun y ↦ stefanTargetW α β Tm sr c₁ ε T s y τ * wxx y +
          c_lin * stefanTargetW α β Tm sr c₁ ε T s y τ := funext fun y ↦ by
        dsimp only [Φt, wt, wxx, c_lin]
        set wy := stefanTargetW α β Tm sr c₁ ε T s y τ
        set wxxy := Txx₀ y τ - (β * ε / α) * Tx₀ y τ + (c₁ / α) * stefanTempOffset Tm T y τ
        field_simp [hα.ne', hβ.ne']
      rw [hpt, integral_add hwwxx_int (hw_int.const_mul c_lin), intervalIntegral.integral_const_mul]
    rw [hΦt_eq]; dsimp only [Φ, H, c_lin]; dsimp only [Pi.mul_apply, Pi.pow_apply] at hftc; linarith
  have herr_δ : ∀ δ ∈ Ioo 0 δ₀, ∀ τ ∈ Icc t₁ u,
      |(∫ y in (0 : ℝ)..(s τ - 0), Φ y τ) - ∫ y in δ..(s τ - δ), Φ y τ| ≤ 2 * MΦ * δ := by
    intro δ ⟨hδ_pos, hδ_lt0⟩ τ hτ; simp only [sub_zero]
    have h2δ : 2 * δ < s τ := (mul_lt_mul_of_pos_left hδ_lt0 two_pos).trans (h2δ₀_lt τ hτ)
    have hc : ContinuousOn (fun y ↦ Φ y τ) (Icc 0 (s τ)) :=
      (((continuousOn_stefanTargetW_slice (sr := sr) (c₁ := c₁) (ε := ε) hsol
        (ht₁.le.trans hτ.1)).pow 2).const_mul (1 / (2 * α))).congr fun _ _ ↦ rfl
    have hs1 := integral_sub_left_of_continuousOn 0 (s τ - δ) (s τ) (by linarith) (by linarith) hc
    have hs2 := integral_sub_left_of_continuousOn 0 δ (s τ - δ) hδ_pos.le (by linarith)
      (hc.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩)
    rw [show (∫ y in (0 : ℝ)..(s τ), Φ y τ) - (∫ y in δ..(s τ - δ), Φ y τ) =
      (∫ y in (0 : ℝ)..δ, Φ y τ) + ∫ y in (s τ - δ)..(s τ), Φ y τ by linarith]
    have hb1 : |∫ y in (0 : ℝ)..δ, Φ y τ| ≤ MΦ * δ := (abs_integral_le_mul_sub hδ_pos.le
      fun y hy ↦ hΦ_bd (y, τ) ⟨hτ, hy.1, hy.2.trans (by linarith)⟩).trans_eq (by ring)
    have hb2 : |∫ y in (s τ - δ)..(s τ), Φ y τ| ≤ MΦ * δ :=
      (abs_integral_le_mul_sub (by linarith : s τ - δ ≤ s τ) fun y hy ↦
        hΦ_bd (y, τ) ⟨hτ, (by linarith : 0 ≤ s τ - δ).trans hy.1, hy.2⟩).trans_eq (by ring)
    linarith [abs_add_le (∫ y in (0 : ℝ)..δ, Φ y τ) (∫ y in (s τ - δ)..(s τ), Φ y τ)]
  have hmain := eq_integral_of_retracted_family (I := fun d τ ↦ ∫ y in d..(s τ - d), Φ y τ)
    (C := 2 * MΦ) htu hδ₀_pos (by positivity) hH_cont hftc_δ herr_δ
  simp only [sub_zero] at hmain; dsimp only [Φ] at hmain
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, hmain]
  refine integral_congr fun τ hτ ↦ ?_; rw [uIcc_of_le htu] at hτ; dsimp only [H]
  rw [sub_zero, hs'_eq_deriv τ (ht₁.trans_le hτ.1)]

/-- Exact time derivative of `stefanTargetLyapunov` at every $t > 0$ ($\alpha, \beta > 0$) along
any classical Stefan solution with $q_c$ continuous on $(0, \infty)$:
$\dot V(t) = -\int_0^{s(t)} w_x(x, t)^2\,\mathrm{d}x - \frac{\varepsilon c_1}{\beta} X(t)^2 -
w(0, t) w_x(0, t) + \dot s(t)\bigl(\frac{\varepsilon^2}{2\alpha} X(t)^2 + \frac{c_1}{\alpha\beta}
X(t)\int_0^{s(t)} w(x, t)\,\mathrm{d}x\bigr)$. -/
theorem hasDerivAt_stefanTargetLyapunov
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T Tx : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s)
    (hq : ContinuousOn qc (Ioi 0)) {t : ℝ} (ht : 0 < t)
    (hTx : ∀ τ > 0, ∀ x ∈ Icc 0 (s τ), HasDerivWithinAt (fun y ↦ T y τ) (Tx x τ) (Icc 0 (s τ)) x) :
    HasDerivAt (stefanTargetLyapunov α β Tm sr c₁ ε T s)
      (-(∫ x in (0 : ℝ)..(s t), stefanTargetWX α β Tm sr c₁ ε T Tx s x t ^ 2) -
        (ε * c₁ / β) * stefanRefError sr s t ^ 2 -
        stefanTargetW α β Tm sr c₁ ε T s 0 t * stefanTargetWX α β Tm sr c₁ ε T Tx s 0 t +
        deriv s t * ((ε ^ 2 / (2 * α)) * stefanRefError sr s t ^ 2 +
          (c₁ / (α * β)) * stefanRefError sr s t *
            ∫ x in (0 : ℝ)..(s t), stefanTargetW α β Tm sr c₁ ε T s x t)) t := by
  set t₁ : ℝ := t / 2; set t₂ : ℝ := t + 1
  have ht₁_pos : 0 < t₁ := half_pos ht
  have ht_Ioo : t ∈ Ioo t₁ t₂ := ⟨half_lt_self ht, by dsimp [t₂]; linarith⟩
  have ht₁₂ : t₁ ≤ t₂ := (ht_Ioo.1.trans ht_Ioo.2).le
  let E : ℝ → ℝ :=
    fun τ ↦ (1 / (2 * α)) * ∫ x in (0 : ℝ)..(s τ), stefanTargetW α β Tm sr c₁ ε T s x τ ^ 2
  let GE : ℝ → ℝ := fun τ ↦
    (1 / (2 * α)) * stefanTargetW α β Tm sr c₁ ε T s (s τ) τ ^ 2 * deriv s τ +
      stefanTargetW α β Tm sr c₁ ε T s (s τ) τ * stefanTargetWX α β Tm sr c₁ ε T Tx s (s τ) τ -
      stefanTargetW α β Tm sr c₁ ε T s 0 τ * stefanTargetWX α β Tm sr c₁ ε T Tx s 0 τ -
      (∫ x in (0 : ℝ)..(s τ), stefanTargetWX α β Tm sr c₁ ε T Tx s x τ ^ 2) +
      (deriv s τ * c₁ / (α * β)) * stefanRefError sr s τ *
        ∫ x in (0 : ℝ)..(s τ), stefanTargetW α β Tm sr c₁ ε T s x τ
  have hs_Icc := hsol.continuousOn_s.mono fun τ (hτ : τ ∈ Icc t₁ t₂) ↦ ht₁_pos.le.trans hτ.1
  have hs'_Icc := hsol.continuousOn_deriv_s.mono fun τ (hτ : τ ∈ Icc t₁ t₂) ↦ ht₁_pos.trans_le hτ.1
  have hw_K := (continuousOn_stefanTargetW (sr := sr) (c₁ := c₁) (ε := ε) hsol).mono
    (stefanSlab_subset_stefanClosedDomain ht₁_pos.le (t₂ := t₂))
  have hwx_K := (continuousOn_stefanTargetWX (sr := sr) (c₁ := c₁) (ε := ε) hsol hq hTx).mono
    (stefanSlab_subset_stefanPosTimeDomain ht₁_pos (t₂ := t₂))
  have hs_K : MapsTo (fun τ ↦ (s τ, τ)) (Icc t₁ t₂) (stefanSlab s t₁ t₂) :=
    fun τ hτ ↦ ⟨hτ, hsol.s_nonneg (ht₁_pos.le.trans hτ.1), le_rfl⟩
  have h0_K : MapsTo (fun τ ↦ ((0 : ℝ), τ)) (Icc t₁ t₂) (stefanSlab s t₁ t₂) :=
    fun τ hτ ↦ ⟨hτ, le_rfl, hsol.s_nonneg (ht₁_pos.le.trans hτ.1)⟩
  have hGE_cont : ContinuousOn GE (Icc t₁ t₂) := by
    have hws_c := hw_K.comp (hs_Icc.prodMk continuousOn_id) hs_K
    have hwxs_c := hwx_K.comp (hs_Icc.prodMk continuousOn_id) hs_K
    have hw0_c := hw_K.comp (continuousOn_const.prodMk continuousOn_id) h0_K
    have hwx0_c := hwx_K.comp (continuousOn_const.prodMk continuousOn_id) h0_K
    exact ((((continuousOn_const.mul (hws_c.pow 2)).mul hs'_Icc).add (hws_c.mul hwxs_c)).sub
      (hw0_c.mul hwx0_c)).sub
      (continuousOn_slab_upper_integral
        (f := fun x τ ↦ stefanTargetWX α β Tm sr c₁ ε T Tx s x τ ^ 2) ht₁₂ hs_Icc
        (fun τ hτ ↦ hsol.s_nonneg (ht₁_pos.le.trans hτ.1))
        ((hwx_K.pow 2).congr fun ⟨_, _⟩ _ ↦ rfl)) |>.add
      ((((hs'_Icc.mul continuousOn_const).div_const (α * β)).mul
        (hs_Icc.sub continuousOn_const)).mul (continuousOn_slab_upper_integral ht₁₂ hs_Icc
          (fun τ hτ ↦ hsol.s_nonneg (ht₁_pos.le.trans hτ.1)) hw_K))
  have hdE : HasDerivAt E (GE t) t := hasDerivAt_of_sub_eq_integral ht_Ioo hGE_cont fun u hu ↦
    target_energy_integral_sub_eq hα hβ hsol hq hTx ht₁_pos hu.1
  have hdX := hasDerivAt_stefanRefError_target (sr := sr) (c₁ := c₁) (ε := ε) hβ hsol ht
    (hTx t ht (s t) ⟨hsol.s_nonneg ht.le, le_rfl⟩)
  have hdX_sq : HasDerivAt (fun τ ↦ (ε / (2 * β)) * stefanRefError sr s τ ^ 2)
      ((ε / β) * stefanRefError sr s t *
        (-c₁ * stefanRefError sr s t - β * stefanTargetWX α β Tm sr c₁ ε T Tx s (s t) t)) t :=
    (((hdX.mul hdX).const_mul (ε / (2 * β))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)).congr_deriv (by
        set wxs := stefanTargetWX α β Tm sr c₁ ε T Tx s (s t) t; field_simp [hβ.ne']; ring)
  have hws_eq := stefanTargetW_interface_eq (sr := sr) (c₁ := c₁) (ε := ε) hsol ht.le
  refine ((hdE.add hdX_sq).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · simp only [stefanTargetLyapunov_apply, E, Pi.add_apply]
  · dsimp only [GE]; rw [hws_eq]
    set wxs := stefanTargetWX α β Tm sr c₁ ε T Tx s (s t) t
    set w0 := stefanTargetW α β Tm sr c₁ ε T s 0 t
    set wx0 := stefanTargetWX α β Tm sr c₁ ε T Tx s 0 t
    set Wx := ∫ x in (0 : ℝ)..(s t), stefanTargetWX α β Tm sr c₁ ε T Tx s x t ^ 2
    set Iw := ∫ x in (0 : ℝ)..(s t), stefanTargetW α β Tm sr c₁ ε T s x t
    field_simp [hα.ne', hβ.ne']; ring

private lemma neg_two_mul_le_add_sq (a b : ℝ) : -2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma sq_le_two_mul_sub_add (a b : ℝ) : a ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - 2 * b)]

private lemma target_lyapunov_moving_term_le {α β c₁ sr ε s s' X : ℝ} {w : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsr : 0 < sr) (hε : 0 < ε)
    (hs0 : 0 ≤ s) (hs_le : s ≤ sr) (hs' : 0 ≤ s') (hw : ContinuousOn w (Icc 0 s)) :
    s' * ((ε ^ 2 / (2 * α)) * X ^ 2 + (c₁ / (α * β)) * X * ∫ x in (0 : ℝ)..s, w x) ≤
      stefanTargetGrowthA α β c₁ sr ε * s' *
        ((1 / (2 * α)) * (∫ x in (0 : ℝ)..s, w x ^ 2) + (ε / (2 * β)) * X ^ 2) := by
  set W : ℝ := ∫ x in (0 : ℝ)..s, w x ^ 2; set Iw : ℝ := ∫ x in (0 : ℝ)..s, w x
  have hW_nn : 0 ≤ W := integral_nonneg hs0 fun _ _ ↦ sq_nonneg _
  have hcs : Iw ^ 2 ≤ sr * W := sq_integral_zero_le_max_mul_integral_sq hs0 hs_le
    (hw.intervalIntegrable_of_Icc hs0) ((hw.pow 2).intervalIntegrable_of_Icc hs0)
  have hyoung : (c₁ / (α * β)) * X * Iw ≤
      (β * ε / (α ^ 2 * sr)) * Iw ^ 2 + (c₁ ^ 2 * sr / (4 * β ^ 3 * ε)) * X ^ 2 := by
    have hdiff : (β * ε / (α ^ 2 * sr)) * Iw ^ 2 + (c₁ ^ 2 * sr / (4 * β ^ 3 * ε)) * X ^ 2 -
        (c₁ / (α * β)) * X * Iw =
        (2 * β ^ 2 * ε * Iw - α * c₁ * sr * X) ^ 2 / (4 * α ^ 2 * β ^ 3 * ε * sr) := by
      field_simp [hα.ne', hβ.ne', hε.ne', hsr.ne']; ring
    linarith [div_nonneg (sq_nonneg (2 * β ^ 2 * ε * Iw - α * c₁ * sr * X))
      (by positivity : 0 ≤ 4 * α ^ 2 * β ^ 3 * ε * sr)]
  have hIw_W : (β * ε / (α ^ 2 * sr)) * Iw ^ 2 ≤ (β * ε / α ^ 2) * W :=
    (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by field_simp [hα.ne', hsr.ne'])
  set M : ℝ := max 1 (α * c₁ ^ 2 * sr / (2 * β ^ 3 * ε ^ 3))
  have h1_le_M : 1 ≤ M := le_max_left 1 (α * c₁ ^ 2 * sr / (2 * β ^ 3 * ε ^ 3))
  have hW_coeff : (β * ε / α ^ 2) * W ≤ (β * ε / α ^ 2) * M * W := by
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le_M hW_nn)
      (by positivity : 0 ≤ β * ε / α ^ 2)
    linarith [show (β * ε / α ^ 2) * (1 * W) = (β * ε / α ^ 2) * W by ring,
      show (β * ε / α ^ 2) * (M * W) = (β * ε / α ^ 2) * M * W by ring]
  have hX_coeff : (ε ^ 2 / (2 * α)) + (c₁ ^ 2 * sr / (4 * β ^ 3 * ε)) ≤ (ε ^ 2 / α) * M := by
    have hhalf : 1 / 2 + (α * c₁ ^ 2 * sr / (2 * β ^ 3 * ε ^ 3)) / 2 ≤ M := by
      linarith [h1_le_M, le_max_right 1 (α * c₁ ^ 2 * sr / (2 * β ^ 3 * ε ^ 3))]
    have hm := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ ε ^ 2 / α)
    linarith [show (ε ^ 2 / α) * (1 / 2 + (α * c₁ ^ 2 * sr / (2 * β ^ 3 * ε ^ 3)) / 2) =
      (ε ^ 2 / (2 * α)) + (c₁ ^ 2 * sr / (4 * β ^ 3 * ε)) by
        field_simp [hα.ne', hβ.ne', hε.ne']; ring]
  have hbrack : (ε ^ 2 / (2 * α)) * X ^ 2 + (c₁ / (α * β)) * X * Iw ≤
      stefanTargetGrowthA α β c₁ sr ε * ((1 / (2 * α)) * W + (ε / (2 * β)) * X ^ 2) := by
    have hA_exp : stefanTargetGrowthA α β c₁ sr ε * ((1 / (2 * α)) * W + (ε / (2 * β)) * X ^ 2) =
        (β * ε / α ^ 2) * M * W + (ε ^ 2 / α) * M * X ^ 2 := by
      rw [stefanTargetGrowthA_apply]; dsimp only [M]; field_simp [hα.ne', hβ.ne']
    linarith [mul_le_mul_of_nonneg_right hX_coeff (sq_nonneg X)]
  linarith [mul_le_mul_of_nonneg_left hbrack hs',
    show stefanTargetGrowthA α β c₁ sr ε * s' * ((1 / (2 * α)) * W + (ε / (2 * β)) * X ^ 2) =
      s' * (stefanTargetGrowthA α β c₁ sr ε * ((1 / (2 * α)) * W + (ε / (2 * β)) * X ^ 2)) by ring]

private lemma target_lyapunov_dissipative_term_le {α β k c₁ sr ε s X h₃ : ℝ} {w wx : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hc₁ : 0 < c₁) (hsr : 0 < sr)
    (hε : ε ∈ Ioo 0 (stefanTargetEpsStar α β c₁ sr)) (hs_pos : 0 < s) (hs_le : s ≤ sr)
    (hw : ContinuousOn w (Icc 0 s)) (hwx : ContinuousOn wx (Icc 0 s))
    (hdw : ∀ y ∈ Ioo 0 s, HasDerivAt w (wx y) y) (hws : w s = ε * X)
    (hwx0 : wx 0 = h₃ / k - (β / α) * ε * stefanBackstepInv α β c₁ ε s w X 0) :
    -(∫ x in (0 : ℝ)..s, wx x ^ 2) - (ε * c₁ / β) * X ^ 2 - w 0 * wx 0 ≤
      -stefanTargetDecayB α c₁ sr *
        ((1 / (2 * α)) * (∫ x in (0 : ℝ)..s, w x ^ 2) + (ε / (2 * β)) * X ^ 2) +
        (2 * sr / k ^ 2) * h₃ ^ 2 := by
  set W : ℝ := ∫ x in (0 : ℝ)..s, w x ^ 2; set Wx : ℝ := ∫ x in (0 : ℝ)..s, wx x ^ 2
  set Iψ : ℝ := ∫ y in (0 : ℝ)..s, stefanInvKernel α β c₁ ε (-y) * w y
  set ψs : ℝ := stefanInvKernel α β c₁ ε (-s)
  have hW_nn : 0 ≤ W := integral_nonneg hs_pos.le fun _ _ ↦ sq_nonneg _
  have hWx_nn : 0 ≤ Wx := integral_nonneg hs_pos.le fun _ _ ↦ sq_nonneg _
  have hwx_int := hwx.intervalIntegrable_of_Icc (μ := volume) hs_pos.le
  have hwx2_int := (hwx.pow 2).intervalIntegrable_of_Icc (μ := volume) hs_pos.le
  have hf_cont : ContinuousOn (fun y ↦ w y - ε * X) (Icc 0 s) := hw.sub continuousOn_const
  have hf0_sq : (w 0 - ε * X) ^ 2 ≤ sr * Wx :=
    sq_le_max_mul_integral_deriv_sq_of_right_eq_zero (f := fun y ↦ w y - ε * X) (f' := wx) (x := 0)
      hs_pos.le hf_cont (fun y hy ↦ (hdw y hy).sub_const (ε * X)) hwx_int hwx2_int hs_le
      (sub_eq_zero.mpr hws) ⟨le_rfl, hs_pos.le⟩
  have hw0_sq : w 0 ^ 2 ≤ 2 * ε ^ 2 * X ^ 2 + 2 * sr * Wx := by
    linarith [sq_le_two_mul_sub_add (w 0) (ε * X), show (ε * X) ^ 2 = ε ^ 2 * X ^ 2 by ring]
  have hW_le : W ≤ 2 * sr * ε ^ 2 * X ^ 2 + 2 * sr ^ 2 * Wx := by
    have hf_poinc := integral_sq_le_half_max_sq_mul_integral_deriv_sq_of_right_eq_zero
      (f := fun y ↦ w y - ε * X) (f' := wx) hs_pos.le hf_cont
      (fun y hy ↦ (hdw y hy).sub_const (ε * X)) hwx_int hwx2_int hs_le (sub_eq_zero.mpr hws)
    have hf2_int := (hf_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) hs_pos.le
    have hm := integral_mono_on hs_pos.le ((hw.pow 2).intervalIntegrable_of_Icc hs_pos.le)
      ((hf2_int.const_mul 2).add (intervalIntegrable_const (c := 2 * (ε * X) ^ 2)))
      fun x _ ↦ sq_le_two_mul_sub_add (w x) (ε * X)
    rw [integral_add (hf2_int.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hm
    simp only [Pi.pow_apply] at hm
    have hsX := (mul_le_mul_of_nonneg_right hs_le (by positivity : 0 ≤ 2 * (ε * X) ^ 2)).trans_eq
      (by ring : sr * (2 * (ε * X) ^ 2) = 2 * sr * ε ^ 2 * X ^ 2)
    linarith [mul_nonneg (sq_nonneg sr) hWx_nn]
  have hε_pos : 0 < ε := hε.1
  have hpoinc : -(1 / 8 : ℝ) * Wx - (1 / 16 : ℝ) * (ε * c₁ / β) * X ^ 2 ≤
      -stefanTargetDecayB α c₁ sr * ((1 / (2 * α)) * W + (ε / (2 * β)) * X ^ 2) +
        (1 / (8 * sr)) * ε ^ 2 * X ^ 2 := by
    rw [stefanTargetDecayB_apply]
    have hb1 := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left (α / sr ^ 2) c₁) (by positivity : (0 : ℝ) ≤ 1 / 8))
      (by positivity : 0 ≤ 1 / (2 * α))).trans_eq
      (by field_simp [hα.ne', hsr.ne']; ring :
        (1 / 8 : ℝ) * (α / sr ^ 2) * (1 / (2 * α)) = 1 / (16 * sr ^ 2))
    have hb2 := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right (α / sr ^ 2) c₁) (by positivity : (0 : ℝ) ≤ 1 / 8))
      (by positivity : 0 ≤ ε / (2 * β))).trans_eq
      (by ring : (1 / 8 : ℝ) * c₁ * (ε / (2 * β)) = (1 / 16 : ℝ) * (ε * c₁ / β))
    have hdiv_W := mul_le_mul_of_nonneg_left hW_le (by positivity : 0 ≤ 1 / (16 * sr ^ 2))
    linarith [mul_le_mul_of_nonneg_right hb1 hW_nn, mul_le_mul_of_nonneg_right hb2 (sq_nonneg X),
      show (1 / (16 * sr ^ 2)) * (2 * sr * ε ^ 2 * X ^ 2 + 2 * sr ^ 2 * Wx) =
        (1 / (8 * sr)) * ε ^ 2 * X ^ 2 + (1 / 8 : ℝ) * Wx by field_simp [hsr.ne']; ring]
  have hε_sqrt : ε < Real.sqrt (α * c₁) / β :=
    hε.2.trans_le (stefanTargetEpsStar_le_sqrt_div α β c₁ sr)
  have hε_half : ε ∈ Ioo 0 (Real.sqrt (α * c₁) / β) := ⟨hε_pos, hε_sqrt⟩
  set Mψ : ℝ := 3 * Real.sqrt (α * c₁) / β
  have hMψ_sq : Mψ ^ 2 = 9 * α * c₁ / β ^ 2 := by
    dsimp [Mψ]; rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hα.le hc₁.le)]; ring
  have hψs_abs : |ψs| ≤ Mψ :=
    abs_stefanInvKernel_le_three_mul_sqrt_div hα hβ hc₁ hε_half (neg_nonpos.mpr hs_pos.le)
  have hψs_sq : ψs ^ 2 ≤ 9 * α * c₁ / β ^ 2 :=
    hMψ_sq ▸ sq_abs ψs ▸ pow_le_pow_left₀ (abs_nonneg _) hψs_abs 2
  have hIψ_sq : Iψ ^ 2 ≤ (9 * α * c₁ * sr / β ^ 2) * W := by
    have hψ_cont :=
      (((continuous_stefanInvKernel α β c₁ ε).comp continuous_neg).continuousOn).mul hw
    have hcs := sq_integral_zero_le_max_mul_integral_sq hs_pos.le hs_le
      (hψ_cont.intervalIntegrable_of_Icc (μ := volume) hs_pos.le)
      ((hψ_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) hs_pos.le)
    have hmono : (∫ y in (0 : ℝ)..s, (stefanInvKernel α β c₁ ε (-y) * w y) ^ 2) ≤ Mψ ^ 2 * W := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_mono_on hs_pos.le ((hψ_cont.pow 2).intervalIntegrable_of_Icc hs_pos.le)
        (((hw.pow 2).intervalIntegrable_of_Icc hs_pos.le).const_mul (Mψ ^ 2)) fun y hy ↦ ?_
      have habs := abs_stefanInvKernel_le_three_mul_sqrt_div hα hβ hc₁ hε_half (neg_nonpos.mpr hy.1)
      rw [mul_pow, ← sq_abs (stefanInvKernel α β c₁ ε (-y))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg _)
    exact hcs.trans ((mul_le_mul_of_nonneg_left hmono hsr.le).trans_eq (by rw [hMψ_sq]; ring))
  have hbnd_exp : -w 0 * wx 0 = -(w 0 * h₃ / k) + (β * ε / α) * w 0 ^ 2 -
      (β ^ 2 * ε / α ^ 2) * (w 0 * Iψ) - (β * ε / α) * ψs * w 0 * X := by
    rw [hwx0, stefanBackstepInv_apply,
      show (∫ y in (0 : ℝ)..s, stefanInvKernel α β c₁ ε (0 - y) * w y) = Iψ from
        integral_congr fun _ _ ↦ by rw [zero_sub], zero_sub]; ring
  have htermA : -(w 0 * h₃ / k) ≤ (1 / (4 * sr)) * ε ^ 2 * X ^ 2 + (1 / 4 : ℝ) * Wx +
      (2 * sr / k ^ 2) * h₃ ^ 2 := by
    have hsq : 0 ≤ (k * w 0 + 4 * sr * h₃) ^ 2 / (8 * sr * k ^ 2) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hid : (k * w 0 + 4 * sr * h₃) ^ 2 / (8 * sr * k ^ 2) =
        (1 / (8 * sr)) * w 0 ^ 2 + (2 * sr / k ^ 2) * h₃ ^ 2 + w 0 * h₃ / k := by
      field_simp [hsr.ne', hk.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hw0_sq (by positivity : 0 ≤ 1 / (8 * sr)),
      show (1 / (8 * sr)) * (2 * ε ^ 2 * X ^ 2 + 2 * sr * Wx) =
        (1 / (4 * sr)) * ε ^ 2 * X ^ 2 + (1 / 4 : ℝ) * Wx by field_simp [hsr.ne']; ring]
  have htermB : (β * ε / α) * w 0 ^ 2 ≤
      (2 * β / α) * ε ^ 3 * X ^ 2 + (2 * β * sr / α) * ε * Wx :=
    (mul_le_mul_of_nonneg_left hw0_sq (by positivity)).trans_eq (by ring)
  have htermC : -(β ^ 2 * ε / α ^ 2) * (w 0 * Iψ) ≤
      (β ^ 2 / α ^ 2 + 9 * c₁ * sr ^ 2 / α) * ε ^ 3 * X ^ 2 +
        (β ^ 2 * sr / α ^ 2 + 9 * c₁ * sr ^ 3 / α) * ε * Wx := by
    have hm1 := mul_le_mul_of_nonneg_left (neg_two_mul_le_add_sq (w 0) Iψ)
      (by positivity : 0 ≤ β ^ 2 * ε / (2 * α ^ 2))
    have hm2 := mul_le_mul_of_nonneg_left
      (add_le_add hw0_sq (hIψ_sq.trans (mul_le_mul_of_nonneg_left hW_le (by positivity))))
      (by positivity : 0 ≤ β ^ 2 * ε / (2 * α ^ 2))
    linarith [show -(β ^ 2 * ε / α ^ 2) * (w 0 * Iψ) =
        (β ^ 2 * ε / (2 * α ^ 2)) * (-2 * (w 0 * Iψ)) by ring,
      show (β ^ 2 * ε / (2 * α ^ 2)) * ((2 * ε ^ 2 * X ^ 2 + 2 * sr * Wx) +
          (9 * α * c₁ * sr / β ^ 2) * (2 * sr * ε ^ 2 * X ^ 2 + 2 * sr ^ 2 * Wx)) =
        (β ^ 2 / α ^ 2 + 9 * c₁ * sr ^ 2 / α) * ε ^ 3 * X ^ 2 +
          (β ^ 2 * sr / α ^ 2 + 9 * c₁ * sr ^ 3 / α) * ε * Wx by field_simp [hα.ne', hβ.ne']]
  have htermD : -(β * ε / α) * ψs * w 0 * X ≤
      (1 / 4 : ℝ) * Wx + (3 * Real.sqrt (α * c₁) / α + 9 * c₁ * sr / α) * ε ^ 2 * X ^ 2 := by
    set d0 : ℝ := w 0 - ε * X
    have hsplit : -(β * ε / α) * ψs * w 0 * X =
        -(β * ε ^ 2 / α) * ψs * X ^ 2 - (β * ε / α) * ψs * d0 * X := by dsimp [d0]; ring
    have hd1 : -(β * ε ^ 2 / α) * ψs * X ^ 2 ≤ (3 * Real.sqrt (α * c₁) / α) * ε ^ 2 * X ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left ((neg_le_abs ψs).trans hψs_abs)
        (by positivity : 0 ≤ (β * ε ^ 2 / α) * X ^ 2)
      linarith [show (β * ε ^ 2 / α) * X ^ 2 * Mψ =
        (3 * Real.sqrt (α * c₁) / α) * ε ^ 2 * X ^ 2 by dsimp [Mψ]; field_simp [hα.ne', hβ.ne']]
    have hd2 : -(β * ε / α) * ψs * d0 * X ≤
        (1 / 4 : ℝ) * Wx + (9 * c₁ * sr / α) * ε ^ 2 * X ^ 2 := by
      have hsq : 0 ≤ (d0 + 2 * sr * (β * ε / α) * ψs * X) ^ 2 / (4 * sr) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (d0 + 2 * sr * (β * ε / α) * ψs * X) ^ 2 / (4 * sr) =
          (1 / (4 * sr)) * d0 ^ 2 + sr * (β * ε / α) ^ 2 * ψs ^ 2 * X ^ 2 +
            (β * ε / α) * ψs * d0 * X := by field_simp [hsr.ne']; ring
      have hd0_part : (1 / (4 * sr)) * d0 ^ 2 ≤ (1 / 4 : ℝ) * Wx :=
        (mul_le_mul_of_nonneg_left hf0_sq (by positivity)).trans_eq (by field_simp [hsr.ne'])
      have hm := mul_le_mul_of_nonneg_left hψs_sq (by positivity : 0 ≤ sr * (β * ε / α) ^ 2 * X ^ 2)
      linarith [show sr * (β * ε / α) ^ 2 * X ^ 2 * ψs ^ 2 =
          sr * (β * ε / α) ^ 2 * ψs ^ 2 * X ^ 2 by ring,
        show sr * (β * ε / α) ^ 2 * X ^ 2 * (9 * α * c₁ / β ^ 2) =
          (9 * c₁ * sr / α) * ε ^ 2 * X ^ 2 by field_simp [hα.ne', hβ.ne']]
    linarith
  set K₁ : ℝ := 2 * β * sr / α + β ^ 2 * sr / α ^ 2 + 9 * c₁ * sr ^ 3 / α
  set K₃ : ℝ := 2 * β / α + β ^ 2 / α ^ 2 + 9 * c₁ * sr ^ 2 / α
  set K₂ : ℝ := 3 / (8 * sr) + 3 * Real.sqrt (α * c₁) / α + 9 * c₁ * sr / α +
    K₃ * (Real.sqrt (α * c₁) / β)
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  have hK₂_pos : 0 < K₂ := by dsimp [K₂, K₃]; positivity
  have hε_K₁ : K₁ * ε ≤ 3 / 8 := by
    have hle : ε ≤ 3 / (8 * K₁) := by
      have := hε.2; rw [stefanTargetEpsStar_apply] at this
      exact this.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (mul_le_mul_of_nonneg_left hle hK₁_pos.le).trans_eq (by field_simp [hK₁_pos.ne'])
  have hε_K₂ : K₂ * ε ≤ (15 / 16 : ℝ) * (c₁ / β) := by
    have hle : ε ≤ 15 * c₁ / (16 * β * K₂) := by
      have := hε.2; rw [stefanTargetEpsStar_apply] at this
      exact this.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left hle hK₂_pos.le).trans_eq (by field_simp [hK₂_pos.ne', hβ.ne'])
  have hε3_le : K₃ * ε ^ 3 * X ^ 2 ≤ K₃ * (Real.sqrt (α * c₁) / β) * ε ^ 2 * X ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hε_sqrt.le
      (by dsimp [K₃]; positivity : 0 ≤ K₃ * ε ^ 2 * X ^ 2)
    linarith [show K₃ * ε ^ 2 * X ^ 2 * ε = K₃ * ε ^ 3 * X ^ 2 by ring,
      show K₃ * ε ^ 2 * X ^ 2 * (Real.sqrt (α * c₁) / β) =
        K₃ * (Real.sqrt (α * c₁) / β) * ε ^ 2 * X ^ 2 by ring]
  have hbnd_tot : -w 0 * wx 0 ≤ (1 / 2 + K₁ * ε) * Wx +
      ((1 / (4 * sr) + 3 * Real.sqrt (α * c₁) / α + 9 * c₁ * sr / α +
        K₃ * (Real.sqrt (α * c₁) / β)) * ε ^ 2 * X ^ 2) + (2 * sr / k ^ 2) * h₃ ^ 2 := calc
    -w 0 * wx 0 = (-(w 0 * h₃ / k) + (β * ε / α) * w 0 ^ 2) +
        (-(β ^ 2 * ε / α ^ 2) * (w 0 * Iψ) + (-(β * ε / α) * ψs * w 0 * X)) := by
      rw [hbnd_exp]; ring
    _ ≤ _ := add_le_add (add_le_add htermA htermB) (add_le_add htermC htermD)
    _ = (1 / 2 + K₁ * ε) * Wx +
        ((1 / (4 * sr) + 3 * Real.sqrt (α * c₁) / α + 9 * c₁ * sr / α) * ε ^ 2 * X ^ 2 +
          K₃ * ε ^ 3 * X ^ 2) + (2 * sr / k ^ 2) * h₃ ^ 2 := by dsimp only [K₁, K₃]; ring
    _ ≤ (1 / 2 + K₁ * ε) * Wx +
        ((1 / (4 * sr) + 3 * Real.sqrt (α * c₁) / α + 9 * c₁ * sr / α) * ε ^ 2 * X ^ 2 +
          K₃ * (Real.sqrt (α * c₁) / β) * ε ^ 2 * X ^ 2) + (2 * sr / k ^ 2) * h₃ ^ 2 := by gcongr
    _ = _ := by ring
  have hWx_rem : (-7 / 8 + 1 / 2 + K₁ * ε) * Wx ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hWx_nn
  have hX_rem : (K₂ * ε - (15 / 16 : ℝ) * (c₁ / β)) * (ε * X ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  calc -Wx - (ε * c₁ / β) * X ^ 2 - w 0 * wx 0
      = -Wx - (ε * c₁ / β) * X ^ 2 + (-w 0 * wx 0) := by ring
    _ ≤ -Wx - (ε * c₁ / β) * X ^ 2 + ((1 / 2 + K₁ * ε) * Wx +
          ((1 / (4 * sr) + 3 * Real.sqrt (α * c₁) / α + 9 * c₁ * sr / α +
            K₃ * (Real.sqrt (α * c₁) / β)) * ε ^ 2 * X ^ 2) +
          (2 * sr / k ^ 2) * h₃ ^ 2) := add_le_add_right hbnd_tot _
    _ = (-(1 / 8 : ℝ) * Wx - (1 / 16 : ℝ) * (ε * c₁ / β) * X ^ 2 - (1 / (8 * sr)) * ε ^ 2 * X ^ 2) +
          (-7 / 8 + 1 / 2 + K₁ * ε) * Wx + (K₂ * ε - (15 / 16 : ℝ) * (c₁ / β)) * (ε * X ^ 2) +
          (2 * sr / k ^ 2) * h₃ ^ 2 := by dsimp only [K₂]; ring
    _ ≤ -stefanTargetDecayB α c₁ sr * ((1 / (2 * α)) * W + (ε / (2 * β)) * X ^ 2) +
          0 + 0 + (2 * sr / k ^ 2) * h₃ ^ 2 := by gcongr; linarith [hpoinc]
    _ = -stefanTargetDecayB α c₁ sr * ((1 / (2 * α)) * W + (ε / (2 * β)) * X ^ 2) +
          (2 * sr / k ^ 2) * h₃ ^ 2 := by ring

/-- **Target Lyapunov Dissipation Inequality (`\eqref{app:dotV2}`)**: for $\alpha, \beta, k, c_1,
s_r > 0$, $\varepsilon \in (0, \varepsilon^*)$, and any classical Stefan solution with continuous
nonnegative flux $q_c \ge 0$ on $[0, \infty)$ and initial superheating $T_0 \ge T_{\mathrm{m}}$, at
every $t > 0$ with $s(t) \le s_r$ the Lyapunov functional $V$ is differentiable with
$\dot V(t) \le -b V(t) + \frac{2 s_r}{k^2} h_3(t)^2 + a \dot s(t) V(t)$. -/
theorem hasDerivAt_stefanTargetLyapunov_le
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hc₁ : 0 < c₁) (hsr : 0 < sr)
    (hε : ε ∈ Ioo 0 (stefanTargetEpsStar α β c₁ sr))
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) (hqc_cont : ContinuousOn qc (Ici 0))
    (hT₀ : ∀ x ∈ Icc 0 s₀, Tm ≤ T₀ x) (hqc_nn : ∀ τ ≥ 0, 0 ≤ qc τ)
    {t : ℝ} (ht : 0 < t) (hs_le : s t ≤ sr) :
    ∃ dV : ℝ, HasDerivAt (stefanTargetLyapunov α β Tm sr c₁ ε T s) dV t ∧
      dV ≤ -stefanTargetDecayB α c₁ sr * stefanTargetLyapunov α β Tm sr c₁ ε T s t +
        (2 * sr / k ^ 2) * stefanBarrierH3 α β k Tm sr c₁ T s qc t ^ 2 +
        stefanTargetGrowthA α β c₁ sr ε * deriv s t *
          stefanTargetLyapunov α β Tm sr c₁ ε T s t := by
  have hqc_pos : ContinuousOn qc (Ioi 0) := hqc_cont.mono Ioi_subset_Ici_self
  obtain ⟨Tx, _, _, _, _, _, _, hint, hTx_rel, _, _⟩ :=
    hsol.exists_derivatives_of_continuousOn_q hqc_pos
  refine ⟨_, hasDerivAt_stefanTargetLyapunov (sr := sr) (c₁ := c₁) (ε := ε) hα hβ hsol hqc_pos
    ht hTx_rel, ?_⟩
  have hs'_nn := hsol.deriv_s_nonneg hα hβ hk hT₀
    (IsPiecewiseContinuousOnIci.of_continuousOn hqc_cont) hqc_nn ht
  have hw_cont := continuousOn_stefanTargetW_slice (sr := sr) (c₁ := c₁) (ε := ε) hsol ht.le
  have hwx_cont : ContinuousOn (fun x ↦ stefanTargetWX α β Tm sr c₁ ε T Tx s x t) (Icc 0 (s t)) :=
    (continuousOn_stefanTargetWX hsol hqc_pos hTx_rel).comp
      (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨ht, hx⟩
  have hε_lt2 : ε < 2 * Real.sqrt (α * c₁) / β :=
    (hε.2.trans_le (stefanTargetEpsStar_le_sqrt_div α β c₁ sr)).trans
      (div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr (mul_pos hα hc₁)]) hβ)
  have hwx0 := stefanTargetWX_zero_eq_tarBC2 (sr := sr) hα hβ hk hc₁ hε.1 hε_lt2 hsol hqc_pos ht
    (hTx_rel t ht 0 ⟨le_rfl, hsol.s_nonneg ht.le⟩)
  have hmov := target_lyapunov_moving_term_le (c₁ := c₁) hα hβ hsr hε.1 (hsol.s_nonneg ht.le)
    hs_le hs'_nn hw_cont (X := stefanRefError sr s t)
  have hdiss := target_lyapunov_dissipative_term_le hα hβ hk hc₁ hsr hε (hsol.s_pos ht.le) hs_le
    hw_cont hwx_cont
    (fun y hy ↦ hasDerivAt_stefanTargetW_space hβ hsol ht.le hy (hint t ht y hy).1)
    (stefanTargetW_interface_eq hsol ht.le) hwx0
  rw [stefanTargetLyapunov_apply]; linarith

/-- `deriv`-form target Lyapunov dissipation inequality (`\eqref{app:dotV2}`) at $t > 0$. -/
theorem deriv_stefanTargetLyapunov_le
    {α β k Tm s₀ sr c₁ ε : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hc₁ : 0 < c₁) (hsr : 0 < sr)
    (hε : ε ∈ Ioo 0 (stefanTargetEpsStar α β c₁ sr))
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) (hqc_cont : ContinuousOn qc (Ici 0))
    (hT₀ : ∀ x ∈ Icc 0 s₀, Tm ≤ T₀ x) (hqc_nn : ∀ τ ≥ 0, 0 ≤ qc τ)
    {t : ℝ} (ht : 0 < t) (hs_le : s t ≤ sr) :
    deriv (stefanTargetLyapunov α β Tm sr c₁ ε T s) t ≤
      -stefanTargetDecayB α c₁ sr * stefanTargetLyapunov α β Tm sr c₁ ε T s t +
        (2 * sr / k ^ 2) * stefanBarrierH3 α β k Tm sr c₁ T s qc t ^ 2 +
        stefanTargetGrowthA α β c₁ sr ε * deriv s t *
          stefanTargetLyapunov α β Tm sr c₁ ε T s t := by
  obtain ⟨dV, hdV, hle⟩ := hasDerivAt_stefanTargetLyapunov_le hα hβ hk hc₁ hsr hε hsol hqc_cont
    hT₀ hqc_nn ht hs_le
  rwa [hdV.deriv]

/-- Existential coupling-threshold formulation of `\eqref{app:dotV2}`: for $\alpha, \beta, k, c_1,
s_r > 0$, there exists $\varepsilon^* \in (0, \sqrt{\alpha c_1}/\beta]$ such that for all
$\varepsilon \in (0, \varepsilon^*)$, every classical Stefan solution with continuous nonnegative
flux $q_c \ge 0$, initial superheating $T_0 \ge T_{\mathrm{m}}$, and $s(t) \le s_r$ at $t > 0$
satisfies $\dot V(t) \le -b V(t) + \frac{2 s_r}{k^2} h_3(t)^2 + a \dot s(t) V(t)$. -/
theorem exists_epsStar_stefanTargetLyapunov_deriv_le
    {α β k c₁ sr : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hc₁ : 0 < c₁) (hsr : 0 < sr) :
    ∃ εStar > 0, εStar ≤ Real.sqrt (α * c₁) / β ∧
      ∀ ε ∈ Ioo 0 εStar, ∀ {Tm s₀ : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ},
        IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s → ContinuousOn qc (Ici 0) →
        (∀ x ∈ Icc 0 s₀, Tm ≤ T₀ x) → (∀ τ ≥ 0, 0 ≤ qc τ) → ∀ t > 0, s t ≤ sr →
          ∃ dV : ℝ, HasDerivAt (stefanTargetLyapunov α β Tm sr c₁ ε T s) dV t ∧
            dV ≤ -stefanTargetDecayB α c₁ sr * stefanTargetLyapunov α β Tm sr c₁ ε T s t +
              (2 * sr / k ^ 2) * stefanBarrierH3 α β k Tm sr c₁ T s qc t ^ 2 +
              stefanTargetGrowthA α β c₁ sr ε * deriv s t *
                stefanTargetLyapunov α β Tm sr c₁ ε T s t :=
  ⟨stefanTargetEpsStar α β c₁ sr, stefanTargetEpsStar_pos hα hβ hc₁ hsr,
    stefanTargetEpsStar_le_sqrt_div α β c₁ sr,
    fun _ hε _ _ _ _ _ _ hsol hqc_cont hT₀ hqc_nn _ ht hs_le ↦
      hasDerivAt_stefanTargetLyapunov_le hα hβ hk hc₁ hsr hε hsol hqc_cont hT₀ hqc_nn ht hs_le⟩

end TargetLyapunov

end Papers.arxiv_2210_01454
