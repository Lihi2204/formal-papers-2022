module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.LambDipole.Profile

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing

/-!
# Radial ODE Uniqueness for the QGSW Lamb Dipole

Proves the radial ODE uniqueness result (`radial_ode_uniqueness_lambDipole`) corresponding to the
polar-coordinate reduction in Section 4, Lemma `4.4` (`\label{lm3.4}`) of Lai–Qin–Zhan
(`arXiv:2206.02174v2`), together with the intended-domain inhabitation check
`lambRadialProfile_sub_satisfies_ode` verifying that `r ↦ lambRadialProfile lam W r - W * r`
satisfies all hypotheses at `a = lambRadius lam`.

## Main declarations

* `Papers.«arxiv-2206.02174».radial_ode_uniqueness_lambDipole`: uniqueness of `(a, η)` for the
  interior Bessel `J₁` / exterior Macdonald `K₁` free-boundary radial ODE system `(4.8)`–`(4.10)`
  (`\label{3.10}`, `\label{3.11}`, `\label{eq:3.12}`), forcing `a = lambRadius lam` and
  `η(r) + W * r = lambRadialProfile lam W r` on `(0, ∞)`.
* `Papers.«arxiv-2206.02174».lambRadialProfile_sub_satisfies_ode`: joint intended-domain
  non-vacuity verification on the constructed Lamb dipole profile.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`):
  - Section 4 (`\label{sect3}`), Lemma `4.4` (`\label{lm3.4}`), equations `(4.8)`–`(4.10)`
    (`\label{3.10}`, `\label{3.11}`, `\label{eq:3.12}`):
    `Papers.«arxiv-2206.02174».radial_ode_uniqueness_lambDipole`,
    `Papers.«arxiv-2206.02174».lambRadialProfile_sub_satisfies_ode`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2206_02174

private lemma contDiff_besselJ_one : ContDiff ℝ ∞ (Real.besselJ 1) := by
  simpa using Real.contDiff_besselJ_int 1

/-- Uniqueness for the free-boundary radial Bessel ODE system of the QGSW Lamb dipole: any
positive interior / decaying exterior solution `(a, η)` with `1 < lam`, `0 < W`, and `0 < a` has
`a = lambRadius lam` and `η(r) + W * r = lambRadialProfile lam W r` for all `r > 0`. -/
theorem radial_ode_uniqueness_lambDipole {lam W a : ℝ} (hlam : 1 < lam) (hW : 0 < W) (ha : 0 < a)
    {η : ℝ → ℝ} (hcd1 : ContDiffOn ℝ 1 η (Ioi 0)) (hcd2_in : ContDiffOn ℝ 2 η (Ioo 0 a))
    (hcd2_out : ContDiffOn ℝ 2 η (Ioi a))
    (h_in : ∀ r ∈ Ioo 0 a, r ^ 2 * deriv (deriv η) r + r * deriv η r +
      ((lam - 1) * r ^ 2 - 1) * η r - W * r ^ 3 = 0 ∧ 0 < η r)
    (ha0 : η a = 0)
    (h_out : ∀ r ∈ Ioi a, r ^ 2 * deriv (deriv η) r + r * deriv η r -
      (r ^ 2 + 1) * η r - W * r ^ 3 = 0)
    (htend0 : Tendsto η (𝓝[>] 0) (𝓝 0))
    (hbdd0 : ∃ C, ∀ᶠ r in 𝓝[>] 0, |r * deriv η r| ≤ C)
    (htend_inf : Tendsto (fun r ↦ η r + W * r) atTop (𝓝 0)) :
    a = lambRadius lam ∧ ∀ r > 0, η r + W * r = lambRadialProfile lam W r := by
  set k := Real.sqrt (lam - 1)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hk_sq : k ^ 2 = lam - 1 := Real.sq_sqrt (by linarith)
  have hlam1 : lam - 1 ≠ 0 := by linarith
  let η₀ : ℝ → ℝ := fun r ↦ η r - (W / (lam - 1)) * r
  let g : ℝ → ℝ := fun r ↦ Real.besselJ 1 (k * r)
  have hg_cd : ContDiff ℝ ∞ g := contDiff_besselJ_one.comp (contDiff_const.mul contDiff_id)
  have hg_cd2 : ContDiff ℝ 2 g := hg_cd.of_le (by norm_num)
  have hg_d_cd2 : ContDiff ℝ 2 (deriv g) :=
    (hg_cd.of_le (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ ∞)).deriv'
  have hg_d1 (s : ℝ) : HasDerivAt g (k * deriv (Real.besselJ 1) (k * s)) s := by
    have h := (contDiff_besselJ_one.differentiable (by simp) (k * s)).hasDerivAt.comp s
      ((hasDerivAt_id' s).const_mul k)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [g])).congr_deriv (by ring)
  have hg_d2 (s : ℝ) : HasDerivAt (deriv g) (k ^ 2 * deriv (deriv (Real.besselJ 1)) (k * s)) s := by
    rw [show deriv g = fun t ↦ k * deriv (Real.besselJ 1) (k * t) from
      funext fun t ↦ (hg_d1 t).deriv]
    have hdJ_cd : ContDiff ℝ 2 (deriv (Real.besselJ 1)) :=
      (contDiff_besselJ_one.of_le (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ ∞)).deriv'
    have h1 : HasDerivAt (fun t ↦ deriv (Real.besselJ 1) (k * t))
        (k * deriv (deriv (Real.besselJ 1)) (k * s)) s := by
      have h := (hdJ_cd.differentiable (by norm_num) (k * s)).hasDerivAt.comp s
        ((hasDerivAt_id' s).const_mul k)
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)).congr_deriv (by ring)
    exact (h1.const_mul k).congr_deriv (by ring)
  have hη₀_cd : ContDiffOn ℝ 2 η₀ (Ioo 0 a) :=
    hcd2_in.sub (contDiff_const.mul contDiff_id).contDiffOn
  have hη₀_ode : ∀ r ∈ Ioo 0 a, r ^ 2 * deriv (deriv η₀) r + r * deriv η₀ r +
      ((lam - 1) * r ^ 2 - 1) * η₀ r = 0 := by
    intro r hr
    have hr_at := hcd2_in.contDiffAt (isOpen_Ioo.mem_nhds hr)
    have hη_d1 : ∀ s ∈ Ioo 0 a, HasDerivAt η₀ (deriv η s - W / (lam - 1)) s := fun s hs ↦
      ((hcd2_in.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt.sub
        (by simpa using (hasDerivAt_id' s).const_mul (W / (lam - 1)))
    have hη_d1_ev : deriv η₀ =ᶠ[𝓝 r] fun s ↦ deriv η s - W / (lam - 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs; exact (hη_d1 s hs).deriv
    have hd2 : deriv (deriv η₀) r = deriv (deriv η) r :=
      (((hr_at.derivWithin (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasDerivAt.sub_const (W / (lam - 1))).congr_of_eventuallyEq hη_d1_ev |>.deriv
    rw [hd2, (hη_d1 r hr).deriv]
    have ho := (h_in r hr).1
    dsimp only [η₀]; field_simp [hlam1] at ho ⊢; linear_combination (lam - 1) * ho
  have hg_ode : ∀ r : ℝ, r ^ 2 * deriv (deriv g) r + r * deriv g r +
      ((lam - 1) * r ^ 2 - 1) * g r = 0 := fun r ↦ by
    rw [(hg_d2 r).deriv, (hg_d1 r).deriv]
    have ho := Real.sq_mul_deriv_deriv_besselJ_int_add 1 (k * r)
    simp only [Int.cast_one, one_pow] at ho
    dsimp only [g]
    rw [← hk_sq]
    linear_combination ho
  let W₀ : ℝ → ℝ := fun r ↦ r * (η₀ r * deriv g r - deriv η₀ r * g r)
  have hW₀_const : ∀ r ∈ Ioo 0 a, ∀ s ∈ Ioo 0 a, W₀ r = W₀ s := fun r hr s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero (f := W₀) isPreconnected_Ioo
      (fun x hx ↦ (differentiableAt_id.mul
        (((hη₀_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)).mul
          (hg_d_cd2.differentiable (by norm_num) x) |>.sub
          (((hη₀_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).derivWithin (m := 1)
            (by norm_num)).differentiableAt one_ne_zero |>.mul
            (hg_cd.differentiable (by simp) x)))).differentiableWithinAt)
      (fun x hx ↦ by
        have h1 := ((hη₀_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
          (by norm_num)).hasDerivAt
        have h2 := (((hη₀_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).derivWithin (m := 1)
          (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
        have h3 := (hg_cd.differentiable (by simp) x).hasDerivAt
        have h4 := (hg_d_cd2.differentiable (by norm_num) x).hasDerivAt
        have hd : HasDerivAt W₀ _ x := (hasDerivAt_id' x).mul ((h1.mul h4).sub (h2.mul h3))
        rw [hd.deriv, Pi.zero_apply]
        apply mul_left_cancel₀ hx.1.ne'
        linear_combination η₀ x * hg_ode x - g x * hη₀_ode x hx) hr hs
  have hW₀_zero : ∀ r ∈ Ioo 0 a, W₀ r = 0 := fun r hr ↦ by
    have hW₀_tend : Tendsto W₀ (𝓝[>] 0) (𝓝 0) := by
      have hη₀_tend : Tendsto η₀ (𝓝[>] 0) (𝓝 0) := by
        simpa [η₀] using htend0.sub
          ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have hdg_tend : Tendsto (deriv g) (𝓝[>] 0) (𝓝 (deriv g 0)) :=
        (hg_d_cd2.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hterm1 : Tendsto (fun x : ℝ ↦ x * (η₀ x * deriv g x)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
          (hη₀_tend.mul hdg_tend)
      obtain ⟨C, hC⟩ := hbdd0
      have hbdd' : ∀ᶠ x in 𝓝[>] 0, |x * deriv η₀ x| ≤ C + |W / (lam - 1)| := by
        filter_upwards [hC, Ioo_mem_nhdsGT zero_lt_one] with x hx1 hx01
        have hderiv : deriv η₀ x = deriv η x - W / (lam - 1) :=
          (((hcd1.contDiffAt (isOpen_Ioi.mem_nhds hx01.1)).differentiableAt
            one_ne_zero).hasDerivAt.sub
              (by simpa using (hasDerivAt_id' x).const_mul (W / (lam - 1)))).deriv
        rw [hderiv, mul_sub]
        calc |x * deriv η x - x * (W / (lam - 1))|
            ≤ |x * deriv η x| + |x * (W / (lam - 1))| := abs_sub _ _
          _ ≤ C + |W / (lam - 1)| := add_le_add hx1 (by
              rw [abs_mul, abs_of_pos hx01.1]
              exact mul_le_of_le_one_left (abs_nonneg _) hx01.2.le)
      have hg0_tend : Tendsto g (𝓝[>] 0) (𝓝 0) := by
        have ht := (hg_cd.continuous.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        have hg0 : g 0 = 0 := by simp [g]
        rwa [hg0] at ht
      have hterm2 : Tendsto (fun x : ℝ ↦ x * deriv η₀ x * g x) (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa only [abs_zero, mul_zero] using hg0_tend.abs.const_mul (C + |W / (lam - 1)|)))
        filter_upwards [hbdd'] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      rw [show W₀ = fun x ↦ x * (η₀ x * deriv g x) - x * deriv η₀ x * g x from funext fun _ ↦ by
        dsimp only [W₀]; ring]
      simpa using hterm1.sub hterm2
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (by filter_upwards [Ioo_mem_nhdsGT ha] with x hx; exact hW₀_const r hr x hx)) hW₀_tend
  set r₁ := min a (Real.besselJNatZero 1 1 / k)
  have hr₁_pos : 0 < r₁ := lt_min ha (div_pos (Real.besselJNatZero_pos 1 le_rfl) hk_pos)
  have hr₁_le_a : r₁ ≤ a := min_le_left _ _
  have hg_pos_on : ∀ r ∈ Ioo 0 r₁, 0 < g r := fun r hr ↦
    besselJ_one_pos_of_lt (mul_pos hk_pos hr.1)
      ((lt_div_iff₀' hk_pos).mp (hr.2.trans_le (min_le_right _ _)))
  have hquot_const : ∃ A : ℝ, ∀ r ∈ Ioo 0 r₁, η₀ r = A * g r := by
    have hconst : ∀ r ∈ Ioo 0 r₁, ∀ s ∈ Ioo 0 r₁, η₀ r / g r = η₀ s / g s := fun r hr s hs ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun x ↦ η₀ x / g x)
        isPreconnected_Ioo
        (fun x hx ↦ ((hη₀_cd.contDiffAt (isOpen_Ioo.mem_nhds
            ⟨hx.1, hx.2.trans_le hr₁_le_a⟩)).differentiableAt (by norm_num) |>.div
          (hg_cd.differentiable (by simp) x) (hg_pos_on x hx).ne').differentiableWithinAt)
        (fun x hx ↦ by
          have h1 := ((hη₀_cd.contDiffAt (isOpen_Ioo.mem_nhds
            ⟨hx.1, hx.2.trans_le hr₁_le_a⟩)).differentiableAt (by norm_num)).hasDerivAt
          have h2 := (hg_cd.differentiable (by simp) x).hasDerivAt
          have hd : HasDerivAt (fun y ↦ η₀ y / g y) _ x := h1.div h2 (hg_pos_on x hx).ne'
          rw [hd.deriv, Pi.zero_apply]
          have hw0 :=
            (mul_eq_zero.mp (hW₀_zero x ⟨hx.1, hx.2.trans_le hr₁_le_a⟩)).resolve_left hx.1.ne'
          rw [show deriv η₀ x * g x - η₀ x * deriv g x =
              -(η₀ x * deriv g x - deriv η₀ x * g x) by ring, hw0, neg_zero, zero_div]) hr hs
    refine ⟨η₀ (r₁ / 2) / g (r₁ / 2), fun r hr ↦ ?_⟩
    have hdiv := hconst r hr (r₁ / 2) ⟨half_pos hr₁_pos, half_lt_self hr₁_pos⟩
    exact (div_eq_iff (hg_pos_on r hr).ne').mp hdiv
  obtain ⟨A, hA_sub⟩ := hquot_const
  have hη₀_eq : ∀ r ∈ Ioo 0 a, η₀ r = A * g r := by
    rcases le_or_gt a (Real.besselJNatZero 1 1 / k) with ha_le | ha_gt
    · exact min_eq_left ha_le ▸ hA_sub
    · have hr₁_eq : r₁ = Real.besselJNatZero 1 1 / k := min_eq_right ha_gt.le
      have hr₁_mem : r₁ ∈ Ioo 0 a := ⟨hr₁_pos, hr₁_eq ▸ ha_gt⟩
      let h : ℝ → ℝ := fun r ↦ η₀ r - A * g r
      have hh_cd : ContDiffOn ℝ 2 h (Ioo 0 a) := hη₀_cd.sub (contDiff_const.mul hg_cd2).contDiffOn
      have hh_r₁ : h r₁ = 0 := tendsto_nhds_unique
        ((hh_cd.contDiffAt (isOpen_Ioo.mem_nhds hr₁_mem)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsLT hr₁_pos] with r hr
          exact (sub_eq_zero.mpr (hA_sub r hr)).symm))
      have hh'_r₁ : deriv h r₁ = 0 := by
        have hcont : ContinuousAt (deriv h) r₁ :=
          (((hh_cd.contDiffAt (isOpen_Ioo.mem_nhds hr₁_mem)).derivWithin (m := 1)
            (by norm_num)).differentiableAt one_ne_zero).continuousAt
        refine tendsto_nhds_unique
          (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio r₁)))
          (tendsto_const_nhds.congr' ?_)
        filter_upwards [Ioo_mem_nhdsLT hr₁_pos] with r hr
        have hev_r : h =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs; exact sub_eq_zero.mpr (hA_sub s hs)
        exact (hev_r.deriv_eq.trans (deriv_const r (0 : ℝ))).symm
      have hh_ode : ∀ r ∈ Ioo 0 a, r ^ 2 * deriv (deriv h) r + r * deriv h r +
          ((lam - 1) * r ^ 2 - 1) * h r = 0 := fun r hr ↦ by
        have hd1 : deriv h =ᶠ[𝓝 r] fun s ↦ deriv η₀ s - A * deriv g s := by
          filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
          exact (((hη₀_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
            (by norm_num)).hasDerivAt.sub
              ((hg_cd.differentiable (by simp) s).hasDerivAt.const_mul A)).deriv
        have hd2_r : deriv (deriv h) r = deriv (deriv η₀) r - A * deriv (deriv g) r :=
          ((((hη₀_cd.contDiffAt (isOpen_Ioo.mem_nhds hr)).derivWithin (m := 1)
            (by norm_num)).differentiableAt one_ne_zero).hasDerivAt.sub
              ((hg_d_cd2.differentiable (by norm_num) r).hasDerivAt.const_mul
                A)).congr_of_eventuallyEq hd1 |>.deriv
        rw [hd2_r, hd1.self_of_nhds]
        linear_combination hη₀_ode r hr - A * hg_ode r
      intro r hr
      rcases lt_or_ge r r₁ with hlt | hge
      · exact hA_sub r ⟨hr.1, hlt⟩
      · set b := (r + a) / 2
        have hrb : r < b := by dsimp [b]; linarith [hr.2]
        have hba : b < a := by dsimp [b]; linarith [hr.2]
        exact sub_eq_zero.mp (ode_zero_of_init_zero_Ico hr₁_pos (hge.trans hrb.le) hba hh_cd
          (fun s hs ↦ hh_ode s ⟨hr₁_pos.trans_le hs.1, hs.2.trans hba⟩) hh_r₁ hh'_r₁ r ⟨hge, hrb⟩)
  have hη₀_cont : ContinuousOn (fun r ↦ η r - (W / (lam - 1)) * r - A * g r) (Ioi 0) :=
    (hcd1.continuousOn.sub (continuous_const.mul continuous_id).continuousOn).sub
      (continuous_const.mul hg_cd.continuous).continuousOn
  have ha_eq : η a - (W / (lam - 1)) * a - A * g a = 0 := tendsto_nhds_unique
    ((hη₀_cont.continuousAt (isOpen_Ioi.mem_nhds ha)).tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT ha] with r hr
      exact (sub_eq_zero.mpr (hη₀_eq r hr)).symm))
  rw [ha0, zero_sub] at ha_eq
  have hJ1a_ne : Real.besselJ 1 (k * a) ≠ 0 := by
    intro h0
    change -(W / (lam - 1) * a) - A * Real.besselJ 1 (k * a) = 0 at ha_eq
    rw [h0, mul_zero, sub_zero] at ha_eq
    linarith [show 0 < W / (lam - 1) * a by positivity]
  have hA_eq : A = -(W * a) / ((lam - 1) * Real.besselJ 1 (k * a)) := by
    set J1a := Real.besselJ 1 (k * a)
    change -(W / (lam - 1) * a) - A * J1a = 0 at ha_eq
    field_simp [hlam1, hJ1a_ne] at ha_eq ⊢
    linarith
  have hη_in : ∀ r ∈ Ioo 0 a,
      η r = A * Real.besselJ 1 (k * r) + (W / (lam - 1)) * r := fun r hr ↦ by
    have h := hη₀_eq r hr; dsimp only [η₀, g] at h; linarith
  have hη_div : ∀ r ∈ Ioo 0 a,
      (W / (lam - 1)) * r * (1 - besselJOneDiv (k * r) / besselJOneDiv (k * a)) = η r :=
    fun r hr ↦ by
    rw [hη_in r hr, hA_eq, besselJOneDiv_eq_div (mul_pos hk_pos hr.1).ne',
      besselJOneDiv_eq_div (mul_pos hk_pos ha).ne']
    field_simp [hlam1, hJ1a_ne, hk_pos.ne', hr.1.ne', ha.ne']; ring
  have hJ1a_neg : Real.besselJ 1 (k * a) < 0 := by
    refine lt_of_le_of_ne (le_of_not_gt fun hJ_pos ↦ ?_) hJ1a_ne
    have hφa_pos : 0 < besselJOneDiv (k * a) := by
      rw [besselJOneDiv_eq_div (mul_pos hk_pos ha).ne']; exact div_pos hJ_pos (mul_pos hk_pos ha)
    have hφ_lt : ∀ r ∈ Ioo 0 a, besselJOneDiv (k * r) < besselJOneDiv (k * a) := fun r hr ↦ by
      have hpos := (h_in r hr).2; rw [← hη_div r hr] at hpos
      have hW_pos : 0 < W / (lam - 1) * r := mul_pos (div_pos hW (by linarith)) hr.1
      exact (div_lt_one hφa_pos).mp (by linarith [pos_of_mul_pos_right hpos hW_pos.le])
    have htend_φ : Tendsto (fun r ↦ besselJOneDiv (k * r)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have hc : Continuous (fun r ↦ besselJOneDiv (k * r)) :=
        contDiff_besselJOneDiv.continuous.comp (continuous_const.mul continuous_id)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hle_half : 1 / 2 ≤ besselJOneDiv (k * a) := le_of_tendsto htend_φ
      (by filter_upwards [Ioo_mem_nhdsGT ha] with r hr; exact (hφ_lt r hr).le)
    linarith [abs_besselJOneDiv_lt_half (mul_pos hk_pos ha), le_abs_self (besselJOneDiv (k * a))]
  have hφa_neg : besselJOneDiv (k * a) < 0 := by
    rw [besselJOneDiv_eq_div (mul_pos hk_pos ha).ne']
    exact div_neg_of_neg_of_pos hJ1a_neg (mul_pos hk_pos ha)
  have hj11_lt : Real.besselJNatZero 1 1 < k * a := by
    by_contra! hle
    rcases hle.eq_or_lt with heq | hlt
    · exact hJ1a_ne (by rw [heq]; simpa using Real.besselJ_besselJNatZero 1 le_rfl)
    · exact (besselJ_one_pos_of_lt (mul_pos hk_pos ha) hlt).not_gt hJ1a_neg
  have hka_le_j21 : k * a ≤ Real.besselJNatZero 2 1 := by
    by_contra! hgt
    set j21 := Real.besselJNatZero 2 1
    have hj21_pos : 0 < j21 := Real.besselJNatZero_pos 2 le_rfl
    have hr0_mem : j21 / k ∈ Ioo 0 a := ⟨div_pos hj21_pos hk_pos, (div_lt_iff₀' hk_pos).mpr hgt⟩
    have hpos := (h_in (j21 / k) hr0_mem).2
    rw [← hη_div (j21 / k) hr0_mem, mul_div_cancel₀ _ hk_pos.ne'] at hpos
    have hW_pos : 0 < W / (lam - 1) * (j21 / k) := mul_pos (div_pos hW (by linarith)) hr0_mem.1
    have hφ_gt : besselJOneDiv (k * a) < besselJOneDiv j21 :=
      (div_lt_one_of_neg hφa_neg).mp (by linarith [pos_of_mul_pos_right hpos hW_pos.le])
    have hφj21_neg : besselJOneDiv j21 < 0 := by
      rw [besselJOneDiv_eq_div hj21_pos.ne']
      exact div_neg_of_neg_of_pos (besselJ_one_neg_of_mem_Ioo
        (Real.besselJNatZero_lt_succ_order_lt_succ 1 le_rfl).1
        (Real.besselJNatZero_lt_succ_order_lt_succ 1 le_rfl).2) hj21_pos
    have habs_lt : |besselJOneDiv j21| < |besselJOneDiv (k * a)| := by
      rw [abs_of_neg hφj21_neg, abs_of_neg hφa_neg]; linarith
    exact (besselJOneDiv_lt_of_gt_zero_two_one hgt).not_gt habs_lt
  have hext := exterior_besselK_uniqueness ha hcd1 hcd2_out h_out ha0 htend_inf
  have ha_match : lambMatchingLHS lam a = lam / (lam - 1) := by
    let φ : ℝ → ℝ := fun r ↦ η r + W * r
    have hφ_d : HasDerivAt φ (deriv η a + W) a :=
      (((hcd1.contDiffAt (isOpen_Ioi.mem_nhds ha)).differentiableAt one_ne_zero).hasDerivAt).add
        (by simpa using (hasDerivAt_id' a).const_mul W)
    have hφ_left :
        deriv η a + W = A * k * deriv (Real.besselJ 1) (k * a) + W * lam / (lam - 1) := by
      let f_in : ℝ → ℝ := fun r ↦ A * Real.besselJ 1 (k * r) + (W * lam / (lam - 1)) * r
      have hf_in_d : HasDerivAt f_in
          (A * k * deriv (Real.besselJ 1) (k * a) + W * lam / (lam - 1)) a :=
        (((hg_d1 a).const_mul A).add
          ((hasDerivAt_id' a).const_mul (W * lam / (lam - 1)))).congr_deriv (by ring)
      have hev : f_in =ᶠ[𝓝[≤] a] φ := by
        filter_upwards [inter_mem_nhdsWithin (Iic a) (Ioi_mem_nhds ha)] with r ⟨hr_le, hr_pos⟩
        rcases hr_le.eq_or_lt with rfl | hr_lt
        · dsimp only [φ, f_in]; rw [ha0, zero_add, hA_eq]
          set J1a := Real.besselJ 1 (k * r)
          change -(W * r) / ((lam - 1) * J1a) * J1a + W * lam / (lam - 1) * r = W * r
          field_simp [hlam1, hJ1a_ne]; ring
        · dsimp only [φ, f_in]; rw [hη_in r ⟨hr_pos, hr_lt⟩]; field_simp [hlam1]; ring
      have hφ_in : HasDerivWithinAt f_in (deriv η a + W) (Iic a) a :=
        hφ_d.hasDerivWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin le_rfl)
      rw [← hφ_in.derivWithin (uniqueDiffWithinAt_Iic a),
        hf_in_d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic a)]
    have hφ_right : deriv η a + W = (W * a / Real.besselK 1 a) * deriv (Real.besselK 1) a := by
      have hf_out_d : HasDerivAt (fun r ↦ (W * a / Real.besselK 1 a) * Real.besselK 1 r)
          ((W * a / Real.besselK 1 a) * deriv (Real.besselK 1) a) a :=
        ((Real.hasDerivAt_besselK 1 ha).differentiableAt.hasDerivAt).const_mul _
      have hev : (fun r ↦ (W * a / Real.besselK 1 a) * Real.besselK 1 r) =ᶠ[𝓝[≥] a] φ := by
        filter_upwards [self_mem_nhdsWithin] with r hr; exact (hext r hr).symm
      have hφ_out : HasDerivWithinAt (fun r ↦ (W * a / Real.besselK 1 a) * Real.besselK 1 r)
          (deriv η a + W) (Ici a) a :=
        hφ_d.hasDerivWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin le_rfl)
      rw [← hφ_out.derivWithin (uniqueDiffWithinAt_Ici a),
        hf_out_d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici a)]
    have hmatch_eq := hφ_left.symm.trans hφ_right
    rw [hA_eq] at hmatch_eq
    have hKa_ne : Real.besselK 1 a ≠ 0 := (Real.besselK_pos 1 ha).ne'
    set dJ := deriv (Real.besselJ 1) (k * a)
    set J1 := Real.besselJ 1 (k * a)
    set dK := deriv (Real.besselK 1) a
    set K1 := Real.besselK 1 a
    change -(W * a) / ((lam - 1) * J1) * k * dJ + W * lam / (lam - 1) =
        W * a / K1 * dK at hmatch_eq
    have h1' : (W * a) * lambMatchingLHS lam a = (W * a) * (lam / (lam - 1)) := by
      rw [lambMatchingLHS_def]
      change (W * a) * (a * (dK / K1 + k⁻¹ * dJ / J1)) = (W * a) * (lam / (lam - 1))
      field_simp [ha.ne', hk_pos.ne', hlam1, hJ1a_ne, hKa_ne] at hmatch_eq ⊢
      rw [← hk_sq] at hmatch_eq ⊢
      linear_combination -(k * hmatch_eq)
    exact mul_left_cancel₀ (mul_pos hW ha).ne' h1'
  have hka_lt_j21 : k * a < Real.besselJNatZero 2 1 := by
    refine lt_of_le_of_ne hka_le_j21 fun heq ↦ ?_
    have ha_eq : a = Real.besselJNatZero 2 1 / k := (eq_div_iff hk_pos.ne').mpr (by linarith)
    have hlt_j12 : a < Real.besselJNatZero 1 2 / k := by
      rw [ha_eq]
      exact div_lt_div_of_pos_right (Real.besselJNatZero_lt_succ_order_lt_succ 1 le_rfl).2 hk_pos
    exact lambMatchingLHS_ne_of_mem_Ico hlam ha_eq.symm.le hlt_j12 ha_match
  have ha_eq_rad : a = lambRadius lam := lambRadius_eq_of_mem_Ioo hlam
    ⟨(div_lt_iff₀' hk_pos).mpr hj11_lt, (lt_div_iff₀' hk_pos).mpr hka_lt_j21⟩ ha_match
  refine ⟨ha_eq_rad, fun r hr ↦ ?_⟩
  rcases le_or_gt r a with hr_le | hr_gt
  · rw [lambRadialProfile_def, ite_eq_left_iff.mpr fun h ↦ absurd (hr_le.trans ha_eq_rad.le) h]
    have hA_lam : A = lambCoeffA lam W := by rw [hA_eq, lambCoeffA_def, ha_eq_rad]
    rcases hr_le.eq_or_lt with rfl | hr_lt
    · rw [ha0, zero_add]
      have h1 := lambRadialProfile_lambRadius hlam W
      rw [lambRadialProfile_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, ← ha_eq_rad] at h1
      exact h1.symm
    · rw [hη_in r ⟨hr, hr_lt⟩, hA_lam]
      change lambCoeffA lam W * Real.besselJ 1 (k * r) + W / (lam - 1) * r + W * r =
        lambCoeffA lam W * Real.besselJ 1 (k * r) + W * lam / (lam - 1) * r
      field_simp [hlam1]; ring
  · rw [lambRadialProfile_def, ite_eq_right_iff.mpr fun h ↦ absurd h (ha_eq_rad ▸ hr_gt).not_ge,
      ← ha_eq_rad]
    exact hext r hr_gt.le

/-- Joint intended-domain non-vacuity check for `radial_ode_uniqueness_lambDipole`:
`r ↦ lambRadialProfile lam W r - W * r` satisfies every hypothesis of
`radial_ode_uniqueness_lambDipole` at `a = lambRadius lam`. -/
theorem lambRadialProfile_sub_satisfies_ode {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    let η : ℝ → ℝ := fun r ↦ lambRadialProfile lam W r - W * r
    let a : ℝ := lambRadius lam
    ContDiffOn ℝ 1 η (Ioi 0) ∧ ContDiffOn ℝ 2 η (Ioo 0 a) ∧ ContDiffOn ℝ 2 η (Ioi a) ∧
      (∀ r ∈ Ioo 0 a, r ^ 2 * deriv (deriv η) r + r * deriv η r +
        ((lam - 1) * r ^ 2 - 1) * η r - W * r ^ 3 = 0 ∧ 0 < η r) ∧
      η a = 0 ∧
      (∀ r ∈ Ioi a, r ^ 2 * deriv (deriv η) r + r * deriv η r -
        (r ^ 2 + 1) * η r - W * r ^ 3 = 0) ∧
      Tendsto η (𝓝[>] 0) (𝓝 0) ∧
      (∃ C, ∀ᶠ r in 𝓝[>] 0, |r * deriv η r| ≤ C) ∧
      Tendsto (fun r ↦ η r + W * r) atTop (𝓝 0) := by
  intro η a
  set k := Real.sqrt (lam - 1)
  have ha : 0 < a := lambRadius_pos hlam
  have hk_sq : k ^ 2 = lam - 1 := Real.sq_sqrt (by linarith)
  have hlam1 : lam - 1 ≠ 0 := by linarith
  let f₁ : ℝ → ℝ := fun r ↦ lambCoeffA lam W * Real.besselJ 1 (k * r) + (W / (lam - 1)) * r
  let f₂ : ℝ → ℝ := fun r ↦ (W * a / Real.besselK 1 a) * Real.besselK 1 r - W * r
  have hf₁_cd : ContDiff ℝ ∞ f₁ :=
    (contDiff_const.mul (contDiff_besselJ_one.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul contDiff_id)
  have hf₂_cd : ContDiffOn ℝ ∞ f₂ (Ioi 0) :=
    (contDiffOn_const.mul (Real.contDiffOn_besselK_Ioi 1)).sub
      (contDiff_const.mul contDiff_id).contDiffOn
  have hη_in : ∀ r < a, η r = f₁ r := fun r hr ↦ by
    dsimp only [η, f₁]
    rw [lambRadialProfile_def, ite_eq_left_iff.mpr fun h ↦ absurd hr.le h]
    change lambCoeffA lam W * Real.besselJ 1 (k * r) + W * lam / (lam - 1) * r - W * r =
      lambCoeffA lam W * Real.besselJ 1 (k * r) + W / (lam - 1) * r
    field_simp [hlam1]; ring
  have hη_out : ∀ r > a, η r = f₂ r := fun r hr ↦ by
    dsimp only [η, f₂]
    rw [lambRadialProfile_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr.not_ge]
  refine ⟨((contDiffOn_lambRadialProfile_Ioi hlam).of_le (by norm_num)).sub
      (contDiff_const.mul contDiff_id).contDiffOn,
    (hf₁_cd.of_le (by norm_num)).contDiffOn.congr (fun r hr ↦ hη_in r hr.2),
    ((hf₂_cd.of_le (by norm_num)).mono (Ioi_subset_Ioi ha.le)).congr (fun r hr ↦ hη_out r hr),
    fun r hr ↦ ⟨?_, sub_pos.mpr (lambRadialProfile_gt_mul_of_lt hlam hW hr.1 hr.2)⟩, ?_,
    fun r hr ↦ ?_, ?_, ?_, ?_⟩
  · have hev : η =ᶠ[𝓝 r] f₁ := by filter_upwards [Iio_mem_nhds hr.2] with s hs; exact hη_in s hs
    have hev1 : deriv η =ᶠ[𝓝 r] deriv f₁ := by
      filter_upwards [Iio_mem_nhds hr.2] with s hs
      have hs_eq : η =ᶠ[𝓝 s] f₁ := by filter_upwards [Iio_mem_nhds hs] with t ht; exact hη_in t ht
      exact hs_eq.deriv_eq
    have hf₁_d1 (s : ℝ) : deriv f₁ s = lambCoeffA lam W * k * deriv (Real.besselJ 1) (k * s) +
        W / (lam - 1) := by
      have hJ : HasDerivAt (fun t ↦ Real.besselJ 1 (k * t))
          (k * deriv (Real.besselJ 1) (k * s)) s := by
        have h := (contDiff_besselJ_one.differentiable (by simp) (k * s)).hasDerivAt.comp s
          ((hasDerivAt_id' s).const_mul k)
        exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)).congr_deriv (by ring)
      exact (((hJ.const_mul (lambCoeffA lam W)).add
        (by simpa using (hasDerivAt_id' s).const_mul (W / (lam - 1)))).congr_deriv (by ring)).deriv
    have hf₁_d2 :
        deriv (deriv f₁) r = lambCoeffA lam W * k ^ 2 * deriv (deriv (Real.besselJ 1)) (k * r) := by
      rw [funext hf₁_d1]
      have hdJ_cd : ContDiff ℝ 2 (deriv (Real.besselJ 1)) :=
        (contDiff_besselJ_one.of_le (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ ∞)).deriv'
      have h1 : HasDerivAt (fun t ↦ deriv (Real.besselJ 1) (k * t))
          (k * deriv (deriv (Real.besselJ 1)) (k * r)) r := by
        have h := (hdJ_cd.differentiable (by norm_num) (k * r)).hasDerivAt.comp r
          ((hasDerivAt_id' r).const_mul k)
        exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)).congr_deriv (by ring)
      exact (((h1.const_mul (lambCoeffA lam W * k)).add_const _).congr_deriv (by ring)).deriv
    rw [hev1.deriv_eq, hev.deriv_eq, hf₁_d2, hf₁_d1 r, hη_in r hr.2]
    have ho := Real.sq_mul_deriv_deriv_besselJ_int_add 1 (k * r)
    simp only [Int.cast_one, one_pow] at ho
    dsimp only [f₁]; field_simp [hlam1] at ho ⊢
    rw [← hk_sq]
    linear_combination (lambCoeffA lam W * k ^ 2) * ho
  · dsimp only [η]; rw [lambRadialProfile_lambRadius hlam, sub_self]
  · have hr0 : 0 < r := ha.trans hr
    have hev : η =ᶠ[𝓝 r] f₂ := by filter_upwards [Ioi_mem_nhds hr] with s hs; exact hη_out s hs
    have hev1 : deriv η =ᶠ[𝓝 r] deriv f₂ := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      have hs_eq : η =ᶠ[𝓝 s] f₂ := by filter_upwards [Ioi_mem_nhds hs] with t ht; exact hη_out t ht
      exact hs_eq.deriv_eq
    have hf₂_d1 : ∀ s > 0, deriv f₂ s = (W * a / Real.besselK 1 a) * deriv (Real.besselK 1) s - W :=
      fun s hs ↦ (((Real.hasDerivAt_besselK 1 hs).differentiableAt.hasDerivAt.const_mul _).sub
        (by simpa using (hasDerivAt_id' s).const_mul W)).deriv
    have hf₂_d2 : deriv (deriv f₂) r =
        (W * a / Real.besselK 1 a) * deriv (deriv (Real.besselK 1)) r := by
      have hev_d : deriv f₂ =ᶠ[𝓝 r] fun s ↦
          (W * a / Real.besselK 1 a) * deriv (Real.besselK 1) s - W := by
        filter_upwards [Ioi_mem_nhds hr] with s hs; exact hf₂_d1 s (ha.trans hs)
      have hK'' : HasDerivAt (deriv (Real.besselK 1)) (deriv (deriv (Real.besselK 1)) r) r :=
        ((((Real.contDiffOn_besselK_Ioi 1).contDiffAt (isOpen_Ioi.mem_nhds hr0)).derivWithin
          (m := 1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
      exact ((hK''.const_mul _).sub_const W).congr_of_eventuallyEq hev_d |>.deriv
    rw [hev1.deriv_eq, hev.deriv_eq, hf₂_d2, hf₂_d1 r hr0, hη_out r hr]
    have ho := Real.sq_mul_deriv_deriv_besselK_sub 1 hr0
    simp only [one_pow] at ho
    dsimp only [f₂]; linear_combination (W * a / Real.besselK 1 a) * ho
  · have hf₁0 : f₁ 0 = 0 := by simp [f₁]
    exact (hf₁0 ▸ (hf₁_cd.continuous.continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds).congr'
        (by filter_upwards [Ioo_mem_nhdsGT ha] with r hr; exact (hη_in r hr.2).symm)
  · refine ⟨|deriv f₁ 0| + 1, ?_⟩
    have hcont_d : Continuous (deriv f₁) :=
      (hf₁_cd.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ ∞)).deriv'.continuous
    have hlo : -(|deriv f₁ 0| + 1) < (0 : ℝ) * deriv f₁ 0 := by
      rw [zero_mul]; linarith [abs_nonneg (deriv f₁ 0)]
    have hhi : (0 : ℝ) * deriv f₁ 0 < |deriv f₁ 0| + 1 := by
      rw [zero_mul]; linarith [abs_nonneg (deriv f₁ 0)]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (((continuous_id.mul hcont_d).continuousAt (x := 0)).eventually (Ioo_mem_nhds hlo hhi))
    filter_upwards [Ioo_mem_nhdsGT (lt_min ha (lt_min hδ zero_lt_one))] with r hr
    have hev : η =ᶠ[𝓝 r] f₁ := by
      filter_upwards [Iio_mem_nhds (hr.2.trans_le (min_le_left _ _))] with s hs; exact hη_in s hs
    rw [hev.deriv_eq]
    have hmem := hball (y := r) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    exact abs_le.mpr ⟨hmem.1.le, hmem.2.le⟩
  · have hlim : Tendsto (fun r : ℝ ↦ (W * a / Real.besselK 1 a) * Real.besselK 1 r)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_besselK_one_atTop.const_mul (W * a / Real.besselK 1 a)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop a] with r hr
    have hr' := hη_out r hr
    dsimp only [η, f₂] at hr'
    linarith

end Papers.arxiv_2206_02174

end
