module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, Saurabh
   Verma, "Vector-valued fractal functions: Fractal dimension and Fractional calculus",
   arXiv:2205.00892, https://arxiv.org/abs/2205.00892. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00892.FractionalDimensions
public import PaperLib.MeasureTheory.Geometric.GraphDimension.Basic
public import PaperLib.MeasureTheory.Geometric.GraphDimension.HolderOscillation
public import PaperLib.MeasureTheory.Geometric.GraphDimension.BoundedVariation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Section 4: Marchaud Fractional Derivative and FTC for Fractional Integrals

Formalizes the Marchaud fractional derivative infrastructure needed for Section 4, Theorem 4.5(2ii)
(lines 969–972) of Manuj Verma, Amit Priyadarshi, and Saurabh Verma, *"Vector-valued fractal
functions: Fractal dimension and Fractional calculus"* (`arXiv:2205.00892`):

- `marchaudDeriv`: the fractional derivative operator $\mathcal{D}_{a^+}^{1 - \beta} g$
  (for $0 < \beta < 1$) giving $\frac{\mathrm{d}}{\mathrm{d}t}({}_a\mathfrak{I}^\beta g)(t)$
  when $g(a) = 0$:
  $$\psi(t) = \frac{1}{\Gamma(\beta)} \left( (t - a)^{\beta - 1} g(t) +
    (1 - \beta) \int_a^t (t - s)^{\beta - 2} (g(t) - g(s)) \, \mathrm{d}s \right).$$
- `holderOnWith_marchaudDeriv_of_zero_left` and `hasDerivWithinAt_rlIntegral_of_zero_left`:
  when $0 < \beta < 1$, $0 < \sigma < 1$, $\beta + \sigma > 1$, $g \in \mathcal{HC}^\sigma([a, b])$,
  and $g(a) = 0$, `marchaudDeriv β a g` is $(\beta + \sigma - 1)$-Hölder continuous on $[a, b]$
  and satisfies $\int_a^x \psi(t) \, \mathrm{d}t = ({}_a\mathfrak{I}^\beta g)(x)$ for all
  $x \in [a, b]$, yielding `HasDerivWithinAt (rlIntegral β a g) (ψ t) (Icc a b) t` on $[a, b]$.

The final statements `theorem_4_5_part2ii`, `theorem_4_5_part2ii_endpoint_counterexample`,
`theorem_4_5_part3`, and `theorem_4_5_part3_euclidean` are formalized in
`FractionalMeasureAndDeriv.lean`.

## Source correspondence

- `main.tex`, Section 4, Theorem (lines 969–982).

-/

public section

namespace Papers.arxiv_2205_00892

open Dynamics Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Marchaud Fractional Derivative of Order $1 - \beta$ -/

/-- Fractional derivative $\psi = \mathcal{D}_{a^+}^{1 - \beta} g$ (for $0 < \beta < 1$)
given for $t > a$ by the Marchaud representation
$$\psi(t) = \frac{1}{\Gamma(\beta)} \left( (t - a)^{\beta - 1} g(t) +
  (1 - \beta) \int_a^t (t - s)^{\beta - 2} (g(t) - g(s)) \, \mathrm{d}s \right),$$
and $0$ for $t \le a$. When $g$ is $\sigma$-Hölder with $\beta + \sigma > 1$ and $g(a) = 0$, this
equals $\frac{\mathrm{d}}{\mathrm{d}t} ({}_a\mathfrak{I}^\beta g)(t)$ on $[a, b]$. -/
noncomputable def marchaudDeriv {M : ℕ} (β a : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin M))
    (t : ℝ) : EuclideanSpace ℝ (Fin M) :=
  if t ≤ a then 0
  else (Real.Gamma β)⁻¹ •
    (((t - a) ^ (β - 1)) • g t +
      (1 - β) • ∫ s in Ioo a t, ((t - s) ^ (β - 2)) • (g t - g s))

lemma marchaudDeriv_of_le {M : ℕ} {β a t : ℝ} (ht : t ≤ a)
    (g : ℝ → EuclideanSpace ℝ (Fin M)) : marchaudDeriv β a g t = 0 := by
  simp [marchaudDeriv, ht]

lemma marchaudDeriv_apply_of_gt {M : ℕ} {β a t : ℝ} (ht : a < t)
    (g : ℝ → EuclideanSpace ℝ (Fin M)) :
    marchaudDeriv β a g t = (Real.Gamma β)⁻¹ •
      (((t - a) ^ (β - 1)) • g t +
        (1 - β) • ∫ s in Ioo a t, ((t - s) ^ (β - 2)) • (g t - g s)) := by
  simp [marchaudDeriv, not_le.mpr ht]

private lemma integrableOn_marchaud_tail {M : ℕ} {β σ a b L t : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin M)} (hβσ : 1 < β + σ)
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_hold : ∀ s ∈ Icc a b, ∀ u ∈ Icc a b, ‖g s - g u‖ ≤ L * |s - u| ^ σ)
    (ht : t ∈ Ioc a b) :
    IntegrableOn (fun s ↦ ((t - s) ^ (β - 2)) • (g t - g s)) (Ioo a t) := by
  have hat : a < t := ht.1
  have htb : t ≤ b := ht.2
  have hL_nn : 0 ≤ L := by
    have h0 := hg_hold t ⟨hat.le, htb⟩ a ⟨le_rfl, hat.le.trans htb⟩
    have hpos : 0 < |t - a| ^ σ := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hat.ne')) σ
    exact (mul_nonneg_iff_of_pos_right hpos).mp ((norm_nonneg _).trans h0)
  have hpow_int : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (β + σ - 2)) (Ioo a t) := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β + σ - 2)) volume 0 (t - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (β + σ - 2)) volume a t := by
      simpa [sub_self] using (h0.comp_sub_left t).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp h1
  have hdom : IntegrableOn (fun s ↦ L * (t - s) ^ (β + σ - 2)) (Ioo a t) :=
    hpow_int.const_mul L
  have hmeas : AEStronglyMeasurable (fun s ↦ ((t - s) ^ (β - 2)) • (g t - g s))
      (volume.restrict (Ioo a t)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hc1 : ContinuousOn (fun s ↦ (t - s) ^ (β - 2)) (Ioo a t) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne'
    have hc2 : ContinuousOn (fun s ↦ g t - g s) (Ioo a t) :=
      continuousOn_const.sub (hg_cont.mono fun s hs ↦ ⟨hs.1.le, hs.2.le.trans htb⟩)
    exact hc1.smul hc2
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hs_dom : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans htb⟩
  have hgt_s : ‖g t - g s‖ ≤ L * (t - s) ^ σ := by
    have h := hg_hold t ⟨hat.le, htb⟩ s hs_dom
    rwa [abs_of_pos hts] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hts _)]
  calc (t - s) ^ (β - 2) * ‖g t - g s‖
      ≤ (t - s) ^ (β - 2) * (L * (t - s) ^ σ) :=
        mul_le_mul_of_nonneg_left hgt_s (Real.rpow_pos_of_pos hts _).le
    _ = L * ((t - s) ^ (β - 2) * (t - s) ^ σ) := by ring
    _ = L * (t - s) ^ (β + σ - 2) := by
        rw [← Real.rpow_add hts, show β - 2 + σ = β + σ - 2 by ring]

private lemma rpow_sub_rpow_le_marchaud {γ v δ : ℝ} (hγ0 : γ ≤ 0) (hv : 0 < v) (hδ : 0 ≤ δ) :
    0 ≤ v ^ γ - (v + δ) ^ γ ∧ v ^ γ - (v + δ) ^ γ ≤ (-γ) * δ * v ^ (γ - 1) := by
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hv (by linarith) hγ0), ?_⟩
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp
  · rcases eq_or_lt_of_le hγ0 with rfl | hγ_neg
    · simp
    · have hderiv : ∀ x ∈ Icc v (v + δ),
          HasDerivAt (fun x : ℝ ↦ -x ^ γ) ((-γ) * x ^ (γ - 1)) x := fun x hx ↦ by
        have hx_pos : 0 < x := hv.trans_le hx.1
        have hd := ((hasDerivAt_id' x).rpow_const (p := γ) (Or.inl hx_pos.ne')).neg
        exact hd.congr_deriv (by rw [one_mul]; ring)
      have hint : IntervalIntegrable (fun x : ℝ ↦ (-γ) * x ^ (γ - 1)) volume v (v + δ) := by
        have hc : ContinuousOn (fun x : ℝ ↦ (-γ) * x ^ (γ - 1)) (Icc v (v + δ)) :=
          continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun x hx ↦ Or.inl (hv.trans_le hx.1).ne')
        exact hc.intervalIntegrable_of_Icc (by linarith)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hderiv x (by rwa [uIcc_of_le (by linarith)] at hx)) hint
      have hle_int : (∫ x in v..(v + δ), (-γ) * x ^ (γ - 1)) ≤
          ∫ _x in v..(v + δ), (-γ) * v ^ (γ - 1) := by
        refine intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
          fun x hx ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hv hx.1 (by linarith)) (by linarith)
      rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hle_int
      linarith

/-- If $0 < \beta < 1$, $0 < \sigma < 1$, $1 < \beta + \sigma$, and $g : \mathbb{R} \to
\mathbb{R}^M$ is $\sigma$-Hölder continuous on $[a, b]$ with $g(a) = 0$, then the Marchaud
derivative `marchaudDeriv β a g` is $(\beta + \sigma - 1)$-Hölder continuous on $[a, b]$. -/
theorem holderOnWith_marchaudDeriv_of_zero_left {M : ℕ} {β σ a b L : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin M)} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβσ : 1 < β + σ)
    (hg_cont : ContinuousOn g (Icc a b)) (hga : g a = 0)
    (hL_nn : 0 ≤ L) (hg_hold : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖g s - g t‖ ≤ L * |s - t| ^ σ) :
    ∃ K : ℝ≥0, HolderOnWith K (Real.toNNReal (β + σ - 1)) (marchaudDeriv β a g) (Icc a b) := by
  have hη_pos : 0 < β + σ - 1 := sub_pos.mpr hβσ
  have h2mβσ_pos : 0 < 2 - (β + σ) := by linarith
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have h1mβ_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have h2mβ_pos : 0 < 2 - β := by linarith
  let C₁ : ℝ := 1 + (1 - β) / (β + σ - 1)
  let C₂ : ℝ := 2 + (1 - β) * (2 / (β + σ - 1) + (2 - β) / (2 - (β + σ)))
  let C : ℝ := L / Real.Gamma β * max C₁ C₂
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (div_nonneg hL_nn hG.le) (hC₁_pos.le.trans (le_max_left _ _))
  have hg_from_a : ∀ t ∈ Icc a b, ‖g t‖ ≤ L * (t - a) ^ σ := fun t ht ↦ by
    have h := hg_hold t ht a ⟨le_rfl, ht.1.trans ht.2⟩
    rwa [hga, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
  have hwlog : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc a b → t₂ ∈ Icc a b → t₁ ≤ t₂ →
      ‖marchaudDeriv β a g t₂ - marchaudDeriv β a g t₁‖ ≤ C * (t₂ - t₁) ^ (β + σ - 1) := by
    intro t₁ t₂ ht₁ ht₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt12
    · simp [Real.zero_rpow hη_pos.ne']
    · let δ : ℝ := t₂ - t₁
      have hδ_pos : 0 < δ := sub_pos.mpr hlt12
      rcases eq_or_lt_of_le ht₁.1 with ht1_eq | hat₁
      · have hm0 : marchaudDeriv β a g t₁ = 0 := marchaudDeriv_of_le ht1_eq.symm.le g
        rw [hm0, sub_zero]
        have hlt_at2 : a < t₂ := ht1_eq ▸ hlt12
        rw [marchaudDeriv_apply_of_gt hlt_at2]
        have hδ_eq : t₂ - a = δ := by dsimp [δ]; linarith
        have hterm1 : ‖(t₂ - a) ^ (β - 1) • g t₂‖ ≤ L * δ ^ (β + σ - 1) := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hlt_at2) _)]
          calc (t₂ - a) ^ (β - 1) * ‖g t₂‖
              ≤ (t₂ - a) ^ (β - 1) * (L * (t₂ - a) ^ σ) :=
                mul_le_mul_of_nonneg_left (hg_from_a t₂ ht₂)
                  (Real.rpow_pos_of_pos (sub_pos.mpr hlt_at2) _).le
            _ = L * (δ ^ (β - 1) * δ ^ σ) := by rw [hδ_eq]; ring
            _ = L * δ ^ (β + σ - 1) := by
                rw [← Real.rpow_add hδ_pos, show β - 1 + σ = β + σ - 1 by ring]
        have hterm2 : ‖(1 - β) • ∫ s in Ioo a t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)‖ ≤
            (L * ((1 - β) / (β + σ - 1))) * δ ^ (β + σ - 1) := by
          have hpow_int : IntegrableOn (fun s : ℝ ↦ L * (t₂ - s) ^ (β + σ - 2)) (Ioo a t₂) := by
            have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β + σ - 2)) volume 0 δ :=
              intervalIntegral.intervalIntegrable_rpow' (by linarith)
            have h1 : IntervalIntegrable (fun s : ℝ ↦ (t₂ - s) ^ (β + σ - 2)) volume a t₂ := by
              have h := (h0.comp_sub_left t₂).symm
              simpa [sub_self, show t₂ - δ = a by dsimp [δ]; linarith] using h
            exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt_at2.le).mp h1).const_mul L
          have hnorm_le : ‖∫ s in Ioo a t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)‖ ≤
              ∫ s in Ioo a t₂, L * (t₂ - s) ^ (β + σ - 2) := by
            refine norm_integral_le_of_norm_le hpow_int ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hts : 0 < t₂ - s := sub_pos.mpr hs.2
            have hgt_s : ‖g t₂ - g s‖ ≤ L * (t₂ - s) ^ σ := by
              have h := hg_hold t₂ ht₂ s ⟨hs.1.le, hs.2.le.trans ht₂.2⟩
              rwa [abs_of_pos hts] at h
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hts _)]
            calc (t₂ - s) ^ (β - 2) * ‖g t₂ - g s‖
                ≤ (t₂ - s) ^ (β - 2) * (L * (t₂ - s) ^ σ) :=
                  mul_le_mul_of_nonneg_left hgt_s (Real.rpow_pos_of_pos hts _).le
              _ = L * ((t₂ - s) ^ (β - 2) * (t₂ - s) ^ σ) := by ring
              _ = L * (t₂ - s) ^ (β + σ - 2) := by
                  rw [← Real.rpow_add hts, show β - 2 + σ = β + σ - 2 by ring]
          have heval : ∫ s in Ioo a t₂, L * (t₂ - s) ^ (β + σ - 2) =
              L * (δ ^ (β + σ - 1) / (β + σ - 1)) := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt_at2.le,
              intervalIntegral.integral_const_mul,
              intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β + σ - 2)) t₂,
              sub_self, hδ_eq, integral_rpow (Or.inl (by linarith)),
              show β + σ - 2 + 1 = β + σ - 1 by ring, Real.zero_rpow hη_pos.ne', sub_zero]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hβ1)]
          calc (1 - β) * ‖∫ s in Ioo a t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)‖
              ≤ (1 - β) * (L * (δ ^ (β + σ - 1) / (β + σ - 1))) :=
                mul_le_mul_of_nonneg_left (hnorm_le.trans_eq heval) (by linarith)
            _ = (L * ((1 - β) / (β + σ - 1))) * δ ^ (β + σ - 1) := by ring
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG)]
        calc (Real.Gamma β)⁻¹ * ‖(t₂ - a) ^ (β - 1) • g t₂ +
                (1 - β) • ∫ s in Ioo a t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)‖
            ≤ (Real.Gamma β)⁻¹ * (‖(t₂ - a) ^ (β - 1) • g t₂‖ +
                ‖(1 - β) • ∫ s in Ioo a t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_pos.mpr hG).le
          _ ≤ (Real.Gamma β)⁻¹ * (L * δ ^ (β + σ - 1) +
                (L * ((1 - β) / (β + σ - 1))) * δ ^ (β + σ - 1)) :=
              mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (inv_pos.mpr hG).le
          _ = (L / Real.Gamma β * C₁) * δ ^ (β + σ - 1) := by dsimp [C₁]; ring
          _ ≤ C * δ ^ (β + σ - 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hδ_pos _).le
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hL_nn hG.le)
      · have hat₂ : a < t₂ := hat₁.trans hlt12
        rw [marchaudDeriv_apply_of_gt hat₂, marchaudDeriv_apply_of_gt hat₁, ← smul_sub]
        let U : ℝ := t₁ - a
        have hU_pos : 0 < U := sub_pos.mpr hat₁
        have ht₂a : t₂ - a = U + δ := by dsimp [U, δ]; ring
        let I₁ : EuclideanSpace ℝ (Fin M) :=
          ∫ s in Ioo a t₁, ((t₁ - s) ^ (β - 2)) • (g t₁ - g s)
        let I₂ : EuclideanSpace ℝ (Fin M) :=
          ∫ s in Ioo a t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)
        have hI₁_int := integrableOn_marchaud_tail hβσ hg_cont hg_hold ⟨hat₁, ht₁.2⟩
        have hI₂_int := integrableOn_marchaud_tail hβσ hg_cont hg_hold ⟨hat₂, ht₂.2⟩
        have hkernel_int_2 : IntegrableOn (fun s : ℝ ↦ (t₂ - s) ^ (β - 2)) (Ioo a t₁) := by
          have hc : ContinuousOn (fun s : ℝ ↦ (t₂ - s) ^ (β - 2)) (Icc a t₁) :=
            ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
              fun s hs ↦ Or.inl (by linarith [hs.2, hlt12])
          exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hkernel_val_2 : (1 - β) * (∫ s in Ioo a t₁, (t₂ - s) ^ (β - 2)) =
            δ ^ (β - 1) - (t₂ - a) ^ (β - 1) := by
          have h0_notMem : (0 : ℝ) ∉ uIcc δ (t₂ - a) := fun h0 ↦ by
            rw [uIcc_of_le (by dsimp [δ]; linarith)] at h0
            linarith [h0.1]
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat₁.le,
            intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β - 2)) t₂,
            show t₂ - t₁ = δ from rfl, integral_rpow (Or.inr ⟨by linarith, h0_notMem⟩),
            show β - 2 + 1 = β - 1 by ring]
          field_simp [show β - 1 ≠ 0 by linarith]
          ring
        have hI₂_split : I₂ =
            (∫ s in Ioo a t₁, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)) +
            ∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s) := by
          have h1 : IntegrableOn (fun s ↦ ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)) (Ioo a t₁) :=
            hI₂_int.mono_set (Ioo_subset_Ioo_right hlt12.le)
          have h2 : IntegrableOn (fun s ↦ ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)) (Ioo t₁ t₂) :=
            hI₂_int.mono_set (Ioo_subset_Ioo_left hat₁.le)
          have hi1 : IntervalIntegrable (fun s ↦ ((t₂ - s) ^ (β - 2)) • (g t₂ - g s))
              volume a t₁ :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hat₁.le).mpr h1
          have hi2 : IntervalIntegrable (fun s ↦ ((t₂ - s) ^ (β - 2)) • (g t₂ - g s))
              volume t₁ t₂ :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt12.le).mpr h2
          dsimp [I₂]
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat₂.le,
            ← intervalIntegral.integral_of_le hat₁.le, ← intervalIntegral.integral_of_le hlt12.le,
            ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hI₂_left_int1 : IntegrableOn (fun s ↦ ((t₂ - s) ^ (β - 2)) • (g t₂ - g t₁))
            (Ioo a t₁) := hkernel_int_2.smul_const (g t₂ - g t₁)
        have hI₂_left_int2 : IntegrableOn (fun s ↦ ((t₂ - s) ^ (β - 2)) • (g t₁ - g s))
            (Ioo a t₁) := by
          have hsub : IntegrableOn (fun s ↦ ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)) (Ioo a t₁) :=
            hI₂_int.mono_set (Ioo_subset_Ioo_right hlt12.le)
          have hcongr : EqOn (fun s ↦ ((t₂ - s) ^ (β - 2)) • (g t₂ - g s) -
                ((t₂ - s) ^ (β - 2)) • (g t₂ - g t₁))
              (fun s ↦ ((t₂ - s) ^ (β - 2)) • (g t₁ - g s)) (Ioo a t₁) := fun s _ ↦ by
            dsimp only
            rw [← smul_sub]
            congr 1
            abel
          exact (hsub.sub hI₂_left_int1).congr_fun hcongr measurableSet_Ioo
        have hI₂_left_eq : (∫ s in Ioo a t₁, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)) =
            (∫ s in Ioo a t₁, ((t₂ - s) ^ (β - 2)) • (g t₂ - g t₁)) +
            ∫ s in Ioo a t₁, ((t₂ - s) ^ (β - 2)) • (g t₁ - g s) := by
          rw [← integral_add hI₂_left_int1 hI₂_left_int2]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [← smul_add]; congr 1; abel
        have hdiff_id :
            ((t₂ - a) ^ (β - 1) • g t₂ + (1 - β) • I₂) -
            ((t₁ - a) ^ (β - 1) • g t₁ + (1 - β) • I₁) =
            ((t₂ - a) ^ (β - 1) - (t₁ - a) ^ (β - 1)) • g t₁ +
            (δ ^ (β - 1)) • (g t₂ - g t₁) +
            (1 - β) • (∫ s in Ioo a t₁,
              ((t₂ - s) ^ (β - 2) - (t₁ - s) ^ (β - 2)) • (g t₁ - g s)) +
            (1 - β) • (∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)) := by
          have h1_c : (1 - β) • (∫ s in Ioo a t₁, ((t₂ - s) ^ (β - 2)) • (g t₂ - g t₁)) =
              (δ ^ (β - 1) - (t₂ - a) ^ (β - 1)) • (g t₂ - g t₁) := by
            rw [integral_smul_const, smul_smul, hkernel_val_2]
          have h_sub_I1 : (∫ s in Ioo a t₁, ((t₂ - s) ^ (β - 2)) • (g t₁ - g s)) - I₁ =
              ∫ s in Ioo a t₁,
                ((t₂ - s) ^ (β - 2) - (t₁ - s) ^ (β - 2)) • (g t₁ - g s) := by
            dsimp [I₁]
            rw [← integral_sub hI₂_left_int2 hI₁_int]
            refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
            rw [sub_smul]
          rw [hI₂_split, hI₂_left_eq, smul_add, smul_add, h1_c]
          calc ((t₂ - a) ^ (β - 1) • g t₂ +
                (((δ ^ (β - 1) - (t₂ - a) ^ (β - 1)) • (g t₂ - g t₁) +
                  (1 - β) • (∫ s in Ioo a t₁, ((t₂ - s) ^ (β - 2)) • (g t₁ - g s))) +
                  (1 - β) • (∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)))) -
                ((t₁ - a) ^ (β - 1) • g t₁ + (1 - β) • I₁)
              = ((t₂ - a) ^ (β - 1) • g t₂ +
                  (δ ^ (β - 1) - (t₂ - a) ^ (β - 1)) • (g t₂ - g t₁) -
                  (t₁ - a) ^ (β - 1) • g t₁) +
                ((1 - β) • (∫ s in Ioo a t₁, ((t₂ - s) ^ (β - 2)) • (g t₁ - g s)) -
                  (1 - β) • I₁) +
                (1 - β) • (∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)) := by abel
            _ = (((t₂ - a) ^ (β - 1) - (t₁ - a) ^ (β - 1)) • g t₁ +
                  (δ ^ (β - 1)) • (g t₂ - g t₁)) +
                (1 - β) • ((∫ s in Ioo a t₁, ((t₂ - s) ^ (β - 2)) • (g t₁ - g s)) - I₁) +
                (1 - β) • (∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)) := by
                  rw [← smul_sub (1 - β)]
                  congr 2
                  rw [smul_sub, sub_smul, sub_smul, smul_sub, sub_smul]
                  abel
            _ = _ := by rw [h_sub_I1]
        have hP1 : ‖((t₂ - a) ^ (β - 1) - (t₁ - a) ^ (β - 1)) • g t₁‖ ≤
            L * δ ^ (β + σ - 1) := by
          have hker := rpow_sub_rpow_le_marchaud (γ := β - 1) (v := U) (δ := δ)
            (by linarith) hU_pos hδ_pos.le
          rw [ht₂a, show t₁ - a = U from rfl, norm_smul, Real.norm_eq_abs, abs_sub_comm,
            abs_of_nonneg hker.1]
          have hg1 := hg_from_a t₁ ht₁
          rcases le_or_gt U δ with hU_le | hU_gt
          · have hle1 : U ^ (β - 1) - (U + δ) ^ (β - 1) ≤ U ^ (β - 1) :=
              sub_le_self _ (Real.rpow_pos_of_pos (by positivity) _).le
            have hU_exp : U ^ (β - 1) * U ^ σ ≤ δ ^ (β + σ - 1) := by
              rw [← Real.rpow_add hU_pos, show β - 1 + σ = β + σ - 1 by ring]
              exact Real.rpow_le_rpow hU_pos.le hU_le hη_pos.le
            calc (U ^ (β - 1) - (U + δ) ^ (β - 1)) * ‖g t₁‖
                ≤ U ^ (β - 1) * (L * U ^ σ) :=
                  mul_le_mul hle1 hg1 (norm_nonneg _) (Real.rpow_pos_of_pos hU_pos _).le
              _ = L * (U ^ (β - 1) * U ^ σ) := by ring
              _ ≤ L * δ ^ (β + σ - 1) := mul_le_mul_of_nonneg_left hU_exp hL_nn
          · have hU_exp : U ^ (β - 2) * U ^ σ ≤ δ ^ (β + σ - 2) := by
              rw [← Real.rpow_add hU_pos, show β - 2 + σ = β + σ - 2 by ring]
              exact Real.rpow_le_rpow_of_nonpos hδ_pos hU_gt.le (by linarith)
            calc (U ^ (β - 1) - (U + δ) ^ (β - 1)) * ‖g t₁‖
                ≤ ((1 - β) * δ * U ^ (β - 2)) * (L * U ^ σ) := by
                  refine mul_le_mul ?_ hg1 (norm_nonneg _) (by positivity)
                  simpa [show -(β - 1) = 1 - β by ring, show β - 1 - 1 = β - 2 by ring]
                    using hker.2
              _ = L * ((1 - β) * δ * (U ^ (β - 2) * U ^ σ)) := by ring
              _ ≤ L * ((1 - β) * δ * δ ^ (β + σ - 2)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hU_exp (by positivity)) hL_nn
              _ = L * (1 - β) * (δ * δ ^ (β + σ - 2)) := by ring
              _ = L * (1 - β) * δ ^ (β + σ - 1) := by
                  congr 1
                  conv_lhs => lhs; rw [← Real.rpow_one δ]
                  rw [← Real.rpow_add hδ_pos, show 1 + (β + σ - 2) = β + σ - 1 by ring]
              _ ≤ L * 1 * δ ^ (β + σ - 1) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hδ_pos _).le
                  exact mul_le_mul_of_nonneg_left (by linarith) hL_nn
              _ = L * δ ^ (β + σ - 1) := by ring
        have hP2 : ‖(δ ^ (β - 1)) • (g t₂ - g t₁)‖ ≤ L * δ ^ (β + σ - 1) := by
          have hgt : ‖g t₂ - g t₁‖ ≤ L * δ ^ σ := by
            have h := hg_hold t₂ ht₂ t₁ ht₁
            rwa [abs_of_pos hδ_pos] at h
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hδ_pos _)]
          calc δ ^ (β - 1) * ‖g t₂ - g t₁‖
              ≤ δ ^ (β - 1) * (L * δ ^ σ) :=
                mul_le_mul_of_nonneg_left hgt (Real.rpow_pos_of_pos hδ_pos _).le
            _ = L * (δ ^ (β - 1) * δ ^ σ) := by ring
            _ = L * δ ^ (β + σ - 1) := by
                rw [← Real.rpow_add hδ_pos, show β - 1 + σ = β + σ - 1 by ring]
        have hP4 : ‖(1 - β) • ∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)‖ ≤
            (L * ((1 - β) / (β + σ - 1))) * δ ^ (β + σ - 1) := by
          have hpow_int : IntegrableOn (fun s : ℝ ↦ L * (t₂ - s) ^ (β + σ - 2)) (Ioo t₁ t₂) := by
            have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β + σ - 2)) volume 0 δ :=
              intervalIntegral.intervalIntegrable_rpow' (by linarith)
            have h1 : IntervalIntegrable (fun s : ℝ ↦ (t₂ - s) ^ (β + σ - 2)) volume t₁ t₂ := by
              have h := (h0.comp_sub_left t₂).symm
              simpa [sub_self, show t₂ - δ = t₁ by dsimp [δ]; ring] using h
            exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt12.le).mp h1).const_mul L
          have hnorm_le : ‖∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)‖ ≤
              ∫ s in Ioo t₁ t₂, L * (t₂ - s) ^ (β + σ - 2) := by
            refine norm_integral_le_of_norm_le hpow_int ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hts : 0 < t₂ - s := sub_pos.mpr hs.2
            have hgt_s : ‖g t₂ - g s‖ ≤ L * (t₂ - s) ^ σ := by
              have h := hg_hold t₂ ht₂ s ⟨ht₁.1.trans hs.1.le, hs.2.le.trans ht₂.2⟩
              rwa [abs_of_pos hts] at h
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hts _)]
            calc (t₂ - s) ^ (β - 2) * ‖g t₂ - g s‖
                ≤ (t₂ - s) ^ (β - 2) * (L * (t₂ - s) ^ σ) :=
                  mul_le_mul_of_nonneg_left hgt_s (Real.rpow_pos_of_pos hts _).le
              _ = L * ((t₂ - s) ^ (β - 2) * (t₂ - s) ^ σ) := by ring
              _ = L * (t₂ - s) ^ (β + σ - 2) := by
                  rw [← Real.rpow_add hts, show β - 2 + σ = β + σ - 2 by ring]
          have heval : ∫ s in Ioo t₁ t₂, L * (t₂ - s) ^ (β + σ - 2) =
              L * (δ ^ (β + σ - 1) / (β + σ - 1)) := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt12.le,
              intervalIntegral.integral_const_mul,
              intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β + σ - 2)) t₂,
              sub_self, show t₂ - t₁ = δ from rfl, integral_rpow (Or.inl (by linarith)),
              show β + σ - 2 + 1 = β + σ - 1 by ring, Real.zero_rpow hη_pos.ne', sub_zero]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hβ1)]
          calc (1 - β) * ‖∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s)‖
              ≤ (1 - β) * (L * (δ ^ (β + σ - 1) / (β + σ - 1))) :=
                mul_le_mul_of_nonneg_left (hnorm_le.trans_eq heval) (by linarith)
            _ = (L * ((1 - β) / (β + σ - 1))) * δ ^ (β + σ - 1) := by ring
        have hP3 : ‖(1 - β) • ∫ s in Ioo a t₁,
              ((t₂ - s) ^ (β - 2) - (t₁ - s) ^ (β - 2)) • (g t₁ - g s)‖ ≤
            (L * ((1 - β) * (1 / (β + σ - 1) + (2 - β) / (2 - (β + σ))))) *
              δ ^ (β + σ - 1) := by
          let m₀ : ℝ := max a (t₁ - δ)
          have hm₀_ge_a : a ≤ m₀ := le_max_left _ _
          have hm₀_lt_t₁ : m₀ < t₁ := max_lt hat₁ (by linarith)
          have hker_int : IntervalIntegrable
              (fun s : ℝ ↦
                L * (((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * (t₁ - s) ^ σ)) volume a t₁ := by
            have h0 : IntervalIntegrable
                (fun v : ℝ ↦ (v ^ (β - 2) - (v + δ) ^ (β - 2)) * v ^ σ) volume 0 U := by
              have hc1 : IntervalIntegrable (fun v : ℝ ↦ v ^ (β + σ - 2)) volume 0 U :=
                intervalIntegral.intervalIntegrable_rpow' (by linarith)
              have hc2 : ContinuousOn (fun v : ℝ ↦ (v + δ) ^ (β - 2) * v ^ σ) (Icc 0 U) :=
                (ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const)
                  fun v (hv : v ∈ Icc 0 U) ↦ Or.inl (by dsimp; linarith [hv.1, hδ_pos])).mul
                  (ContinuousOn.rpow_const continuousOn_id fun v _ ↦ Or.inr hσ0.le)
              have hsub_i := hc1.sub (hc2.intervalIntegrable_of_Icc hU_pos.le)
              rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hU_pos.le] at hsub_i ⊢
              refine hsub_i.congr ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
              rw [sub_mul, ← Real.rpow_add hv.1, show β - 2 + σ = β + σ - 2 by ring]
            have h1 := ((h0.const_mul L).comp_sub_left t₁).symm
            rw [sub_zero, show t₁ - U = a by dsimp [U]; ring] at h1
            refine h1.congr fun s _ ↦ ?_
            have : t₁ - s + δ = t₂ - s := by dsimp [δ]; ring
            rw [this]
          have hnorm3 : ‖∫ s in Ioo a t₁,
              ((t₂ - s) ^ (β - 2) - (t₁ - s) ^ (β - 2)) • (g t₁ - g s)‖ ≤
              ∫ s in a..t₁,
                L * (((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * (t₁ - s) ^ σ) := by
            rw [intervalIntegral.integral_of_le hat₁.le, integral_Ioc_eq_integral_Ioo]
            refine norm_integral_le_of_norm_le
              ((intervalIntegrable_iff_integrableOn_Ioo_of_le hat₁.le).mp hker_int) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hts1 : 0 < t₁ - s := sub_pos.mpr hs.2
            have hk_nn : 0 ≤ (t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2) := by
              rw [show t₂ - s = (t₁ - s) + δ by dsimp [δ]; ring]
              exact (rpow_sub_rpow_le_marchaud (by linarith) hts1 hδ_pos.le).1
            have hgs : ‖g t₁ - g s‖ ≤ L * (t₁ - s) ^ σ := by
              have h := hg_hold t₁ ht₁ s ⟨hs.1.le, hs.2.le.trans ht₁.2⟩
              rwa [abs_of_pos hts1] at h
            rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hk_nn]
            calc ((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * ‖g t₁ - g s‖
                ≤ ((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * (L * (t₁ - s) ^ σ) :=
                  mul_le_mul_of_nonneg_left hgs hk_nn
              _ = L * (((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * (t₁ - s) ^ σ) := by ring
          have hker_left : IntervalIntegrable
              (fun s : ℝ ↦ L * (((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * (t₁ - s) ^ σ))
              volume a m₀ :=
            hker_int.mono_set (by
              rw [uIcc_of_le hm₀_ge_a, uIcc_of_le hat₁.le]
              exact Icc_subset_Icc_right hm₀_lt_t₁.le)
          have hker_right : IntervalIntegrable
              (fun s : ℝ ↦ L * (((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * (t₁ - s) ^ σ))
              volume m₀ t₁ :=
            hker_int.mono_set (by
              rw [uIcc_of_le hm₀_lt_t₁.le, uIcc_of_le hat₁.le]
              exact Icc_subset_Icc_left hm₀_ge_a)
          have hnear : (∫ s in m₀..t₁,
                L * (((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * (t₁ - s) ^ σ)) ≤
              (L * (1 / (β + σ - 1))) * δ ^ (β + σ - 1) := by
            have hmaj : IntervalIntegrable
                (fun s : ℝ ↦ L * (t₁ - s) ^ (β + σ - 2)) volume m₀ t₁ := by
              have h0 : IntervalIntegrable (fun v : ℝ ↦ v ^ (β + σ - 2)) volume 0 (t₁ - m₀) :=
                intervalIntegral.intervalIntegrable_rpow' (by linarith)
              simpa [sub_self] using ((h0.const_mul L).comp_sub_left t₁).symm
            have hmono : (∫ s in m₀..t₁,
                  L * (((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * (t₁ - s) ^ σ)) ≤
                ∫ s in m₀..t₁, L * (t₁ - s) ^ (β + σ - 2) := by
              rw [intervalIntegral.integral_of_le hm₀_lt_t₁.le,
                intervalIntegral.integral_of_le hm₀_lt_t₁.le,
                integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
              refine setIntegral_mono_on
                ((intervalIntegrable_iff_integrableOn_Ioo_of_le hm₀_lt_t₁.le).mp hker_right)
                ((intervalIntegrable_iff_integrableOn_Ioo_of_le hm₀_lt_t₁.le).mp hmaj)
                measurableSet_Ioo fun s hs ↦ ?_
              have hts1 : 0 < t₁ - s := sub_pos.mpr hs.2
              have hts2 : 0 < t₂ - s := by linarith
              refine mul_le_mul_of_nonneg_left ?_ hL_nn
              calc ((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * (t₁ - s) ^ σ
                  ≤ (t₁ - s) ^ (β - 2) * (t₁ - s) ^ σ :=
                    mul_le_mul_of_nonneg_right
                      (sub_le_self _ (Real.rpow_pos_of_pos hts2 _).le)
                      (Real.rpow_pos_of_pos hts1 _).le
                _ = (t₁ - s) ^ (β + σ - 2) := by
                    rw [← Real.rpow_add hts1, show β - 2 + σ = β + σ - 2 by ring]
            have heval : (∫ s in m₀..t₁, L * (t₁ - s) ^ (β + σ - 2)) =
                L * ((t₁ - m₀) ^ (β + σ - 1) / (β + σ - 1)) := by
              rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ (β + σ - 2)) t₁,
                sub_self, integral_rpow (Or.inl (by linarith)),
                show β + σ - 2 + 1 = β + σ - 1 by ring, Real.zero_rpow hη_pos.ne', sub_zero]
            have htm_le : t₁ - m₀ ≤ δ := by
              dsimp [m₀]; linarith [le_max_right a (t₁ - δ)]
            refine hmono.trans (heval.trans_le ?_)
            have hrp : (t₁ - m₀) ^ (β + σ - 1) ≤ δ ^ (β + σ - 1) :=
              Real.rpow_le_rpow (sub_pos.mpr hm₀_lt_t₁).le htm_le hη_pos.le
            calc L * ((t₁ - m₀) ^ (β + σ - 1) / (β + σ - 1))
                ≤ L * (δ ^ (β + σ - 1) / (β + σ - 1)) :=
                  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrp hη_pos.le) hL_nn
              _ = (L * (1 / (β + σ - 1))) * δ ^ (β + σ - 1) := by ring
          have hfar : (∫ s in a..m₀,
                L * (((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * (t₁ - s) ^ σ)) ≤
              (L * ((2 - β) / (2 - (β + σ)))) * δ ^ (β + σ - 1) := by
            rcases eq_or_lt_of_le hm₀_ge_a with hm₀_eq | hm₀_gt
            · rw [← hm₀_eq, intervalIntegral.integral_same]
              have h2mβ_nn : 0 ≤ 2 - β := by linarith
              positivity
            · have hm₀_val : m₀ = t₁ - δ :=
                max_eq_right ((not_le.mp fun hle ↦ hm₀_gt.ne' (max_eq_left hle)).le)
              have hmaj_far : IntervalIntegrable
                  (fun s : ℝ ↦ (L * ((2 - β) * δ)) * (t₁ - s) ^ (β + σ - 3)) volume a m₀ := by
                have hc : ContinuousOn (fun s : ℝ ↦ (t₁ - s) ^ (β + σ - 3)) (Icc a m₀) :=
                  ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
                    fun s hs ↦ Or.inl (by linarith [hs.2, hm₀_lt_t₁])
                exact (hc.intervalIntegrable_of_Icc hm₀_gt.le).const_mul _
              have hmono_far : (∫ s in a..m₀,
                    L * (((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * (t₁ - s) ^ σ)) ≤
                  ∫ s in a..m₀, (L * ((2 - β) * δ)) * (t₁ - s) ^ (β + σ - 3) := by
                refine intervalIntegral.integral_mono_on hm₀_gt.le hker_left hmaj_far fun s hs ↦ ?_
                have hts1 : 0 < t₁ - s := by linarith [hs.2, hm₀_lt_t₁]
                have hder := (rpow_sub_rpow_le_marchaud (γ := β - 2) (v := t₁ - s) (δ := δ)
                  (by linarith) hts1 hδ_pos.le).2
                rw [show t₁ - s + δ = t₂ - s by dsimp [δ]; ring] at hder
                have hder' : (t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2) ≤
                    (2 - β) * δ * (t₁ - s) ^ (β - 3) := by
                  simpa [show -(β - 2) = 2 - β by ring, show β - 2 - 1 = β - 3 by ring]
                    using hder
                calc L * (((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * (t₁ - s) ^ σ)
                    ≤ L * (((2 - β) * δ * (t₁ - s) ^ (β - 3)) * (t₁ - s) ^ σ) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_right hder' (Real.rpow_pos_of_pos hts1 _).le) hL_nn
                  _ = (L * ((2 - β) * δ)) * ((t₁ - s) ^ (β - 3) * (t₁ - s) ^ σ) := by ring
                  _ = (L * ((2 - β) * δ)) * (t₁ - s) ^ (β + σ - 3) := by
                      rw [← Real.rpow_add hts1, show β - 3 + σ = β + σ - 3 by ring]
              have heval_far : (∫ s in a..m₀,
                    (L * ((2 - β) * δ)) * (t₁ - s) ^ (β + σ - 3)) =
                  (L * ((2 - β) * δ)) *
                    ((δ ^ (β + σ - 2) - U ^ (β + σ - 2)) / (2 - (β + σ))) := by
                have h0_notMem : (0 : ℝ) ∉ uIcc δ U := fun h0 ↦ by
                  rw [uIcc_of_le (by dsimp [U]; linarith : δ ≤ U)] at h0
                  linarith [h0.1]
                rw [intervalIntegral.integral_const_mul,
                  intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ (β + σ - 3)) t₁,
                  show t₁ - m₀ = δ by linarith, show t₁ - a = U from rfl,
                  integral_rpow (Or.inr ⟨by linarith, h0_notMem⟩)]
                congr 1
                have hexp : β + σ - 3 + 1 = β + σ - 2 := by ring
                rw [hexp]
                field_simp [show β + σ - 2 ≠ 0 by linarith, h2mβσ_pos.ne']
                ring
              refine hmono_far.trans (heval_far.trans_le ?_)
              have hdrop : (δ ^ (β + σ - 2) - U ^ (β + σ - 2)) / (2 - (β + σ)) ≤
                  δ ^ (β + σ - 2) / (2 - (β + σ)) :=
                div_le_div_of_nonneg_right
                  (sub_le_self _ (Real.rpow_pos_of_pos hU_pos _).le) h2mβσ_pos.le
              have h2mβ_nn : 0 ≤ 2 - β := by linarith
              calc (L * ((2 - β) * δ)) *
                    ((δ ^ (β + σ - 2) - U ^ (β + σ - 2)) / (2 - (β + σ)))
                  ≤ (L * ((2 - β) * δ)) * (δ ^ (β + σ - 2) / (2 - (β + σ))) :=
                    mul_le_mul_of_nonneg_left hdrop (by positivity)
                _ = (L * ((2 - β) / (2 - (β + σ)))) * (δ * δ ^ (β + σ - 2)) := by ring
                _ = (L * ((2 - β) / (2 - (β + σ)))) * δ ^ (β + σ - 1) := by
                    congr 1
                    conv_lhs => lhs; rw [← Real.rpow_one δ]
                    rw [← Real.rpow_add hδ_pos, show 1 + (β + σ - 2) = β + σ - 1 by ring]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hβ1)]
          have hsum3 : (∫ s in a..t₁,
                L * (((t₁ - s) ^ (β - 2) - (t₂ - s) ^ (β - 2)) * (t₁ - s) ^ σ)) ≤
              (L * (1 / (β + σ - 1) + (2 - β) / (2 - (β + σ)))) * δ ^ (β + σ - 1) := by
            rw [← intervalIntegral.integral_add_adjacent_intervals hker_left hker_right]
            exact (add_le_add hfar hnear).trans_eq (by ring)
          calc (1 - β) * ‖∫ s in Ioo a t₁,
                  ((t₂ - s) ^ (β - 2) - (t₁ - s) ^ (β - 2)) • (g t₁ - g s)‖
              ≤ (1 - β) * ((L * (1 / (β + σ - 1) + (2 - β) / (2 - (β + σ)))) *
                  δ ^ (β + σ - 1)) :=
                mul_le_mul_of_nonneg_left (hnorm3.trans hsum3) (by linarith)
            _ = _ := by ring
        rw [hdiff_id, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG)]
        have hadd4 :
            ‖((t₂ - a) ^ (β - 1) - (t₁ - a) ^ (β - 1)) • g t₁ +
              (δ ^ (β - 1)) • (g t₂ - g t₁) +
              (1 - β) • (∫ s in Ioo a t₁,
                ((t₂ - s) ^ (β - 2) - (t₁ - s) ^ (β - 2)) • (g t₁ - g s)) +
              (1 - β) • (∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s))‖ ≤
            L * C₂ * δ ^ (β + σ - 1) := by
          have h12_tri :
              ‖((t₂ - a) ^ (β - 1) - (t₁ - a) ^ (β - 1)) • g t₁ +
                  (δ ^ (β - 1)) • (g t₂ - g t₁)‖ ≤
                ‖((t₂ - a) ^ (β - 1) - (t₁ - a) ^ (β - 1)) • g t₁‖ +
                  ‖(δ ^ (β - 1)) • (g t₂ - g t₁)‖ :=
            norm_add_le _ _
          have h123_tri :
              ‖((t₂ - a) ^ (β - 1) - (t₁ - a) ^ (β - 1)) • g t₁ +
                  (δ ^ (β - 1)) • (g t₂ - g t₁) +
                  (1 - β) • (∫ s in Ioo a t₁,
                    ((t₂ - s) ^ (β - 2) - (t₁ - s) ^ (β - 2)) • (g t₁ - g s))‖ ≤
                ‖((t₂ - a) ^ (β - 1) - (t₁ - a) ^ (β - 1)) • g t₁‖ +
                  ‖(δ ^ (β - 1)) • (g t₂ - g t₁)‖ +
                  ‖(1 - β) • (∫ s in Ioo a t₁,
                    ((t₂ - s) ^ (β - 2) - (t₁ - s) ^ (β - 2)) • (g t₁ - g s))‖ :=
            (norm_add_le _ _).trans (add_le_add h12_tri le_rfl)
          calc _ ≤ ‖((t₂ - a) ^ (β - 1) - (t₁ - a) ^ (β - 1)) • g t₁ +
                    (δ ^ (β - 1)) • (g t₂ - g t₁) +
                    (1 - β) • (∫ s in Ioo a t₁,
                      ((t₂ - s) ^ (β - 2) - (t₁ - s) ^ (β - 2)) • (g t₁ - g s))‖ +
                  ‖(1 - β) • (∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s))‖ :=
                norm_add_le _ _
            _ ≤ (‖((t₂ - a) ^ (β - 1) - (t₁ - a) ^ (β - 1)) • g t₁‖ +
                  ‖(δ ^ (β - 1)) • (g t₂ - g t₁)‖ +
                  ‖(1 - β) • (∫ s in Ioo a t₁,
                    ((t₂ - s) ^ (β - 2) - (t₁ - s) ^ (β - 2)) • (g t₁ - g s))‖) +
                  ‖(1 - β) • (∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 2)) • (g t₂ - g s))‖ :=
                add_le_add h123_tri le_rfl
            _ ≤ (L * δ ^ (β + σ - 1) + L * δ ^ (β + σ - 1) +
                  (L * ((1 - β) * (1 / (β + σ - 1) + (2 - β) / (2 - (β + σ))))) *
                    δ ^ (β + σ - 1)) +
                  (L * ((1 - β) / (β + σ - 1))) * δ ^ (β + σ - 1) :=
                add_le_add (add_le_add (add_le_add hP1 hP2) hP3) hP4
            _ = L * C₂ * δ ^ (β + σ - 1) := by dsimp [C₂]; ring
        calc (Real.Gamma β)⁻¹ * _ ≤ (Real.Gamma β)⁻¹ * (L * C₂ * δ ^ (β + σ - 1)) :=
              mul_le_mul_of_nonneg_left hadd4 (inv_pos.mpr hG).le
          _ = (L / Real.Gamma β * C₂) * δ ^ (β + σ - 1) := by ring
          _ ≤ C * δ ^ (β + σ - 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hδ_pos _).le
              exact mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hL_nn hG.le)
  refine ⟨Real.toNNReal C, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rw [edist_dist, edist_dist]
  have hd : dist (marchaudDeriv β a g t₁) (marchaudDeriv β a g t₂) ≤
      C * dist t₁ t₂ ^ (β + σ - 1) := by
    rcases le_total t₁ t₂ with h12 | h21
    · rw [dist_comm (marchaudDeriv _ _ _ _), dist_eq_norm, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hwlog ht₁ ht₂ h12
    · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hwlog ht₂ ht₁ h21
  refine (ENNReal.ofReal_le_ofReal hd).trans_eq ?_
  symm
  rw [ENNReal.ofReal_mul hC_nn, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal C hC_nn, Real.coe_toNNReal _ hη_pos.le,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hη_pos.le]

/-- **Fundamental Theorem of Calculus for the Marchaud derivative of a fractional integral**:
if $0 < \beta < 1$, $0 < \sigma < 1$, $1 < \beta + \sigma$, $a < b$, and
$g : \mathbb{R} \to \mathbb{R}^M$ is $\sigma$-Hölder continuous on $[a, b]$ with $g(a) = 0$, then
$$\int_a^x (\mathcal{D}_{a^+}^{1 - \beta} g)(t) \, \mathrm{d}t = ({}_a\mathfrak{I}^\beta g)(x)$$
for all $x \in [a, b]$, and hence ${}_a\mathfrak{I}^\beta g$ is differentiable within $[a, b]$ at
every $x \in [a, b]$ with derivative `marchaudDeriv β a g x`. -/
theorem hasDerivWithinAt_rlIntegral_of_zero_left {M : ℕ} {β σ a b L : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin M)} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβσ : 1 < β + σ) (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b)) (hga : g a = 0)
    (hL_nn : 0 ≤ L) (hg_hold : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖g s - g t‖ ≤ L * |s - t| ^ σ) :
    (∀ x ∈ Icc a b,
      (∫ t in a..x, marchaudDeriv β a g t) = rlIntegral β a g x) ∧
    (∀ x ∈ Icc a b,
      HasDerivWithinAt (rlIntegral β a g) (marchaudDeriv β a g x) (Icc a b) x) := by
  obtain ⟨K_m, hKm⟩ := holderOnWith_marchaudDeriv_of_zero_left hβ0 hβ1 hσ0 hσ1 hβσ hg_cont hga
    hL_nn hg_hold
  have hη_pos : 0 < β + σ - 1 := sub_pos.mpr hβσ
  have hm_cont : ContinuousOn (marchaudDeriv β a g) (Icc a b) :=
    hKm.continuousOn (Real.toNNReal_pos.mpr hη_pos)
  have hint_eq : ∀ x ∈ Icc a b, (∫ t in a..x, marchaudDeriv β a g t) = rlIntegral β a g x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · simp [rlIntegral_same]
    · have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
      have hg_from_a : ∀ t ∈ Icc a x, ‖g t‖ ≤ L * (t - a) ^ σ := fun t ht ↦ by
        have h := hg_hold t ⟨ht.1, ht.2.trans hx.2⟩ a ⟨le_rfl, hab.le⟩
        rwa [hga, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
      let ε : ℕ → ℝ := fun n ↦ (x - a) / ((n : ℝ) + 2)
      have hε_pos : ∀ n, 0 < ε n := fun n ↦ div_pos (sub_pos.mpr hax) (by positivity)
      have hε_lt : ∀ n, ε n < x - a := fun n ↦ by
        dsimp [ε]
        rw [div_lt_iff₀ (by positivity)]
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [sub_pos.mpr hax]
      have hε_tend : Tendsto ε atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let F : ℕ → ℝ → EuclideanSpace ℝ (Fin M) := fun n t ↦
        if a + ε n < t then
          (t - a) ^ (β - 1) • g t +
            (1 - β) • (∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • (g t - g s)) -
            (ε n) ^ (β - 1) • (g t - g (t - ε n))
        else 0
      let gext : ℝ → EuclideanSpace ℝ (Fin M) := fun s ↦ g (Set.projIcc a x hax.le s)
      have hgext_cont : Continuous gext :=
        (hg_cont.mono (Icc_subset_Icc_right hx.2)).domRestrict.comp continuous_projIcc
      have hgext_eq : EqOn gext g (Icc a x) := fun s hs ↦ by
        dsimp [gext]; rw [Set.projIcc_of_mem hax.le hs]
      obtain ⟨Mg₀, hMg₀⟩ :=
        isCompact_Icc.exists_bound_of_continuousOn (hg_cont.mono (Icc_subset_Icc_right hx.2))
      let Mg : ℝ := max 0 Mg₀
      have hMg_nn : 0 ≤ Mg := le_max_left 0 Mg₀
      have hgext_le : ∀ s : ℝ, ‖gext s‖ ≤ Mg := fun s ↦
        (hMg₀ (Set.projIcc a x hax.le s) (Set.projIcc a x hax.le s).2).trans (le_max_right 0 Mg₀)
      have hF_prop : ∀ n : ℕ,
          AEStronglyMeasurable (F n) (volume.restrict (Ioo a x)) ∧
            (∫ t in Ioo a x, F n t) =
              ∫ s in Ioo a (x - ε n), ((x - s) ^ (β - 1)) • g s := fun n ↦ by
        have hax_eps : a + ε n < x := by linarith [hε_lt n]
        have hsub_t : Ioo (a + ε n) x ⊆ Ioo a x :=
          Ioo_subset_Ioo_left (by linarith [hε_pos n])
        let G_fn : ℝ → EuclideanSpace ℝ (Fin M) := fun t ↦
          ((β - 1) • ∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • g s) +
            (ε n) ^ (β - 1) • g (t - ε n)
        have hF_eq_G : ∀ t ∈ Ioo (a + ε n) x, F n t = G_fn t := fun t ht ↦ by
          have hgt : a + ε n < t := ht.1
          have hlt_eps : ε n < t - a := by linarith
          have hint_const_gs : IntegrableOn (fun s ↦ ((t - s) ^ (β - 2)) • g t)
              (Ioo a (t - ε n)) := by
            have hc : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (β - 2)) (Icc a (t - ε n)) :=
              ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
                fun s hs ↦ Or.inl (by linarith [hs.2, hε_pos n])
            exact (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).smul_const _
          have hint_gs :
              IntegrableOn (fun s ↦ ((t - s) ^ (β - 2)) • g s) (Ioo a (t - ε n)) := by
            have hc1 : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (β - 2)) (Icc a (t - ε n)) :=
              ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
                fun s hs ↦ Or.inl (by linarith [hs.2, hε_pos n])
            have hc2 : ContinuousOn g (Icc a (t - ε n)) :=
              hg_cont.mono (Icc_subset_Icc_right (by linarith [ht.2, hx.2, hε_pos n]))
            exact (hc1.smul hc2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
          have hker_eval : (1 - β) * (∫ s in Ioo a (t - ε n), (t - s) ^ (β - 2)) =
              (ε n) ^ (β - 1) - (t - a) ^ (β - 1) := by
            have h0_notMem : (0 : ℝ) ∉ uIcc (ε n) (t - a) := fun h0 ↦ by
              rw [uIcc_of_le hlt_eps.le] at h0
              linarith [h0.1, hε_pos n]
            rw [← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le (by linarith : a ≤ t - ε n),
              intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β - 2)) t,
              show t - (t - ε n) = ε n by ring,
              integral_rpow (Or.inr ⟨by linarith, h0_notMem⟩), show β - 2 + 1 = β - 1 by ring]
            field_simp [show β - 1 ≠ 0 by linarith]
            ring
          dsimp [F, G_fn]
          rw [ite_eq_left hgt]
          have hsplit : (∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • (g t - g s)) =
              (∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • g t) -
              ∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • g s := by
            rw [← integral_sub hint_const_gs hint_gs]
            refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
            rw [smul_sub]
          rw [hsplit, smul_sub, integral_smul_const, smul_smul, hker_eval, smul_sub, sub_smul,
            show β - 1 = -(1 - β) by ring, neg_smul]
          abel
        have hF_ind_pt : EqOn (F n) ((Ioo (a + ε n) x).indicator G_fn) (Ioo a x) := fun t ht ↦ by
          by_cases hgt : a + ε n < t
          · have ht_mem : t ∈ Ioo (a + ε n) x := ⟨hgt, ht.2⟩
            rw [indicator_of_mem ht_mem, hF_eq_G t ht_mem]
          · have hnot : t ∉ Ioo (a + ε n) x := fun h ↦ hgt h.1
            rw [indicator_of_notMem hnot]; simp [F, hgt]
        let Tset : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1 - ε n}
        have hT_meas : MeasurableSet Tset :=
          (isOpen_lt continuous_snd (continuous_fst.sub continuous_const)).measurableSet
        let K : ℝ × ℝ → EuclideanSpace ℝ (Fin M) := Tset.indicator fun p ↦
          ((β - 1) * (p.1 - p.2) ^ (β - 2)) • gext p.2
        let μ : Measure ℝ := volume.restrict (Ioo a x)
        have hμ_fin : IsFiniteMeasure μ := by
          rw [isFiniteMeasure_iff, Measure.restrict_apply_univ]; exact measure_Ioo_lt_top
        have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
          refine AEStronglyMeasurable.indicator ?_ hT_meas
          have hm1 : Measurable fun p : ℝ × ℝ ↦ (β - 1) * (p.1 - p.2) ^ (β - 2) :=
            measurable_const.mul ((measurable_fst.sub measurable_snd).pow_const _)
          exact hm1.aestronglyMeasurable.smul (hgext_cont.comp continuous_snd).aestronglyMeasurable
        have hK_int : Integrable K (μ.prod μ) := by
          refine Integrable.of_bound hK_meas (|β - 1| * (ε n) ^ (β - 2) * Mg) ?_
          refine ae_of_all _ fun p ↦ ?_
          by_cases hst : p.2 < p.1 - ε n
          · have hts_ge : ε n < p.1 - p.2 := by linarith
            have hts_pos : 0 < p.1 - p.2 := (hε_pos n).trans hts_ge
            have hrp_le : (p.1 - p.2) ^ (β - 2) ≤ (ε n) ^ (β - 2) :=
              Real.rpow_le_rpow_of_nonpos (hε_pos n) hts_ge.le (by linarith)
            dsimp [K]
            rw [indicator_of_mem (show p ∈ Tset from hst), norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos hts_pos _)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hrp_le (abs_nonneg _))
              (hgext_le p.2) (norm_nonneg _) (by positivity)
          · simp only [K, Tset, Set.mem_ofPred_eq, hst, not_false_eq_true, indicator_of_notMem,
              norm_zero]
            exact mul_nonneg (mul_nonneg (abs_nonneg _)
              (Real.rpow_pos_of_pos (hε_pos n) _).le) hMg_nn
        have hK_slice_t : ∀ t ∈ Ioo a x, ∀ s ∈ Ioo a x, K (t, s) =
            if a + ε n < t then
              (Ioo a (t - ε n)).indicator
                (fun s ↦ ((β - 1) * (t - s) ^ (β - 2)) • g s) s
            else 0 := fun t _ s hs ↦ by
          by_cases hgt : a + ε n < t
          · rw [ite_eq_left hgt]
            by_cases hst : s < t - ε n
            · have hmem : s ∈ Ioo a (t - ε n) := ⟨hs.1, hst⟩
              simp [K, Tset, hst, indicator_of_mem hmem, hgext_eq (Ioo_subset_Icc_self hs)]
            · simp [K, Tset, hst]
          · rw [ite_eq_right hgt]
            have hnot : ¬ s < t - ε n := by linarith [hs.1]
            simp [K, Tset, hnot]
        have hK_slice_s : ∀ s ∈ Ioo a x, ∀ t ∈ Ioo a x, K (t, s) =
            if s < x - ε n then
              (Ioo (s + ε n) x).indicator
                (fun t ↦ ((β - 1) * (t - s) ^ (β - 2)) • g s) t
            else 0 := fun s hs t ht ↦ by
          by_cases hsx : s < x - ε n
          · rw [ite_eq_left hsx]
            by_cases hst : s < t - ε n
            · have hmem : t ∈ Ioo (s + ε n) x := ⟨by linarith, ht.2⟩
              simp [K, Tset, hst, indicator_of_mem hmem, hgext_eq (Ioo_subset_Icc_self hs)]
            · have hnot : t ∉ Ioo (s + ε n) x := fun h ↦ hst (by linarith [h.1])
              simp [K, Tset, hst, indicator_of_notMem hnot]
          · rw [ite_eq_right hsx]
            have hnot : ¬ s < t - ε n := by linarith [ht.2]
            simp [K, Tset, hnot]
        have hFub_lhs : ∫ t in Ioo (a + ε n) x,
              (β - 1) • (∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • g s) =
            ∫ z in Ioo a x ×ˢ Ioo a x, K z := by
          rw [Measure.volume_eq_prod, setIntegral_prod K
            (by simpa [IntegrableOn, Measure.prod_restrict, μ] using hK_int)]
          have hzero : (∫ t in Ioc a (a + ε n), ∫ s in Ioo a x, K (t, s)) = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
            refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
            rw [hK_slice_t t ⟨ht.1, ht.2.trans_lt hax_eps⟩ s hs, ite_eq_right (not_lt.mpr ht.2)]
          have hsplit_t : (∫ t in Ioo a x, ∫ s in Ioo a x, K (t, s)) =
              (∫ t in Ioc a (a + ε n), ∫ s in Ioo a x, K (t, s)) +
              ∫ t in Ioo (a + ε n) x, ∫ s in Ioo a x, K (t, s) := by
            have h_int_t : IntervalIntegrable (fun t ↦ ∫ s in Ioo a x, K (t, s)) volume a x :=
              (intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mpr hK_int.integral_prod_left
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              (h_int_t.mono_set (by
                rw [uIcc_of_le (by linarith [hε_pos n] : a ≤ a + ε n), uIcc_of_le hax.le]
                exact Icc_subset_Icc_right hax_eps.le))
              (h_int_t.mono_set (by
                rw [uIcc_of_le hax_eps.le, uIcc_of_le hax.le]
                exact Icc_subset_Icc_left (by linarith [hε_pos n])))
            rw [intervalIntegral.integral_of_le hax.le,
              intervalIntegral.integral_of_le (by linarith [hε_pos n] : a ≤ a + ε n),
              intervalIntegral.integral_of_le hax_eps.le,
              integral_Ioc_eq_integral_Ioo (x := a) (y := x),
              integral_Ioc_eq_integral_Ioo (x := a + ε n) (y := x)] at h1
            exact h1.symm
          rw [hsplit_t, hzero, zero_add]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have hsub : Ioo a (t - ε n) ⊆ Ioo a x :=
            Ioo_subset_Ioo_right (by linarith [ht.2, hε_pos n])
          have hcongr : ∫ s in Ioo a x, K (t, s) =
              ∫ s in Ioo a x, (Ioo a (t - ε n)).indicator
                (fun s ↦ ((β - 1) * (t - s) ^ (β - 2)) • g s) s :=
            setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
              rw [hK_slice_t t ⟨(by linarith [hε_pos n] : a < a + ε n).trans ht.1, ht.2⟩ s hs,
                ite_eq_left ht.1]
          rw [hcongr, integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset hsub, ← integral_smul]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [smul_smul]
        have hFub_rhs : ∫ z in Ioo a x ×ˢ Ioo a x, K z =
            (∫ s in Ioo a (x - ε n), ((x - s) ^ (β - 1)) • g s) -
              (ε n) ^ (β - 1) • ∫ s in Ioo a (x - ε n), g s := by
          have hK_swap : Integrable (fun z : ℝ × ℝ ↦ K z.swap) (μ.prod μ) := hK_int.swap
          rw [Measure.volume_eq_prod, ← setIntegral_prod_swap,
            setIntegral_prod (fun z ↦ K z.swap)
              (by simpa [IntegrableOn, Measure.prod_restrict, μ] using hK_swap)]
          simp only [Prod.swap_prod_mk]
          have hzero : (∫ s in Ioo (x - ε n) x, ∫ t in Ioo a x, K (t, s)) = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
            refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
            rw [hK_slice_s s ⟨(by linarith [hε_lt n] : a < x - ε n).trans hs.1, hs.2⟩ t ht,
              ite_eq_right (not_lt.mpr hs.1.le)]
          have h_int_s : IntervalIntegrable (fun s ↦ ∫ t in Ioo a x, K (t, s)) volume a x :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mpr hK_int.integral_prod_right
          have hsplit_s : (∫ s in Ioo a x, ∫ t in Ioo a x, K (t, s)) =
              (∫ s in Ioo a (x - ε n), ∫ t in Ioo a x, K (t, s)) +
              ∫ s in Ioo (x - ε n) x, ∫ t in Ioo a x, K (t, s) := by
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              (h_int_s.mono_set (by
                rw [uIcc_of_le (by linarith [hε_lt n] : a ≤ x - ε n), uIcc_of_le hax.le]
                exact Icc_subset_Icc_right (by linarith [hε_pos n])))
              (h_int_s.mono_set (by
                rw [uIcc_of_le (by linarith [hε_pos n] : x - ε n ≤ x), uIcc_of_le hax.le]
                exact Icc_subset_Icc_left (by linarith [hε_lt n])))
            rw [intervalIntegral.integral_of_le hax.le,
              intervalIntegral.integral_of_le (by linarith [hε_lt n] : a ≤ x - ε n),
              intervalIntegral.integral_of_le (by linarith [hε_pos n] : x - ε n ≤ x),
              integral_Ioc_eq_integral_Ioo (x := a) (y := x),
              integral_Ioc_eq_integral_Ioo (x := a) (y := x - ε n),
              integral_Ioc_eq_integral_Ioo (x := x - ε n) (y := x)] at h1
            exact h1.symm
          rw [hsplit_s, hzero, add_zero]
          have h_each : ∀ s ∈ Ioo a (x - ε n), (∫ t in Ioo a x, K (t, s)) =
              ((x - s) ^ (β - 1) - (ε n) ^ (β - 1)) • g s := fun s hs ↦ by
            have hsub : Ioo (s + ε n) x ⊆ Ioo a x :=
              Ioo_subset_Ioo_left (by linarith [hs.1, hε_pos n])
            have hcongr : (∫ t in Ioo a x, K (t, s)) =
                ∫ t in Ioo a x, (Ioo (s + ε n) x).indicator
                  (fun t ↦ ((β - 1) * (t - s) ^ (β - 2)) • g s) t :=
              setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
                rw [hK_slice_s s ⟨hs.1, hs.2.trans (by linarith [hε_pos n])⟩ t ht,
                  ite_eq_left hs.2]
            rw [hcongr, integral_indicator measurableSet_Ioo,
              Measure.restrict_restrict_of_subset hsub, integral_smul_const]
            congr 1
            have hsx_eps : ε n < x - s := by linarith [hs.2]
            have h0_notMem : (0 : ℝ) ∉ uIcc (ε n) (x - s) := fun h0 ↦ by
              rw [uIcc_of_le hsx_eps.le] at h0
              linarith [h0.1, hε_pos n]
            rw [← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le (by linarith [hs.2] : s + ε n ≤ x),
              intervalIntegral.integral_const_mul,
              intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (β - 2)) s,
              add_sub_cancel_left, integral_rpow (Or.inr ⟨by linarith, h0_notMem⟩),
              show β - 2 + 1 = β - 1 by ring]
            field_simp [show β - 1 ≠ 0 by linarith]
          have hint_sub : IntegrableOn (fun s ↦ ((x - s) ^ (β - 1)) • g s) (Ioo a (x - ε n)) := by
            have hc1 : ContinuousOn (fun s : ℝ ↦ (x - s) ^ (β - 1)) (Icc a (x - ε n)) :=
              ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
                fun s hs ↦ Or.inl (by linarith [hs.2, hε_pos n])
            have hc2 : ContinuousOn g (Icc a (x - ε n)) :=
              hg_cont.mono (Icc_subset_Icc_right (by linarith [hx.2, hε_pos n]))
            exact ((hc1.smul hc2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          have hint_const :
              IntegrableOn (fun s ↦ (ε n) ^ (β - 1) • g s) (Ioo a (x - ε n)) := by
            have hc2 : ContinuousOn g (Icc a (x - ε n)) :=
              hg_cont.mono (Icc_subset_Icc_right (by linarith [hx.2, hε_pos n]))
            exact (hc2.const_smul ((ε n) ^ (β - 1))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
          calc (∫ s in Ioo a (x - ε n), ∫ t in Ioo a x, K (t, s))
              = ∫ s in Ioo a (x - ε n), ((x - s) ^ (β - 1) - (ε n) ^ (β - 1)) • g s :=
                setIntegral_congr_fun measurableSet_Ioo h_each
            _ = ∫ s in Ioo a (x - ε n),
                  (((x - s) ^ (β - 1)) • g s - (ε n) ^ (β - 1) • g s) :=
                setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ sub_smul _ _ _
            _ = (∫ s in Ioo a (x - ε n), ((x - s) ^ (β - 1)) • g s) -
                  (ε n) ^ (β - 1) • ∫ s in Ioo a (x - ε n), g s := by
                rw [integral_sub hint_sub hint_const, integral_smul]
        have hF_part2 : IntegrableOn (fun t ↦ (ε n) ^ (β - 1) • g (t - ε n))
            (Ioo (a + ε n) x) ∧
            (∫ t in Ioo (a + ε n) x, (ε n) ^ (β - 1) • g (t - ε n)) =
            (ε n) ^ (β - 1) • ∫ s in Ioo a (x - ε n), g s := by
          have hc : ContinuousOn g (Icc a (x - ε n)) :=
            hg_cont.mono (Icc_subset_Icc_right (by linarith [hx.2, hε_pos n]))
          have hsub_c : ContinuousOn (fun t : ℝ ↦ t - ε n) (Icc (a + ε n) x) :=
            continuousOn_id.sub continuousOn_const
          have hc_comp : ContinuousOn (fun t ↦ g (t - ε n)) (Icc (a + ε n) x) :=
            hc.comp hsub_c fun t (ht : t ∈ Icc (a + ε n) x) ↦
              ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hint_comp : ContinuousOn (fun t ↦ (ε n) ^ (β - 1) • g (t - ε n))
              (Icc (a + ε n) x) :=
            hc_comp.const_smul ((ε n) ^ (β - 1))
          refine ⟨hint_comp.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩
          rw [integral_smul, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hax_eps.le,
            ← intervalIntegral.integral_of_le (by linarith [hε_lt n] : a ≤ x - ε n),
            intervalIntegral.integral_comp_sub_right g (ε n), add_sub_cancel_right]
        have hF_part1_int : IntegrableOn
            (fun t ↦ (β - 1) • ∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • g s)
            (Ioo (a + ε n) x) := by
          have h_base0 : IntegrableOn (fun t ↦ ∫ s in Ioo a x, K (t, s)) (Ioo a x) :=
            hK_int.integral_prod_left
          have h_base : IntegrableOn (fun t ↦ ∫ s in Ioo a x, K (t, s)) (Ioo (a + ε n) x) :=
            h_base0.mono_set hsub_t
          refine h_base.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
          have hsub : Ioo a (t - ε n) ⊆ Ioo a x :=
            Ioo_subset_Ioo_right (by linarith [ht.2, hε_pos n])
          have hcongr : ∫ s in Ioo a x, K (t, s) =
              ∫ s in Ioo a x, (Ioo a (t - ε n)).indicator
                (fun s ↦ ((β - 1) * (t - s) ^ (β - 2)) • g s) s :=
            setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
              rw [hK_slice_t t ⟨(by linarith [hε_pos n] : a < a + ε n).trans ht.1, ht.2⟩ s hs,
                ite_eq_left ht.1]
          dsimp only
          rw [hcongr, integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset hsub, ← integral_smul]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [smul_smul]
        have hF_aem : AEStronglyMeasurable (F n) (volume.restrict (Ioo a x)) := by
          have hG_aem : AEStronglyMeasurable G_fn (volume.restrict (Ioo (a + ε n) x)) :=
            (hF_part1_int.add hF_part2.1).aestronglyMeasurable
          have hInd : AEStronglyMeasurable ((Ioo (a + ε n) x).indicator G_fn)
              (volume.restrict (Ioo a x)) := by
            rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
              Measure.restrict_restrict_of_subset hsub_t]
            exact hG_aem
          exact hInd.congr
            (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (hF_ind_pt ht).symm)
        refine ⟨hF_aem, ?_⟩
        rw [setIntegral_congr_fun measurableSet_Ioo hF_ind_pt,
          integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub_t]
        change (∫ t in Ioo (a + ε n) x,
            ((β - 1) • ∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • g s) +
              (ε n) ^ (β - 1) • g (t - ε n)) = _
        rw [integral_add hF_part1_int hF_part2.1, hFub_lhs, hFub_rhs, hF_part2.2,
          sub_add_cancel]
      -- Step 2: Limit of RHS as n → ∞ is ∫ s in Ioo a x, (x - s)^(β - 1) • g s
      have hrhs_tend : Tendsto
          (fun n ↦ ∫ s in Ioo a (x - ε n), ((x - s) ^ (β - 1)) • g s)
          atTop (𝓝 (∫ s in Ioo a x, ((x - s) ^ (β - 1)) • g s)) := by
        have h_eq : ∀ n, (∫ s in Ioo a (x - ε n), ((x - s) ^ (β - 1)) • g s) =
            ∫ s in Ioo a x, (Ioo a (x - ε n)).indicator
              (fun s ↦ ((x - s) ^ (β - 1)) • g s) s := fun n ↦ by
          rw [integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (by linarith [hε_pos n]))]
        simp_rw [h_eq]
        have hdom_r : IntegrableOn (fun s : ℝ ↦ Mg * (x - s) ^ (β - 1)) (Ioo a x) := by
          have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume 0 (x - a) :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          have h1 : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ (β - 1)) volume a x := by
            simpa [sub_self] using (h0.comp_sub_left x).symm
          exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp h1).const_mul Mg
        refine tendsto_integral_of_dominated_convergence
          (fun s ↦ Mg * (x - s) ^ (β - 1)) ?_ hdom_r ?_ ?_
        · intro n
          refine (ContinuousOn.aestronglyMeasurable ?_
            measurableSet_Ioo).indicator measurableSet_Ioo
          have hc1 : ContinuousOn (fun s : ℝ ↦ (x - s) ^ (β - 1)) (Ioo a x) :=
            ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
              fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne'
          exact hc1.smul (hg_cont.mono fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hx.2⟩)
        · intro n
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          by_cases hmem : s ∈ Ioo a (x - ε n)
          · rw [indicator_of_mem hmem, norm_smul, Real.norm_eq_abs,
              abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), mul_comm]
            have hgs : ‖g s‖ ≤ Mg := by
              rw [← hgext_eq ⟨hs.1.le, hs.2.le⟩]; exact hgext_le s
            exact mul_le_mul_of_nonneg_right hgs (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
          · rw [indicator_of_notMem hmem, norm_zero]
            exact mul_nonneg hMg_nn (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hev : ∀ᶠ n in atTop, s ∈ Ioo a (x - ε n) := by
            have hlt : Tendsto (fun n ↦ x - ε n) atTop (𝓝 (x - 0)) :=
              tendsto_const_nhds.sub hε_tend
            rw [sub_zero] at hlt
            filter_upwards [hlt.eventually (Ioi_mem_nhds hs.2)] with n hn
            exact ⟨hs.1, hn⟩
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with n hn
          exact (indicator_of_mem hn (fun u ↦ ((x - u) ^ (β - 1)) • g u)).symm
      -- Step 3: Limit of LHS as n → ∞ is ∫ t in Ioo a x, Real.Gamma β • marchaudDeriv β a g t
      let M_F : ℝ := L * (x - a) ^ (β + σ - 1) * (2 + (1 - β) / (β + σ - 1))
      have hMF_nn : 0 ≤ M_F := by dsimp [M_F]; positivity
      have hlhs_tend : Tendsto (fun n ↦ ∫ t in Ioo a x, F n t) atTop
          (𝓝 (∫ t in Ioo a x, (Real.Gamma β) • marchaudDeriv β a g t)) := by
        have hμ_fin : IsFiniteMeasure (volume.restrict (Ioo a x)) := by
          rw [isFiniteMeasure_iff, Measure.restrict_apply_univ]; exact measure_Ioo_lt_top
        have hdom_F : Integrable (fun _ : ℝ ↦ M_F) (volume.restrict (Ioo a x)) := integrable_const _
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_F) ?_ hdom_F ?_ ?_
        · intro n
          exact (hF_prop n).1
        · intro n
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          by_cases hgt : a + ε n < t
          · have hta_pos : 0 < t - a := sub_pos.mpr ht.1
            have hta_le : t - a ≤ x - a := sub_le_sub_right ht.2.le a
            have hε_le : ε n ≤ x - a := (hε_lt n).le
            have hT1 : ‖(t - a) ^ (β - 1) • g t‖ ≤ L * (x - a) ^ (β + σ - 1) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hta_pos _)]
              calc (t - a) ^ (β - 1) * ‖g t‖
                  ≤ (t - a) ^ (β - 1) * (L * (t - a) ^ σ) :=
                    mul_le_mul_of_nonneg_left (hg_from_a t ⟨ht.1.le, ht.2.le⟩)
                      (Real.rpow_pos_of_pos hta_pos _).le
                _ = L * (t - a) ^ (β + σ - 1) := by
                    rw [mul_left_comm, ← Real.rpow_add hta_pos, show β - 1 + σ = β + σ - 1 by ring]
                _ ≤ L * (x - a) ^ (β + σ - 1) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow hta_pos.le hta_le hη_pos.le) hL_nn
            have hT3 : ‖(ε n) ^ (β - 1) • (g t - g (t - ε n))‖ ≤ L * (x - a) ^ (β + σ - 1) := by
              have hgt_diff : ‖g t - g (t - ε n)‖ ≤ L * (ε n) ^ σ := by
                have h := hg_hold t ⟨ht.1.le, ht.2.le.trans hx.2⟩ (t - ε n)
                  ⟨by linarith, by linarith [ht.2, hx.2, hε_pos n]⟩
                simpa [abs_of_pos (hε_pos n)] using h
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hε_pos n) _)]
              calc (ε n) ^ (β - 1) * ‖g t - g (t - ε n)‖
                  ≤ (ε n) ^ (β - 1) * (L * (ε n) ^ σ) :=
                    mul_le_mul_of_nonneg_left hgt_diff (Real.rpow_pos_of_pos (hε_pos n) _).le
                _ = L * (ε n) ^ (β + σ - 1) := by
                    rw [mul_left_comm, ← Real.rpow_add (hε_pos n),
                      show β - 1 + σ = β + σ - 1 by ring]
                _ ≤ L * (x - a) ^ (β + σ - 1) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow (hε_pos n).le hε_le hη_pos.le) hL_nn
            have hT2 : ‖(1 - β) • ∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • (g t - g s)‖ ≤
                L * (x - a) ^ (β + σ - 1) * ((1 - β) / (β + σ - 1)) := by
              have hpow_int : IntegrableOn (fun s : ℝ ↦ L * (t - s) ^ (β + σ - 2))
                  (Ioo a (t - ε n)) := by
                have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β + σ - 2)) volume 0 (t - a) :=
                  intervalIntegral.intervalIntegrable_rpow' (by linarith)
                have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (β + σ - 2)) volume a t := by
                  simpa [sub_self] using (h0.comp_sub_left t).symm
                exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp h1).mono_set
                  (Ioo_subset_Ioo_right (by linarith [hε_pos n])) |>.const_mul L
              have hnorm_i : ‖∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • (g t - g s)‖ ≤
                  ∫ s in Ioo a (t - ε n), L * (t - s) ^ (β + σ - 2) := by
                refine norm_integral_le_of_norm_le hpow_int ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                have hts : 0 < t - s := by linarith [hs.2, hε_pos n]
                have hgs : ‖g t - g s‖ ≤ L * (t - s) ^ σ := by
                  have h := hg_hold t ⟨ht.1.le, ht.2.le.trans hx.2⟩ s
                    ⟨hs.1.le, (by linarith [hs.2, hε_pos n] : s ≤ t).trans (ht.2.le.trans hx.2)⟩
                  rwa [abs_of_pos hts] at h
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hts _)]
                calc (t - s) ^ (β - 2) * ‖g t - g s‖
                    ≤ (t - s) ^ (β - 2) * (L * (t - s) ^ σ) :=
                      mul_le_mul_of_nonneg_left hgs (Real.rpow_pos_of_pos hts _).le
                  _ = L * (t - s) ^ (β + σ - 2) := by
                      rw [mul_left_comm, ← Real.rpow_add hts, show β - 2 + σ = β + σ - 2 by ring]
              have hmono_int : (∫ s in Ioo a (t - ε n), L * (t - s) ^ (β + σ - 2)) ≤
                  ∫ s in Ioo a t, L * (t - s) ^ (β + σ - 2) := by
                have hpow_full :
                    IntegrableOn (fun s : ℝ ↦ L * (t - s) ^ (β + σ - 2)) (Ioo a t) := by
                  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β + σ - 2)) volume 0 (t - a) :=
                    intervalIntegral.intervalIntegrable_rpow' (by linarith)
                  have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (β + σ - 2)) volume a t := by
                    simpa [sub_self] using (h0.comp_sub_left t).symm
                  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp h1).const_mul L
                have hsub_oo : Ioo a (t - ε n) ⊆ Ioo a t :=
                  Ioo_subset_Ioo_right (by linarith [hε_pos n])
                refine setIntegral_mono_set hpow_full ?_
                  (Eventually.of_forall fun _ hx ↦ hsub_oo hx)
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                exact mul_nonneg hL_nn (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
              have heval : ∫ s in Ioo a t, L * (t - s) ^ (β + σ - 2) =
                  L * ((t - a) ^ (β + σ - 1) / (β + σ - 1)) := by
                rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
                  intervalIntegral.integral_const_mul,
                  intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β + σ - 2)) t,
                  sub_self, integral_rpow (Or.inl (by linarith)),
                  show β + σ - 2 + 1 = β + σ - 1 by ring, Real.zero_rpow hη_pos.ne', sub_zero]
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hβ1)]
              calc (1 - β) * ‖∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • (g t - g s)‖
                  ≤ (1 - β) * (L * ((t - a) ^ (β + σ - 1) / (β + σ - 1))) :=
                    mul_le_mul_of_nonneg_left
                      (hnorm_i.trans (hmono_int.trans_eq heval)) (by linarith)
                _ ≤ (1 - β) * (L * ((x - a) ^ (β + σ - 1) / (β + σ - 1))) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
                    refine mul_le_mul_of_nonneg_left ?_ hL_nn
                    exact div_le_div_of_nonneg_right
                      (Real.rpow_le_rpow hta_pos.le hta_le hη_pos.le) hη_pos.le
                _ = _ := by ring
            dsimp [F]
            rw [ite_eq_left hgt]
            calc ‖(t - a) ^ (β - 1) • g t +
                    (1 - β) • (∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • (g t - g s)) -
                    (ε n) ^ (β - 1) • (g t - g (t - ε n))‖
                ≤ ‖(t - a) ^ (β - 1) • g t +
                    (1 - β) • (∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • (g t - g s))‖ +
                    ‖(ε n) ^ (β - 1) • (g t - g (t - ε n))‖ := norm_sub_le _ _
              _ ≤ (‖(t - a) ^ (β - 1) • g t‖ +
                    ‖(1 - β) • (∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • (g t - g s))‖) +
                    ‖(ε n) ^ (β - 1) • (g t - g (t - ε n))‖ :=
                  add_le_add (norm_add_le _ _) le_rfl
              _ ≤ (L * (x - a) ^ (β + σ - 1) +
                    L * (x - a) ^ (β + σ - 1) * ((1 - β) / (β + σ - 1))) +
                    L * (x - a) ^ (β + σ - 1) :=
                  add_le_add (add_le_add hT1 hT2) hT3
              _ = M_F := by dsimp [M_F]; ring
          · dsimp [F]; rw [ite_eq_right hgt, norm_zero]; exact hMF_nn
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hgt_ev : ∀ᶠ n in atTop, a + ε n < t := by
            have hlt : Tendsto (fun n ↦ a + ε n) atTop (𝓝 (a + 0)) :=
              tendsto_const_nhds.add hε_tend
            rw [add_zero] at hlt
            exact hlt.eventually (Iio_mem_nhds ht.1)
          have hrem_tend : Tendsto (fun n ↦ (ε n) ^ (β - 1) • (g t - g (t - ε n)))
              atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero' (g := fun n ↦ L * (ε n) ^ (β + σ - 1))
              (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
            · filter_upwards [hgt_ev] with n hn
              have hmem : t - ε n ∈ Icc a b :=
                ⟨by linarith, by linarith [ht.2, hx.2, hε_pos n]⟩
              have hgt_diff : ‖g t - g (t - ε n)‖ ≤ L * (ε n) ^ σ := by
                have h := hg_hold t ⟨ht.1.le, ht.2.le.trans hx.2⟩ (t - ε n) hmem
                simpa [abs_of_pos (hε_pos n)] using h
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hε_pos n) _)]
              calc (ε n) ^ (β - 1) * ‖g t - g (t - ε n)‖
                  ≤ (ε n) ^ (β - 1) * (L * (ε n) ^ σ) :=
                    mul_le_mul_of_nonneg_left hgt_diff
                      (Real.rpow_pos_of_pos (hε_pos n) _).le
                _ = L * (ε n) ^ (β + σ - 1) := by
                    rw [mul_left_comm, ← Real.rpow_add (hε_pos n),
                      show β - 1 + σ = β + σ - 1 by ring]
            · have hrp_tend : Tendsto (fun n ↦ L * (ε n) ^ (β + σ - 1))
                  atTop (𝓝 (L * (0 : ℝ) ^ (β + σ - 1))) :=
                tendsto_const_nhds.mul
                  ((Real.continuousAt_rpow_const 0 (β + σ - 1) (Or.inr hη_pos.le)).tendsto.comp
                    hε_tend)
              simpa [Real.zero_rpow hη_pos.ne'] using hrp_tend
          have hint_t :=
            integrableOn_marchaud_tail hβσ hg_cont hg_hold ⟨ht.1, ht.2.le.trans hx.2⟩
          have htail_tend : Tendsto
              (fun n ↦ ∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • (g t - g s)) atTop
              (𝓝 (∫ s in Ioo a t, ((t - s) ^ (β - 2)) • (g t - g s))) := by
            have h_eq : ∀ n, (∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • (g t - g s)) =
                ∫ s in Ioo a t, (Ioo a (t - ε n)).indicator
                  (fun s ↦ ((t - s) ^ (β - 2)) • (g t - g s)) s := fun n ↦ by
              rw [integral_indicator measurableSet_Ioo,
                Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (by linarith [hε_pos n]))]
            simp_rw [h_eq]
            refine tendsto_integral_of_dominated_convergence
              (fun s ↦ ‖((t - s) ^ (β - 2)) • (g t - g s)‖) ?_ hint_t.norm ?_ ?_
            · intro n
              exact (hint_t.1).indicator measurableSet_Ioo
            · intro n
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              by_cases hmem : s ∈ Ioo a (t - ε n)
              · rw [indicator_of_mem hmem]
              · rw [indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _
            · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              have hev : ∀ᶠ n in atTop, s ∈ Ioo a (t - ε n) := by
                have hlt : Tendsto (fun n ↦ t - ε n) atTop (𝓝 (t - 0)) :=
                  tendsto_const_nhds.sub hε_tend
                rw [sub_zero] at hlt
                filter_upwards [hlt.eventually (Ioi_mem_nhds hs.2)] with n hn
                exact ⟨hs.1, hn⟩
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [hev] with n hn
              exact (indicator_of_mem hn (fun u ↦ ((t - u) ^ (β - 2)) • (g t - g u))).symm
          have hsum_tend : Tendsto (fun n ↦
              (t - a) ^ (β - 1) • g t +
                (1 - β) • (∫ s in Ioo a (t - ε n), ((t - s) ^ (β - 2)) • (g t - g s)) -
                (ε n) ^ (β - 1) • (g t - g (t - ε n))) atTop
              (𝓝 ((Real.Gamma β) • marchaudDeriv β a g t)) := by
            rw [marchaudDeriv_apply_of_gt ht.1, smul_inv_smul₀ hG.ne']
            simpa only [sub_zero] using
              ((tendsto_const_nhds.add (tendsto_const_nhds.smul htail_tend)).sub hrem_tend)
          refine hsum_tend.congr' ?_
          filter_upwards [hgt_ev] with n hn
          dsimp [F]; rw [ite_eq_left hn]
      have heq_scaled : (∫ t in Ioo a x, (Real.Gamma β) • marchaudDeriv β a g t) =
          ∫ s in Ioo a x, ((x - s) ^ (β - 1)) • g s :=
        tendsto_nhds_unique (hlhs_tend.congr fun n ↦ (hF_prop n).2) hrhs_tend
      rw [integral_smul] at heq_scaled
      have hdiv := congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ (Real.Gamma β)⁻¹ • v) heq_scaled
      rw [inv_smul_smul₀ hG.ne', ← integral_smul] at hdiv
      rw [intervalIntegral.integral_of_le hax.le, integral_Ioc_eq_integral_Ioo, hdiv,
        rlIntegral_def, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_smul, div_eq_inv_mul]
  refine ⟨hint_eq, fun x hx ↦ ?_⟩
  let mExt : ℝ → EuclideanSpace ℝ (Fin M) :=
    fun t ↦ marchaudDeriv β a g (Set.projIcc a b hab.le t)
  have hmExt_cont : Continuous mExt :=
    hm_cont.domRestrict.comp continuous_projIcc
  have hmExt_eq : EqOn mExt (marchaudDeriv β a g) (Icc a b) := fun t ht ↦ by
    dsimp [mExt]
    rw [Set.projIcc_of_mem hab.le ht]
  have hmExt_int_eq : ∀ y ∈ Icc a b,
      (∫ t in a..y, mExt t) = rlIntegral β a g y := fun y hy ↦ by
    have hcongr : (∫ t in a..y, mExt t) = ∫ t in a..y, marchaudDeriv β a g t := by
      refine intervalIntegral.integral_congr fun t ht ↦ hmExt_eq ?_
      rw [Set.uIcc_of_le hy.1] at ht
      exact ⟨ht.1, ht.2.trans hy.2⟩
    exact hcongr.trans (hint_eq y hy)
  have hderiv_ext : HasDerivAt (fun y ↦ ∫ t in a..y, mExt t) (mExt x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hmExt_cont.intervalIntegrable a x)
      (hmExt_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hmExt_cont.continuousAt
  have hderiv_within : HasDerivWithinAt (fun y ↦ ∫ t in a..y, mExt t)
      (marchaudDeriv β a g x) (Icc a b) x := by
    rw [← hmExt_eq hx]
    exact hderiv_ext.hasDerivWithinAt
  exact hderiv_within.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun y hy ↦ (hmExt_int_eq y hy).symm)
    (hmExt_int_eq x hx).symm

end Papers.arxiv_2205_00892

