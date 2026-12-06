module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Arun, Phoolan Prasad, "System of
   kinematical conservation laws (KCL) a review article", arXiv:2203.06857,
   https://arxiv.org/abs/2203.06857. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.ShockEntropy
public import Papers.arxiv_2203_06857.ScalarBalanceAndShocks

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Entropy Well-Posedness and Lax Shock Admissibility for 1D Scalar Conservation Laws

Formalizes Theorem 3.4 and piecewise-$C^1$ Lax shock admissibility from Section 3 of K. R. Arun
and Phoolan Prasad, *System of Kinematical Conservation Laws (KCL): A Review Article*
(`arXiv:2203.06857v1`), under standard Lean axioms:

1. Intrinsic generalized Kružkov entropy formulation for $\partial_t H(u) + \partial_x F(u) = 0$
   with non-vanishing $\dot{H}(u) \ne 0$ (`SatisfiesGenKruzkovEntropyOn`,
   `IsGenKruzkovEntropySolution`).
2. Global existence and time-slice $L^1_{\mathrm{loc}}$ / a.e. uniqueness for $L^\infty$ initial
   data (`scalarConservation_ivp_exists_unique`, Theorem 3.4).
3. Unconditional derivation of the Rankine–Hugoniot jump relation (3.5) and Lax shock entropy
   inequality (3.4) $a(u_r) < \dot{X}(t) < a(u_\ell)$ across piecewise-$C^1$ discontinuity curves
   (`isScalarShockAt_of_satisfiesGenKruzkovEntropyOn_piecewiseC1`,
   `isScalarShockAt_of_isGenKruzkovEntropySolution_piecewiseC1`).

## Main declarations

- `SatisfiesGenKruzkovEntropyOn`, `IsGenKruzkovEntropySolution`
- `scalarConservation_ivp_exists_unique`
- `isScalarShockAt_of_satisfiesGenKruzkovEntropyOn_piecewiseC1`
- `isScalarShockAt_of_isGenKruzkovEntropySolution_piecewiseC1`

## Source correspondence

- `KCL_review_article.tex` (`arXiv:2203.06857v1`), Section 3:
  - Theorem 3.4: `SatisfiesGenKruzkovEntropyOn`, `IsGenKruzkovEntropySolution`,
    `scalarConservation_ivp_exists_unique`.
  - Eqs. (3.4)–(3.5), piecewise-$C^1$ Lax shock admissibility:
    `isScalarShockAt_of_satisfiesGenKruzkovEntropyOn_piecewiseC1`,
    `isScalarShockAt_of_isGenKruzkovEntropySolution_piecewiseC1`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff ENNReal Interval
open MeasureTheory Set Filter

namespace Papers.arxiv_2203_06857

section ScalarConservationLaws

/-- Intrinsic generalized Kružkov entropy inequality on $D \subseteq \mathbb{R} \times
\mathbb{R}$ for the scalar conservation law $\partial_t H(u) + \partial_x F(u) = 0$: for every
constant $k \in \mathbb{R}$ and every non-negative test function $\varphi \in C_c^\infty(D)$,
\[
  \iint_D \Bigl(|H(u) - H(k)| \, \partial_t \varphi +
    \mathrm{sgn}(H(u) - H(k)) (F(u) - F(k)) \, \partial_x \varphi\Bigr)\,dt\,dx \ge 0.
\]
Note the sign invariance: replacing $(H, F)$ by $(-H, -F)$ preserves $|H(u) - H(k)|$ and
simultaneously negates both $\mathrm{sgn}(H(u) - H(k))$ and $F(u) - F(k)$, so the inequality
holds verbatim regardless of the sign of $\dot{H}$. -/
@[expose]
def SatisfiesGenKruzkovEntropyOn (D : Set (ℝ × ℝ)) (H F : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) : Prop :=
  LocallyIntegrableOn (H ∘ u) D volume ∧
    LocallyIntegrableOn (F ∘ u) D volume ∧
    ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ), IsNonnegSmoothCompactTestOn D φ →
      0 ≤ ∫ p in D,
        (|H (u p) - H k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
          Real.sign (H (u p) - H k) * (F (u p) - F k) *
            deriv (fun x ↦ φ (p.1, x)) p.2)

lemma satisfiesGenKruzkovEntropyOn_def (D : Set (ℝ × ℝ)) (H F : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    SatisfiesGenKruzkovEntropyOn D H F u =
      (LocallyIntegrableOn (H ∘ u) D volume ∧
        LocallyIntegrableOn (F ∘ u) D volume ∧
        ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ), IsNonnegSmoothCompactTestOn D φ →
          0 ≤ ∫ p in D,
            (|H (u p) - H k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Real.sign (H (u p) - H k) * (F (u p) - F k) *
                deriv (fun x ↦ φ (p.1, x)) p.2)) := rfl

@[simp, grind =]
lemma satisfiesGenKruzkovEntropyOn_iff {D : Set (ℝ × ℝ)} {H F : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} :
    SatisfiesGenKruzkovEntropyOn D H F u ↔
      LocallyIntegrableOn (H ∘ u) D volume ∧
        LocallyIntegrableOn (F ∘ u) D volume ∧
        ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ), IsNonnegSmoothCompactTestOn D φ →
          0 ≤ ∫ p in D,
            (|H (u p) - H k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Real.sign (H (u p) - H k) * (F (u p) - F k) *
                deriv (fun x ↦ φ (p.1, x)) p.2) := Iff.rfl

/-- Cauchy-problem entropy solution predicate on $[0, \infty) \times \mathbb{R}$ for the scalar
conservation law $\partial_t H(u) + \partial_x F(u) = 0$ with initial datum $u_0$, $L^\infty$
space-time membership, $C([0, \infty); L^1_{\mathrm{loc}}(\mathbb{R}))$ trace continuity of the
conserved density $H(u)$, and generalized Kružkov entropy admissibility. -/
@[expose]
def IsGenKruzkovEntropySolution (H F : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) ∧
    (∀ t ≥ 0, LocallyIntegrable (fun x ↦ H (u t x)) volume) ∧
    (fun x ↦ H (u 0 x)) =ᵐ[volume] (fun x ↦ H (u₀ x)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Tendsto (fun t ↦ eLpNorm (fun x ↦ H (u t x) - H (u t₀ x)) 1 (volume.restrict K))
        (nhdsWithin t₀ (Ici 0)) (nhds 0)) ∧
    SatisfiesGenKruzkovEntropyOn (Ioi (0 : ℝ) ×ˢ univ) H F (Function.uncurry u)

lemma isGenKruzkovEntropySolution_def (H F : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsGenKruzkovEntropySolution H F u₀ u =
      (MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) ∧
        (∀ t ≥ 0, LocallyIntegrable (fun x ↦ H (u t x)) volume) ∧
        (fun x ↦ H (u 0 x)) =ᵐ[volume] (fun x ↦ H (u₀ x)) ∧
        (∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
          Tendsto (fun t ↦ eLpNorm (fun x ↦ H (u t x) - H (u t₀ x)) 1 (volume.restrict K))
            (nhdsWithin t₀ (Ici 0)) (nhds 0)) ∧
        SatisfiesGenKruzkovEntropyOn (Ioi (0 : ℝ) ×ˢ univ) H F (Function.uncurry u)) := rfl

@[simp, grind =]
lemma isGenKruzkovEntropySolution_iff {H F : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsGenKruzkovEntropySolution H F u₀ u ↔
      MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) ∧
        (∀ t ≥ 0, LocallyIntegrable (fun x ↦ H (u t x)) volume) ∧
        (fun x ↦ H (u 0 x)) =ᵐ[volume] (fun x ↦ H (u₀ x)) ∧
        (∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
          Tendsto (fun t ↦ eLpNorm (fun x ↦ H (u t x) - H (u t₀ x)) 1 (volume.restrict K))
            (nhdsWithin t₀ (Ici 0)) (nhds 0)) ∧
        SatisfiesGenKruzkovEntropyOn (Ioi (0 : ℝ) ×ˢ univ) H F (Function.uncurry u) := Iff.rfl

private lemma deriv_pos_or_neg_of_ne_zero {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hH' : ∀ u : ℝ, deriv H u ≠ 0) :
    (∀ u : ℝ, 0 < deriv H u) ∨ (∀ u : ℝ, deriv H u < 0) := by
  have hcont : Continuous (deriv H) := hH.continuous_deriv le_rfl
  rcases lt_or_gt_of_ne (hH' 0) with hneg | hpos
  · right
    intro u
    by_contra hu
    push Not at hu
    rcases eq_or_lt_of_le hu with hu0 | hu_pos
    · exact hH' u hu0.symm
    · obtain ⟨c, hc⟩ := intermediate_value_univ (0 : ℝ) u hcont
        (⟨hneg.le, hu_pos.le⟩ : (0 : ℝ) ∈ Icc (deriv H 0) (deriv H u))
      exact hH' c hc
  · left
    intro u
    by_contra hu
    push Not at hu
    rcases eq_or_lt_of_le hu with hu0 | hu_neg
    · exact hH' u hu0
    · obtain ⟨c, hc⟩ := intermediate_value_univ u (0 : ℝ) hcont
        (⟨hu_neg.le, hpos.le⟩ : (0 : ℝ) ∈ Icc (deriv H u) (deriv H 0))
      exact hH' c hc

private noncomputable def bumpCutoffReal (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : ℝ) :=
  ⟨R, R + 1, hR, by linarith⟩

private lemma exists_c1_pos_bijection_extension {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hHpos : ∀ u : ℝ, 0 < deriv H u) (B : ℝ) (hB : 0 ≤ B) :
    ∃ Ht : ℝ → ℝ, ContDiff ℝ 1 Ht ∧ (∀ x, 0 < deriv Ht x) ∧
      StrictMono Ht ∧ Function.Surjective Ht ∧ EqOn Ht H (Icc (-B) B) := by
  let R := B + 1
  have hR : 0 < R := by linarith
  let b : ContDiffBump (0 : ℝ) := bumpCutoffReal R hR
  let χ : ℝ → ℝ := b
  have hχ_cd : ContDiff ℝ 1 χ := b.contDiff.of_le (by norm_cast)
  have hχ_one : ∀ x ∈ Icc (-R) R, χ x = 1 := fun x hx ↦
    b.one_of_mem_closedBall (by
      simpa [b, bumpCutoffReal, Metric.mem_closedBall, Real.dist_eq, abs_le] using hx)
  have hχ_zero : ∀ x, R + 1 ≤ |x| → χ x = 0 := fun x hx ↦
    b.zero_of_le_dist (by simpa [b, bumpCutoffReal, Real.dist_eq] using hx)
  let g : ℝ → ℝ := fun s ↦ χ s * deriv H s + (1 - χ s)
  have hg_cd : Continuous g :=
    (hχ_cd.continuous.mul (hH.continuous_deriv le_rfl)).add (continuous_const.sub hχ_cd.continuous)
  have hg_pos : ∀ s, 0 < g s := fun s ↦ by
    have h1 : 0 ≤ χ s := b.nonneg
    have h2 : 0 ≤ 1 - χ s := sub_nonneg.mpr b.le_one
    by_cases h0 : χ s = 0
    · simp [g, h0]
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne h1 (Ne.symm h0)) (hHpos s)) h2
  have hg_one : ∀ s, R + 1 ≤ |s| → g s = 1 := fun s hs ↦ by
    have hz : χ s = 0 := hχ_zero s hs
    simp only [g, hz, zero_mul, sub_zero, zero_add]
  have hg_int : ∀ x, IntervalIntegrable g volume 0 x := fun x ↦ hg_cd.intervalIntegrable 0 x
  let Ht : ℝ → ℝ := fun x ↦ H 0 + ∫ s in (0 : ℝ)..x, g s
  have hd_Ht : ∀ x, HasDerivAt Ht (g x) x := fun x ↦ by
    have hi := intervalIntegral.integral_hasDerivAt_right (hg_int x)
      (hg_cd.stronglyMeasurableAtFilter volume (nhds x)) hg_cd.continuousAt
    simpa [Ht] using hi.const_add (H 0)
  have hderiv_Ht : ∀ x, deriv Ht x = g x := fun x ↦ (hd_Ht x).deriv
  have hHt_cd : ContDiff ℝ 1 Ht := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hd_Ht x).differentiableAt, by
      have heq : deriv Ht = g := funext hderiv_Ht
      rw [heq]; exact hg_cd⟩
  have hHt_pos : ∀ x, 0 < deriv Ht x := fun x ↦ by rw [hderiv_Ht]; exact hg_pos x
  have hHt_strict : StrictMono Ht := strictMono_of_hasDerivAt_pos hd_Ht hg_pos
  have hHt_surj : Function.Surjective Ht := by
    let c₀ := H 0 + ∫ s in (0 : ℝ)..(R + 1), g s
    let c₁ := H 0 + ∫ s in (0 : ℝ)..(-(R + 1)), g s
    have htop : ∀ x ≥ R + 1, Ht x = c₀ + (x - (R + 1)) := fun x hx ↦ by
      have hsub : ∫ s in (R + 1)..x, g s = ∫ _ in (R + 1)..x, (1 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hx] at hs
          exact hg_one s ((le_abs_self s).trans' (by linarith [hs.1]))
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hg_int (R + 1))
        (hg_cd.intervalIntegrable (R + 1) x)
      simp only [Ht, c₀]
      rw [← hadd, hsub, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    have hbot : ∀ x ≤ -(R + 1), Ht x = c₁ + (x + (R + 1)) := fun x hx ↦ by
      have hsub : ∫ s in (-(R + 1))..x, g s = ∫ _ in (-(R + 1))..x, (1 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_ge hx] at hs
          exact hg_one s (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2])
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hg_int (-(R + 1)))
        (hg_cd.intervalIntegrable (-(R + 1)) x)
      simp only [Ht, c₁]
      rw [← hadd, hsub, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    intro y
    let M := max (max (R + 1) (y - c₀ + (R + 1))) (-(y - c₁ - (R + 1)))
    have hM_ge : R + 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hm_le : -M ≤ -(R + 1) := neg_le_neg hM_ge
    have hy_upper : y ≤ Ht M := by
      rw [htop M hM_ge]
      have h1 : y - c₀ + (R + 1) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have hy_lower : Ht (-M) ≤ y := by
      rw [hbot (-M) hm_le]
      have h1 : -(y - c₁ - (R + 1)) ≤ M := le_max_right _ _
      linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M)
      hHt_cd.continuous.continuousOn ⟨hy_lower, hy_upper⟩
    exact ⟨x, hx⟩
  have hHt_eq : EqOn Ht H (Icc (-B) B) := fun x hx ↦ by
    have hx_sub : [[(0 : ℝ), x]] ⊆ Icc (-R) R :=
      uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hg_H : ∫ s in (0 : ℝ)..x, g s = ∫ s in (0 : ℝ)..x, deriv H s :=
      intervalIntegral.integral_congr fun s hs ↦ by simp [g, hχ_one s (hx_sub hs)]
    have hftc : ∫ s in (0 : ℝ)..x, deriv H s = H x - H 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hH.differentiable one_ne_zero s).hasDerivAt)
        ((hH.continuous_deriv le_rfl).intervalIntegrable 0 x)
    dsimp only [Ht]
    rw [hg_H, hftc]
    ring
  exact ⟨Ht, hHt_cd, hHt_pos, hHt_strict, hHt_surj, hHt_eq⟩

private lemma measurable_real_sign_scalar : Measurable Real.sign := by
  have hsign_eq : Real.sign = fun r : ℝ ↦
      if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := funext fun r ↦ by
    rcases lt_trichotomy r 0 with h | rfl | h
    · simp [Real.sign_of_neg h, h]
    · simp
    · simp [Real.sign_of_pos h, h, not_lt.mpr h.le]
  exact hsign_eq ▸ Measurable.ite measurableSet_Iio
    measurable_const (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma abs_real_sign_le_one_scalar (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases lt_trichotomy r 0 with h | h | h <;>
    simp [*, Real.sign_of_neg, Real.sign_of_pos]

private lemma locallyIntegrableOn_sign_mul_sub_scalar {D : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}
    (hu : LocallyIntegrableOn u D volume) (hv : LocallyIntegrableOn v D volume) (k c : ℝ) :
    LocallyIntegrableOn (fun p ↦ Real.sign (u p - k) * (v p - c)) D volume := by
  intro p hp
  obtain ⟨U, hU, hiF⟩ := (hv.sub (locallyIntegrableOn_const c)) p hp
  obtain ⟨V, hV, hiH⟩ := (hu.sub (locallyIntegrableOn_const k)) p hp
  have hasm : AEStronglyMeasurable (fun q ↦ Real.sign (u q - k)) (volume.restrict (U ∩ V)) :=
    (measurable_real_sign_scalar.comp_aemeasurable
      (hiH.mono_set Set.inter_subset_right).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine ⟨U ∩ V, Filter.inter_mem hU hV, Integrable.mono (hiF.mono_set Set.inter_subset_left)
    (hasm.mul (hiF.mono_set Set.inter_subset_left).aestronglyMeasurable)
    (Eventually.of_forall fun q ↦ ?_)⟩
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_real_sign_le_one_scalar _)

private lemma satisfiesGenKruzkovEntropyOn_neg {D : Set (ℝ × ℝ)} {H F : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} :
    SatisfiesGenKruzkovEntropyOn D (-H) (-F) u ↔ SatisfiesGenKruzkovEntropyOn D H F u := by
  have hloc : ∀ (g : ℝ → ℝ),
      LocallyIntegrableOn ((-g) ∘ u) D volume ↔ LocallyIntegrableOn (g ∘ u) D volume :=
    fun g ↦ ⟨fun h ↦ by
      have hn : LocallyIntegrableOn (-(fun x ↦ (-g) (u x))) D volume := h.neg
      exact hn.congr (Eventually.of_forall fun x ↦ by simp),
      fun h ↦ by
        have hn : LocallyIntegrableOn (-(fun x ↦ g (u x))) D volume := h.neg
        exact hn.congr (Eventually.of_forall fun x ↦ by simp)⟩
  have heq : ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      |(-H) (u p) - (-H) k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
        Real.sign ((-H) (u p) - (-H) k) * ((-F) (u p) - (-F) k) *
          deriv (fun x ↦ φ (p.1, x)) p.2 =
      |H (u p) - H k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
        Real.sign (H (u p) - H k) * (F (u p) - F k) *
          deriv (fun x ↦ φ (p.1, x)) p.2 := fun k φ p ↦ by
    simp only [Pi.neg_apply]
    rw [show -H (u p) - -H k = -(H (u p) - H k) by ring, abs_neg, Real.sign_neg,
      show -F (u p) - -F k = -(F (u p) - F k) by ring]
    ring
  simp only [satisfiesGenKruzkovEntropyOn_iff, hloc, heq]

private lemma isGenKruzkovEntropySolution_neg {H F u₀ u} :
    IsGenKruzkovEntropySolution (-H) (-F) u₀ u ↔ IsGenKruzkovEntropySolution H F u₀ u := by
  have hloc : ∀ t : ℝ,
      LocallyIntegrable (fun x ↦ (-H) (u t x)) volume ↔
        LocallyIntegrable (fun x ↦ H (u t x)) volume :=
    fun t ↦ ⟨fun h ↦ by
      have hn : LocallyIntegrable (-(fun x ↦ (-H) (u t x))) volume := h.neg
      exact hn.congr (Eventually.of_forall fun x ↦ by simp),
      fun h ↦ by
        have hn : LocallyIntegrable (-(fun x ↦ H (u t x))) volume := h.neg
        exact hn.congr (Eventually.of_forall fun x ↦ by simp)⟩
  have hinit : ((fun x ↦ (-H) (u 0 x)) =ᵐ[volume] (fun x ↦ (-H) (u₀ x))) ↔
      ((fun x ↦ H (u 0 x)) =ᵐ[volume] (fun x ↦ H (u₀ x))) := by
    constructor <;> intro h <;> filter_upwards [h] with x hx
    · exact neg_inj.mp hx
    · exact congrArg Neg.neg hx
  have hcont : ∀ (K : Set ℝ) (t t₀ : ℝ),
      eLpNorm (fun x ↦ (-H) (u t x) - (-H) (u t₀ x)) 1 (volume.restrict K) =
        eLpNorm (fun x ↦ H (u t x) - H (u t₀ x)) 1 (volume.restrict K) := fun K t t₀ ↦ by
    have hfun : (fun x ↦ (-H) (u t x) - (-H) (u t₀ x)) =
        -(fun x ↦ H (u t x) - H (u t₀ x)) := funext fun x ↦ by
      simp only [Pi.neg_apply]; ring
    rw [hfun, eLpNorm_neg]
  simp only [isGenKruzkovEntropySolution_iff, hloc, hinit, hcont,
    satisfiesGenKruzkovEntropyOn_neg]

private lemma kruzkov_const_test_integral_eq_zero
    {φ : ℝ × ℝ → ℝ} (hφ : IsSmoothCompactTestOn (Ioi (0 : ℝ) ×ˢ univ) φ) (c₁ c₂ : ℝ) :
    ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      (c₁ * deriv (fun t ↦ φ (t, p.2)) p.1 + c₂ * deriv (fun x ↦ φ (p.1, x)) p.2) = 0 := by
  have hi1 : IntegrableOn (fun p : ℝ × ℝ ↦ c₁ * deriv (fun t ↦ φ (t, p.2)) p.1)
      (Ioi (0 : ℝ) ×ˢ univ) volume :=
    ((integrable_deriv_t_smoothCompactTest hφ).const_mul c₁).integrableOn
  have hi2 : IntegrableOn (fun p : ℝ × ℝ ↦ c₂ * deriv (fun x ↦ φ (p.1, x)) p.2)
      (Ioi (0 : ℝ) ×ˢ univ) volume :=
    ((integrable_deriv_x_smoothCompactTest hφ).const_mul c₂).integrableOn
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_deriv_t_smoothCompactTest_eq_zero hφ,
    integral_deriv_x_smoothCompactTest_eq_zero hφ, mul_zero, mul_zero, add_zero]

private lemma kruzkov_integrand_eq_below {F : ℝ → ℝ} {v a k dt dx : ℝ}
    (hk : k ≤ a) (hv : a ≤ v) :
    |v - k| * dt + Real.sign (v - k) * (F v - F k) * dx =
      (|v - a| * dt + Real.sign (v - a) * (F v - F a) * dx) +
        ((a - k) * dt + (F a - F k) * dx) := by
  rcases eq_or_lt_of_le hv with rfl | hlt
  · rcases eq_or_lt_of_le hk with rfl | hklt
    · simp
    · rw [abs_of_pos (sub_pos.mpr hklt), Real.sign_of_pos (sub_pos.mpr hklt), sub_self,
        abs_zero, Real.sign_zero, zero_mul, zero_mul, zero_add, zero_mul, zero_add, one_mul]
  · have hva : 0 < v - a := sub_pos.mpr hlt
    have hvk : 0 < v - k := sub_pos.mpr (lt_of_le_of_lt hk hlt)
    rw [abs_of_pos hvk, abs_of_pos hva, Real.sign_of_pos hvk, Real.sign_of_pos hva]
    ring

private lemma kruzkov_integrand_eq_above {F : ℝ → ℝ} {v b k dt dx : ℝ}
    (hk : b ≤ k) (hv : v ≤ b) :
    |v - k| * dt + Real.sign (v - k) * (F v - F k) * dx =
      (|v - b| * dt + Real.sign (v - b) * (F v - F b) * dx) +
        ((k - b) * dt + (F k - F b) * dx) := by
  rcases eq_or_lt_of_le hv with rfl | hlt
  · rcases eq_or_lt_of_le hk with rfl | hklt
    · simp
    · rw [abs_of_neg (sub_neg.mpr hklt), Real.sign_of_neg (sub_neg.mpr hklt), sub_self,
        abs_zero, Real.sign_zero, zero_mul, zero_mul, zero_add, zero_mul, zero_add]
      ring
  · have hvb : v - b < 0 := sub_neg.mpr hlt
    have hvk : v - k < 0 := sub_neg.mpr (lt_of_lt_of_le hlt hk)
    rw [abs_of_neg hvk, abs_of_neg hvb, Real.sign_of_neg hvk, Real.sign_of_neg hvb]
    ring

private lemma deriv_t_x_smoothCompactTest_zero_of_notMem {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hφ : IsSmoothCompactTestOn D φ) {p : ℝ × ℝ} (hnp : p ∉ tsupport φ) :
    deriv (fun t ↦ φ (t, p.2)) p.1 = 0 ∧ deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
  have h1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have h0 : φ =ᶠ[nhds p] 0 := eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnp)
    fun _ hq ↦ Classical.byContradiction fun hne ↦ hq (subset_tsupport φ hne)
  have hfd : fderiv ℝ φ p = 0 := by simpa using h0.fderiv_eq
  have ht : deriv (fun t ↦ φ (t, p.2)) p.1 = fderiv ℝ φ p (1, 0) :=
    ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hx : deriv (fun x ↦ φ (p.1, x)) p.2 = fderiv ℝ φ p (0, 1) :=
    ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  exact ⟨by rw [ht, hfd]; simp, by rw [hx, hfd]; simp⟩

private lemma kruzkov_integrand_integrableOn {D : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ} (hφ : IsSmoothCompactTestOn D φ)
    (hu : LocallyIntegrableOn u D volume) (hv : LocallyIntegrableOn v D volume) (k c : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      |u p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
        Real.sign (u p - k) * (v p - c) * deriv (fun x ↦ φ (p.1, x)) p.2) D volume := by
  let S := tsupport φ
  have hKS : IsCompact S := hφ.hasCompactSupport.isCompact
  have hSD : S ⊆ D := hφ.tsupport_subset
  have h1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hd_t_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) := by
    have hfn : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) =
        fun p ↦ fderiv ℝ φ p (1, 0) := funext fun p ↦
      ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    rw [hfn]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (h1.continuous_fderiv one_ne_zero)
  have hd_x_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) := by
    have hfn : (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) =
        fun p ↦ fderiv ℝ φ p (0, 1) := funext fun p ↦
      ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    rw [hfn]
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp (h1.continuous_fderiv one_ne_zero)
  have h_abs_int : IntegrableOn (fun p : ℝ × ℝ ↦ |u p - k|) S volume :=
    ((hu.sub (locallyIntegrableOn_const k)).norm.mono_set hSD).integrableOn_isCompact hKS
  have h_sign_int : IntegrableOn (fun p : ℝ × ℝ ↦ Real.sign (u p - k) * (v p - c)) S volume :=
    ((locallyIntegrableOn_sign_mul_sub_scalar hu hv k c).mono_set hSD).integrableOn_isCompact hKS
  have h_prod_S : IntegrableOn (fun p : ℝ × ℝ ↦
      |u p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
        Real.sign (u p - k) * (v p - c) * deriv (fun x ↦ φ (p.1, x)) p.2) S volume :=
    (h_abs_int.mul_continuousOn hd_t_cont.continuousOn hKS).add
      (h_sign_int.mul_continuousOn hd_x_cont.continuousOn hKS)
  have h_supp : Function.support (fun p : ℝ × ℝ ↦
      |u p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
        Real.sign (u p - k) * (v p - c) * deriv (fun x ↦ φ (p.1, x)) p.2) ⊆ S := by
    intro p hp
    by_contra hnp
    obtain ⟨hdt0, hdx0⟩ := deriv_t_x_smoothCompactTest_zero_of_notMem hφ hnp
    exact hp (by simp [hdt0, hdx0])
  exact ((integrableOn_iff_integrable_of_support_subset h_supp).mp h_prod_S).integrableOn

private lemma satisfiesGenKruzkovEntropyOn_to_euclid1
    {H F : ℝ → ℝ} (_hH : ContDiff ℝ 1 H) (_hF : ContDiff ℝ 1 F)
    (hHpos : ∀ u : ℝ, 0 < deriv H u) {B : ℝ} (_hB : 0 ≤ B)
    {Ht : ℝ → ℝ} (hHt_strict : StrictMono Ht) (hHt_surj : Function.Surjective Ht)
    (hHt_eq : EqOn Ht H (Icc (-B) B))
    {w : ℝ → ℝ → ℝ}
    (hw_bd : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), w p.1 p.2 ∈ Icc (-B) B)
    (hw_ent : SatisfiesGenKruzkovEntropyOn (Ioi (0 : ℝ) ×ˢ univ) H F (Function.uncurry w)) :
    let eHt : ℝ ≃ₜ ℝ := (hHt_strict.orderIsoOfSurjective Ht hHt_surj).toHomeomorph
    let G : ℝ → EuclideanSpace ℝ (Fin 1) := fun v ↦ EuclideanSpace.single 0 (F (eHt.symm v))
    SatisfiesKruzkovEntropyOn (Ioi (0 : ℝ) ×ˢ univ) G
      (fun p ↦ Ht (w p.1 (euclid1Equiv.symm p.2))) := by
  intro eHt G
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  let v : ℝ × ℝ → ℝ := fun p ↦ Ht (w p.1 p.2)
  let iso : ℝ ≃o ℝ := hHt_strict.orderIsoOfSurjective Ht hHt_surj
  have heHt_apply : ∀ x, eHt x = Ht x := fun _ ↦ rfl
  have hH_strict : StrictMono H :=
    strictMono_of_deriv_pos fun x ↦ hHpos x
  have hv_eq_Hw : v =ᵐ[volume.restrict D] fun p ↦ H (w p.1 p.2) := by
    filter_upwards [hw_bd] with p hp
    exact hHt_eq hp
  have hv_loc : LocallyIntegrableOn v D volume :=
    hw_ent.1.congr hv_eq_Hw.symm
  have hG_eq_Fw : (fun p ↦ G (v p)) =ᵐ[volume.restrict D]
      fun p ↦ EuclideanSpace.single (0 : Fin 1) (F (w p.1 p.2)) := by
    filter_upwards [hw_bd] with p _
    dsimp only [G, v]
    change EuclideanSpace.single 0 (F (eHt.symm (eHt (w p.1 p.2)))) = _
    rw [eHt.symm_apply_apply]
  have hGv_loc : LocallyIntegrableOn (fun p ↦ G (v p)) D volume := by
    have hFw_vec : LocallyIntegrableOn
        (fun p ↦ EuclideanSpace.single (0 : Fin 1) (F (w p.1 p.2))) D volume := by
      intro p hp
      obtain ⟨U, hU, hi⟩ := hw_ent.2.1 p hp
      exact ⟨U, hU, (euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap).integrable_comp hi⟩
    exact hFw_vec.congr hG_eq_Fw.symm
  have hGv0_loc : LocallyIntegrableOn (fun p ↦ G (v p) 0) D volume := by
    intro p hp
    obtain ⟨U, hU, hi⟩ := hGv_loc p hp
    exact ⟨U, hU, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hi⟩
  refine satisfiesKruzkovEntropyOn_euclid1_of_forall_lax (isOpen_Ioi.prod isOpen_univ)
    hv_loc hGv_loc fun k ↦ ?_
  refine ⟨by simpa only [Function.comp_def, Pi.sub_apply, Real.norm_eq_abs] using
      (hv_loc.sub (locallyIntegrableOn_const k)).norm,
    locallyIntegrableOn_sign_mul_sub_scalar hv_loc hGv0_loc k (G k 0), fun φ hφ ↦ ?_⟩
  have hφs := hφ.isSmoothCompactTestOn
  have hG0 : ∀ y, G y 0 = F (eHt.symm y) := fun y ↦ by simp [G]
  have hG_vp : ∀ p, G (v p) 0 = F (w p.1 p.2) := fun p ↦ by
    dsimp only [v]; rw [hG0]; change F (eHt.symm (eHt (w p.1 p.2))) = F (w p.1 p.2)
    rw [eHt.symm_apply_apply]
  by_cases hk_lo : k ≤ Ht (-B)
  · have ha_eq : Ht (-B) = H (-B) := hHt_eq ⟨le_rfl, by linarith⟩
    have h_at_a := hw_ent.2.2 (-B) φ hφ
    have hi_base := kruzkov_integrand_integrableOn hφs hw_ent.1 hw_ent.2.1 (H (-B)) (F (-B))
    have hi_const : IntegrableOn (fun p : ℝ × ℝ ↦
        (Ht (-B) - k) * deriv (fun t ↦ φ (t, p.2)) p.1 +
          (G (Ht (-B)) 0 - G k 0) * deriv (fun x ↦ φ (p.1, x)) p.2) D volume :=
      ((integrable_deriv_t_smoothCompactTest hφs).const_mul _).integrableOn.add
        ((integrable_deriv_x_smoothCompactTest hφs).const_mul _).integrableOn
    have hcongr : (fun p : ℝ × ℝ ↦ |v p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
          Real.sign (v p - k) * (G (v p) 0 - G k 0) *
            deriv (fun x ↦ φ (p.1, x)) p.2) =ᵐ[volume.restrict D]
        (fun p : ℝ × ℝ ↦
          (|(H ∘ Function.uncurry w) p - H (-B)| * deriv (fun t ↦ φ (t, p.2)) p.1 +
            Real.sign ((H ∘ Function.uncurry w) p - H (-B)) *
              ((F ∘ Function.uncurry w) p - F (-B)) *
              deriv (fun x ↦ φ (p.1, x)) p.2) +
            ((Ht (-B) - k) * deriv (fun t ↦ φ (t, p.2)) p.1 +
              (G (Ht (-B)) 0 - G k 0) * deriv (fun x ↦ φ (p.1, x)) p.2)) := by
      filter_upwards [hw_bd, hv_eq_Hw] with p hp hvp
      have hv_ge : Ht (-B) ≤ v p := hvp ▸ ha_eq ▸ hH_strict.monotone hp.1
      have hG_a : G (Ht (-B)) 0 = F (-B) := by
        rw [hG0]; change F (eHt.symm (eHt (-B))) = F (-B); rw [eHt.symm_apply_apply]
      have h_id := kruzkov_integrand_eq_below (F := fun y ↦ G y 0)
        (dt := deriv (fun t ↦ φ (t, p.2)) p.1)
        (dx := deriv (fun x ↦ φ (p.1, x)) p.2) hk_lo hv_ge
      rw [h_id, hvp, ha_eq]
      have hG_vp' : G (H (w p.1 p.2)) 0 = F (w p.1 p.2) := by
        rw [← hvp]; exact hG_vp p
      have hG_a' : G (H (-B)) 0 = F (-B) := by rw [← ha_eq]; exact hG_a
      rw [hG_vp', hG_a']
      rfl
    change 0 ≤ ∫ p in D,
      (|v p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
        Real.sign (v p - k) * (G (v p) 0 - G k 0) * deriv (fun x ↦ φ (p.1, x)) p.2)
    rw [integral_congr_ae hcongr,
      integral_add (by exact hi_base) hi_const,
      kruzkov_const_test_integral_eq_zero hφs, add_zero]
    exact h_at_a
  · push Not at hk_lo
    by_cases hk_hi : Ht B ≤ k
    · have hb_eq : Ht B = H B := hHt_eq ⟨by linarith, le_rfl⟩
      have h_at_b := hw_ent.2.2 B φ hφ
      have hi_base := kruzkov_integrand_integrableOn hφs hw_ent.1 hw_ent.2.1 (H B) (F B)
      have hi_const : IntegrableOn (fun p : ℝ × ℝ ↦
          (k - Ht B) * deriv (fun t ↦ φ (t, p.2)) p.1 +
            (G k 0 - G (Ht B) 0) * deriv (fun x ↦ φ (p.1, x)) p.2) D volume :=
        ((integrable_deriv_t_smoothCompactTest hφs).const_mul _).integrableOn.add
          ((integrable_deriv_x_smoothCompactTest hφs).const_mul _).integrableOn
      have hcongr : (fun p : ℝ × ℝ ↦ |v p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
            Real.sign (v p - k) * (G (v p) 0 - G k 0) *
              deriv (fun x ↦ φ (p.1, x)) p.2) =ᵐ[volume.restrict D]
          (fun p : ℝ × ℝ ↦
            (|(H ∘ Function.uncurry w) p - H B| * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Real.sign ((H ∘ Function.uncurry w) p - H B) *
                ((F ∘ Function.uncurry w) p - F B) *
                deriv (fun x ↦ φ (p.1, x)) p.2) +
              ((k - Ht B) * deriv (fun t ↦ φ (t, p.2)) p.1 +
                (G k 0 - G (Ht B) 0) * deriv (fun x ↦ φ (p.1, x)) p.2)) := by
        filter_upwards [hw_bd, hv_eq_Hw] with p hp hvp
        have hv_le : v p ≤ Ht B := hvp ▸ hb_eq ▸ hH_strict.monotone hp.2
        have hG_b : G (Ht B) 0 = F B := by
          rw [hG0]; change F (eHt.symm (eHt B)) = F B; rw [eHt.symm_apply_apply]
        have h_id := kruzkov_integrand_eq_above (F := fun y ↦ G y 0)
          (dt := deriv (fun t ↦ φ (t, p.2)) p.1)
          (dx := deriv (fun x ↦ φ (p.1, x)) p.2) hk_hi hv_le
        rw [h_id, hvp, hb_eq]
        have hG_vp' : G (H (w p.1 p.2)) 0 = F (w p.1 p.2) := by
          rw [← hvp]; exact hG_vp p
        have hG_b' : G (H B) 0 = F B := by rw [← hb_eq]; exact hG_b
        rw [hG_vp', hG_b']
        rfl
      change 0 ≤ ∫ p in D,
        (|v p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
          Real.sign (v p - k) * (G (v p) 0 - G k 0) * deriv (fun x ↦ φ (p.1, x)) p.2)
      rw [integral_congr_ae hcongr,
        integral_add (by exact hi_base) hi_const,
        kruzkov_const_test_integral_eq_zero hφs, add_zero]
      exact h_at_b
    · push Not at hk_hi
      let k₀ := eHt.symm k
      have hk₀_mem : k₀ ∈ Icc (-B) B := by
        refine ⟨?_, ?_⟩
        · change -B ≤ eHt.symm k
          rw [← eHt.symm_apply_apply (-B)]
          exact iso.symm.monotone (show iso (-B) ≤ k from hk_lo.le)
        · change eHt.symm k ≤ B
          rw [← eHt.symm_apply_apply B]
          exact iso.symm.monotone (show k ≤ iso B from hk_hi.le)
      have hk_eq : k = H k₀ := by
        rw [← hHt_eq hk₀_mem]
        change k = eHt (eHt.symm k)
        exact (eHt.apply_symm_apply k).symm
      have hG_k : G k 0 = F k₀ := by simp [G, k₀]
      have hcongr : (fun p : ℝ × ℝ ↦ |v p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
            Real.sign (v p - k) * (G (v p) 0 - G k 0) *
              deriv (fun x ↦ φ (p.1, x)) p.2) =ᵐ[volume.restrict D]
          (fun p : ℝ × ℝ ↦
            |H (w p.1 p.2) - H k₀| * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Real.sign (H (w p.1 p.2) - H k₀) * (F (w p.1 p.2) - F k₀) *
                deriv (fun x ↦ φ (p.1, x)) p.2) := by
        filter_upwards [hv_eq_Hw] with p hvp
        rw [hG_vp p, hG_k, hvp, hk_eq]
      change 0 ≤ ∫ p in D,
        (|v p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
          Real.sign (v p - k) * (G (v p) 0 - G k 0) * deriv (fun x ↦ φ (p.1, x)) p.2)
      rw [integral_congr_ae hcongr]
      exact hw_ent.2.2 k₀ φ hφ

private lemma memLp_top_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ∞ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← Real.norm_eq_abs, eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono
    (eLpNorm_exponent_top hf.aestronglyMeasurable ▸ hf.eLpNorm_lt_top.ne)
    (by simpa [eNorm_eq_nnNorm] using hx)

private lemma scalarConservation_to_kruzkov {H F u₀ : ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 1 F) (hHpos : ∀ u : ℝ, 0 < deriv H u)
    (hu₀ : MemLp u₀ ∞ volume) {B : ℝ} (hB : (eLpNorm u₀ ∞ volume).toReal ≤ B)
    {Ht : ℝ → ℝ} (hHt_cd : ContDiff ℝ 1 Ht) (_hHt_pos : ∀ x, 0 < deriv Ht x)
    (hHt_strict : StrictMono Ht) (hHt_surj : Function.Surjective Ht)
    (hHt_eq : EqOn Ht H (Icc (-B) B))
    {z : ℝ → ℝ → ℝ} (hz : IsGenKruzkovEntropySolution H F u₀ z)
    (hz_prod_bd : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), z p.1 p.2 ∈ Icc (-B) B)
    (hz_slice_eq : ∀ t ≥ 0, ∀ᵐ x ∂volume, Ht (z t x) = H (z t x)) :
    let eHt : ℝ ≃ₜ ℝ := (hHt_strict.orderIsoOfSurjective Ht hHt_surj).toHomeomorph
    let G : ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦ EuclideanSpace.single 0 (F (eHt.symm y))
    let v₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Ht (u₀ (euclid1Equiv.symm x))
    IsKruzkovEntropySolution G v₀ (fun s y ↦ Ht (z s (euclid1Equiv.symm y))) := by
  intro eHt G v₀
  let stHomeo : (ℝ × ℝ) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 1)) :=
    (Homeomorph.refl ℝ).prodCongr euclid1Equiv.toHomeomorph
  have hst_inv : MeasurePreserving stHomeo.symm
      (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
    have hpre_inv : stHomeo.symm ⁻¹' (Ioi (0 : ℝ) ×ˢ univ) = Ioi (0 : ℝ) ×ˢ univ := by
      ext ⟨s, y⟩; simp [stHomeo]
    nth_rw 1 [← hpre_inv]
    exact ((MeasurePreserving.id volume).prod euclid1Equiv.symm.measurePreserving).restrict_preimage
      (measurableSet_Ioi.prod MeasurableSet.univ)
  have hB0 : 0 ≤ B := le_trans ENNReal.toReal_nonneg hB
  have hu₀_ae : ∀ᵐ x ∂volume, |u₀ x| ≤ B :=
    (memLp_top_ae_abs_le hu₀).mono fun _ hx ↦ hx.trans hB
  have hz_mem : MemLp (Function.uncurry fun s y ↦ Ht (z s (euclid1Equiv.symm y))) ∞
      (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
    have haesm : AEStronglyMeasurable (Function.uncurry fun s y ↦ Ht (z s (euclid1Equiv.symm y)))
        (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) :=
      hHt_cd.continuous.comp_aestronglyMeasurable
        (hz.1.aestronglyMeasurable.comp_quasiMeasurePreserving hst_inv.quasiMeasurePreserving)
    have hbd : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ),
        ‖Ht (z p.1 (euclid1Equiv.symm p.2))‖ ≤ max (|Ht (-B)|) (|Ht B|) := by
      filter_upwards [hst_inv.quasiMeasurePreserving.ae hz_prod_bd] with p hp
      have hlo : Ht (-B) ≤ Ht (z p.1 (euclid1Equiv.symm p.2)) := hHt_strict.monotone hp.1
      have hhi : Ht (z p.1 (euclid1Equiv.symm p.2)) ≤ Ht B := hHt_strict.monotone hp.2
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (Ht (-B)), le_max_left (|Ht (-B)|) (|Ht B|)],
        by linarith [le_abs_self (Ht B), le_max_right (|Ht (-B)|) (|Ht B|)]⟩
    exact memLp_top_of_bound haesm _ hbd
  have hz_loc : ∀ s ≥ 0, LocallyIntegrable (fun y ↦ Ht (z s (euclid1Equiv.symm y))) volume :=
    fun s hs ↦ by
    have h1 : LocallyIntegrable (fun y ↦ H (z s (euclid1Equiv.symm y))) volume :=
      locallyIntegrableOn_univ.mp (locallyIntegrableOn_comp_homeomorph
        euclid1Equiv.symm.toHomeomorph euclid1Equiv.symm.measurePreserving isOpen_univ isOpen_univ
        (fun _ _ ↦ trivial) (locallyIntegrableOn_univ.mpr (hz.2.1 s hs)))
    have hae : (fun y ↦ H (z s (euclid1Equiv.symm y))) =ᵐ[volume]
        (fun y ↦ Ht (z s (euclid1Equiv.symm y))) :=
      (euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae (hz_slice_eq s hs)).mono
        fun _ hy ↦ hy.symm
    exact h1.congr hae
  have hz_init : (fun y ↦ Ht (z 0 (euclid1Equiv.symm y))) =ᵐ[volume] v₀ := by
    have h0 := euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae hz.2.2.1
    have h0_u₀ := euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae hu₀_ae
    have h0_z := euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae
      (hz_slice_eq 0 le_rfl)
    filter_upwards [h0, h0_u₀, h0_z] with y hy1 hy2 hy3
    rw [hy3, hy1]
    exact (hHt_eq (abs_le.mp hy2)).symm
  have hz_cont : ∀ K : Set (EuclideanSpace ℝ (Fin 1)), IsCompact K → ∀ t₀ ≥ 0,
      Tendsto (fun s ↦ eLpNorm (fun y ↦ Ht (z s (euclid1Equiv.symm y)) -
        Ht (z t₀ (euclid1Equiv.symm y))) 1 (volume.restrict K))
        (nhdsWithin t₀ (Ici 0)) (nhds 0) := fun K hK t₀ ht₀ ↦ by
    have hKt := hK.image euclid1Equiv.symm.continuous
    refine (hz.2.2.2.1 _ hKt t₀ ht₀).congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have hmp_res : MeasurePreserving euclid1Equiv.symm (volume.restrict K)
        (volume.restrict (euclid1Equiv.symm '' K)) := by
      have hpre : euclid1Equiv.symm ⁻¹' (euclid1Equiv.symm '' K) = K :=
        Set.preimage_image_eq K euclid1Equiv.symm.injective
      nth_rw 1 [← hpre]
      exact euclid1Equiv.symm.measurePreserving.restrict_preimage hKt.measurableSet
    have h_eq1 : eLpNorm (fun y ↦ Ht (z s (euclid1Equiv.symm y)) -
          Ht (z t₀ (euclid1Equiv.symm y))) 1 (volume.restrict K) =
        eLpNorm (fun y ↦ H (z s (euclid1Equiv.symm y)) -
          H (z t₀ (euclid1Equiv.symm y))) 1 (volume.restrict K) :=
      eLpNorm_congr_ae (ae_restrict_of_ae (by
        filter_upwards [euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae
            (hz_slice_eq s hs),
          euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae (hz_slice_eq t₀ ht₀)]
          with y hy1 hy2
        rw [hy1, hy2]))
    have haesm : AEStronglyMeasurable (fun x ↦ H (z s x) - H (z t₀ x))
        (volume.restrict (euclid1Equiv.symm '' K)) :=
      ((hz.2.1 s hs).sub (hz.2.1 t₀ ht₀)).aestronglyMeasurable.restrict
    have h_eq2 : eLpNorm (fun y ↦ H (z s (euclid1Equiv.symm y)) -
          H (z t₀ (euclid1Equiv.symm y))) 1 (volume.restrict K) =
        eLpNorm (fun x ↦ H (z s x) - H (z t₀ x)) 1 (volume.restrict (euclid1Equiv.symm '' K)) :=
      eLpNorm_comp_measurePreserving haesm hmp_res
    exact h_eq2.symm.trans h_eq1.symm
  have hz_ent := satisfiesGenKruzkovEntropyOn_to_euclid1 hH hF hHpos hB0
    hHt_strict hHt_surj hHt_eq hz_prod_bd hz.2.2.2.2
  exact ⟨hz_mem, hz_loc, hz_init, hz_cont, hz_ent⟩

private lemma scalarConservation_slice_bounds {H F u₀ : ℝ → ℝ}
    (hH_strict : StrictMono H) {B : ℝ}
    {w : ℝ → ℝ → ℝ} (hw_sol : IsGenKruzkovEntropySolution H F u₀ w)
    (hw_prod_B : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), w p.1 p.2 ∈ Icc (-B) B) :
    ∀ s ≥ 0, ∀ᵐ x ∂volume, w s x ∈ Icc (-B) B := by
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) =
      (volume.restrict (Ioi (0 : ℝ))).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hae_t : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ᵐ x ∂volume, w s x ∈ Icc (-B) B := by
    rw [hprod_eq] at hw_prod_B
    exact Measure.ae_ae_of_ae_prod hw_prod_B
  have hgood_dense : ∀ s₀ ≥ 0, ∀ δ > 0, ∃ s > 0, |s - s₀| < δ ∧
      ∀ᵐ x ∂volume, w s x ∈ Icc (-B) B := by
    intro s₀ _ δ hδ
    let J : Set ℝ := Ioo (max 0 (s₀ - δ)) (s₀ + δ)
    have hJ_lt : max 0 (s₀ - δ) < s₀ + δ := max_lt (by linarith) (by linarith)
    have hJ_pos : 0 < volume.restrict (Ioi (0 : ℝ)) J := by
      rw [Measure.restrict_apply measurableSet_Ioo]
      have hJ_sub : J ∩ Ioi 0 = J := inter_eq_left.mpr fun s hs ↦
        lt_of_le_of_lt (le_max_left _ _) hs.1
      rw [hJ_sub]
      exact (Measure.measure_Ioo_pos volume).mpr hJ_lt
    obtain ⟨s, hs_J, hs_good⟩ :=
      ((frequently_ae_mem_iff.mpr hJ_pos.ne').and_eventually hae_t).exists
    refine ⟨s, lt_of_le_of_lt (le_max_left _ _) hs_J.1, abs_lt.mpr ⟨?_, ?_⟩, hs_good⟩
    · linarith [le_max_right (0 : ℝ) (s₀ - δ), hs_J.1]
    · linarith [hs_J.2]
  intro t₀ ht₀
  have h_ball : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Icc (-((n : ℝ) + 1)) (n + 1)),
      H (w t₀ x) ∈ Icc (H (-B)) (H B) := by
    intro n
    let K : Set ℝ := Icc (-((n : ℝ) + 1)) (n + 1)
    have h_tend : Tendsto (fun s ↦ (eLpNorm (fun x ↦ H (w s x) - H (w t₀ x)) 1
        (volume.restrict K)).toReal) (nhdsWithin t₀ (Ici 0)) (nhds 0) :=
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (hw_sol.2.2.2.1 K isCompact_Icc t₀ ht₀)).congr' (Eventually.of_forall fun _ ↦ rfl)
    have h_seq : ∀ m : ℕ, ∃ s > 0, (∀ᵐ x ∂volume, w s x ∈ Icc (-B) B) ∧
        eLpNorm (fun x ↦ H (w s x) - H (w t₀ x)) 1 (volume.restrict K) ≤
          ENNReal.ofReal (2⁻¹ ^ m : ℝ) := by
      intro m
      have hm_pos : (0 : ℝ) < (2⁻¹ ^ m : ℝ) := by positivity
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_tend (2⁻¹ ^ m) hm_pos
      obtain ⟨s, hs_pos, hs_dist, hs_good⟩ := hgood_dense t₀ ht₀ δ hδ
      have hmem_nhds := hball (show s ∈ Ici 0 from hs_pos.le)
        (by simpa [Real.dist_eq] using hs_dist)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hmem_nhds
      have hfin : eLpNorm (fun x ↦ H (w s x) - H (w t₀ x)) 1 (volume.restrict K) ≠ ⊤ := by
        have hi : IntegrableOn (fun x ↦ H (w s x) - H (w t₀ x)) K volume :=
          ((hw_sol.2.1 s hs_pos.le).sub (hw_sol.2.1 t₀ ht₀)).integrableOn_isCompact isCompact_Icc
        exact (memLp_one_iff_integrable.mpr hi).eLpNorm_lt_top.ne
      refine ⟨s, hs_pos, hs_good, ?_⟩
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hmem_nhds.le
    choose s hs_pos hs_good hs_norm using h_seq
    have hae_s : ∀ᵐ x ∂volume.restrict K, ∀ m : ℕ, H (w (s m) x) ∈ Icc (H (-B)) (H B) :=
      ae_all_iff.mpr fun m ↦ ae_restrict_of_ae (by
        filter_upwards [hs_good m] with x hx
        exact ⟨hH_strict.monotone hx.1, hH_strict.monotone hx.2⟩)
    have h_sum_lt : ∑' m : ℕ, ∫⁻ x in K, ‖H (w (s m) x) - H (w t₀ x)‖ₑ ∂volume < ⊤ := by
      have h_term_le : ∀ m : ℕ, ∫⁻ x in K, ‖H (w (s m) x) - H (w t₀ x)‖ₑ ∂volume ≤
          ENNReal.ofReal (2⁻¹ ^ m : ℝ) := fun m ↦ by
        have haesm : AEStronglyMeasurable (fun x ↦ H (w (s m) x) - H (w t₀ x))
            (volume.restrict K) :=
          ((hw_sol.2.1 (s m) (hs_pos m).le).sub
            (hw_sol.2.1 t₀ ht₀)).aestronglyMeasurable.restrict
        rw [← eLpNorm_one_eq_lintegral_eNorm haesm]
        exact hs_norm m
      calc ∑' m : ℕ, ∫⁻ x in K, ‖H (w (s m) x) - H (w t₀ x)‖ₑ ∂volume
          ≤ ∑' m : ℕ, ENNReal.ofReal (2⁻¹ ^ m : ℝ) := tsum_le_tsum h_term_le
        _ < ⊤ := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
            exact ENNReal.ofReal_lt_top
    have h_lint_sum : ∫⁻ x in K, ∑' m : ℕ, ‖H (w (s m) x) - H (w t₀ x)‖ₑ ∂volume < ⊤ := by
      have hmeas : ∀ m : ℕ, AEMeasurable (fun x ↦ ‖H (w (s m) x) - H (w t₀ x)‖ₑ)
          (volume.restrict K) := fun m ↦
        ((hw_sol.2.1 (s m) (hs_pos m).le).sub
          (hw_sol.2.1 t₀ ht₀)).aestronglyMeasurable.restrict.eNorm
      rw [lintegral_tsum hmeas]
      exact h_sum_lt
    have hae_fin : ∀ᵐ x ∂volume.restrict K,
        ∑' m : ℕ, ‖H (w (s m) x) - H (w t₀ x)‖ₑ < ⊤ := ae_lt_top'
      (AEMeasurable.tsum fun m ↦ ((hw_sol.2.1 (s m) (hs_pos m).le).sub
        (hw_sol.2.1 t₀ ht₀)).aestronglyMeasurable.restrict.eNorm) h_lint_sum.ne
    filter_upwards [hae_s, hae_fin] with x hx_mem hx_fin
    have htend_zero : Tendsto (fun m : ℕ ↦ ‖H (w (s m) x) - H (w t₀ x)‖ₑ) atTop (nhds 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx_fin.ne
    have h_dist_tend : Tendsto (fun m : ℕ ↦ dist (H (w (s m) x)) (H (w t₀ x))) atTop (nhds 0) := by
      have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_zero
      refine h0.congr (fun m ↦ ?_)
      simp [Real.dist_eq]
    have h_lim : Tendsto (fun m : ℕ ↦ H (w (s m) x)) atTop (nhds (H (w t₀ x))) :=
      tendsto_iff_dist_tendsto_zero.mpr h_dist_tend
    exact isClosed_Icc.mem_of_tendsto h_lim (Eventually.of_forall hx_mem)
  have hae_all_K : ∀ᵐ x ∂volume, ∀ n : ℕ,
      x ∈ Icc (-((n : ℝ) + 1)) (n + 1) → H (w t₀ x) ∈ Icc (H (-B)) (H B) :=
    ae_all_iff.mpr fun n ↦ (ae_restrict_iff' measurableSet_Icc).mp (h_ball n)
  filter_upwards [hae_all_K] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  have hH_mem := hx n (abs_le.mp (by linarith))
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt; exact (hH_strict hlt).not_ge hH_mem.1
  · by_contra hgt; push Not at hgt; exact (hH_strict hgt).not_ge hH_mem.2

/-- Internal helper proving Theorem 3.4 in the positive-derivative case $\dot{H} > 0$. -/
private lemma scalarConservation_ivp_exists_unique_pos {H F : ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 1 F) (hHpos : ∀ u : ℝ, 0 < deriv H u)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) :
    ∃ u : ℝ → ℝ → ℝ, IsGenKruzkovEntropySolution H F u₀ u ∧
      ∀ w : ℝ → ℝ → ℝ, IsGenKruzkovEntropySolution H F u₀ w →
        ∀ t ≥ 0, w t =ᵐ[volume] u t := by
  let B := (eLpNorm u₀ ∞ volume).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hH_strict : StrictMono H := strictMono_of_deriv_pos hHpos
  have hu₀_ae : ∀ᵐ x ∂volume, |u₀ x| ≤ B := memLp_top_ae_abs_le hu₀
  let stHomeo : (ℝ × ℝ) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 1)) :=
    (Homeomorph.refl ℝ).prodCongr euclid1Equiv.toHomeomorph
  have hst_mp : MeasurePreserving stHomeo volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod euclid1Equiv.measurePreserving
  have hD_eq : stHomeo ⁻¹' (Ioi (0 : ℝ) ×ˢ univ) = Ioi (0 : ℝ) ×ˢ univ := by
    ext ⟨t, x⟩; simp [stHomeo]
  have hD_map : Prod.map id euclid1Equiv.symm ⁻¹' (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) =
      Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext ⟨t, x⟩; simp
  have hst_res : MeasurePreserving stHomeo
      (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
    nth_rw 1 [← hD_eq]
    exact hst_mp.restrict_preimage (measurableSet_Ioi.prod MeasurableSet.univ)
  obtain ⟨Ht, hHt_cd, hHt_pos, hHt_strict, hHt_surj, hHt_eq⟩ :=
    exists_c1_pos_bijection_extension hH hHpos B hB
  let iso : ℝ ≃o ℝ := hHt_strict.orderIsoOfSurjective Ht hHt_surj
  let eHt : ℝ ≃ₜ ℝ := iso.toHomeomorph
  have heHt_apply : ∀ x, eHt x = Ht x := fun _ ↦ rfl
  have hHt_symm_cd : ContDiff ℝ 1 (eHt.symm : ℝ → ℝ) :=
    eHt.contDiff_symm_deriv (fun x ↦ (hHt_pos x).ne')
      (fun x ↦ (hHt_cd.differentiable one_ne_zero x).hasDerivAt) hHt_cd
  let G : ℝ → EuclideanSpace ℝ (Fin 1) := fun v ↦ EuclideanSpace.single 0 (F (eHt.symm v))
  have hG_cd : ContDiff ℝ 1 G :=
    (euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
      (hF.comp hHt_symm_cd)
  let v₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Ht (u₀ (euclid1Equiv.symm x))
  have hv₀_ae : ∀ᵐ x ∂volume, |v₀ x| ≤ max (|Ht (-B)|) (|Ht B|) := by
    have hpre := euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae hu₀_ae
    filter_upwards [hpre] with x hx
    have hmem := abs_le.mp hx
    have hlo : Ht (-B) ≤ v₀ x := hHt_strict.monotone hmem.1
    have hhi : v₀ x ≤ Ht B := hHt_strict.monotone hmem.2
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Ht (-B)), le_max_left (|Ht (-B)|) (|Ht B|)],
      by linarith [le_abs_self (Ht B), le_max_right (|Ht (-B)|) (|Ht B|)]⟩
  have hv₀_mem : MemLp v₀ ∞ volume :=
    memLp_top_of_bound (hHt_cd.continuous.comp_aestronglyMeasurable
      (hu₀.aestronglyMeasurable.comp_quasiMeasurePreserving
        euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving))
      (max (|Ht (-B)|) (|Ht B|)) (hv₀_ae.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
  obtain ⟨v, hv_sol, _⟩ := kruzkov_exists_entropySolution (d := 1) le_rfl hG_cd hv₀_mem
  let u : ℝ → ℝ → ℝ := fun t x ↦ eHt.symm (v t (euclid1Equiv x))
  have hv_inf : Ht (-B) ≤ essInf v₀ volume := le_essInf_of_ae_le _
    (by
      have hpre := euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae hu₀_ae
      filter_upwards [hpre] with x hx; exact hHt_strict.monotone (abs_le.mp hx).1)
    ⟨Ht B, fun b hb ↦ by
      have hpre := euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae hu₀_ae
      have hle : ∀ᵐ x ∂volume, v₀ x ≤ Ht B := hpre.mono fun x hx ↦
        hHt_strict.monotone (abs_le.mp hx).2
      obtain ⟨x, hx1, hx2⟩ := (hle.and (Filter.eventually_map.mp hb)).exists
      exact le_trans hx2 hx1⟩
  have hv_sup : essSup v₀ volume ≤ Ht B := essSup_le_of_ae_le _
    (by
      have hpre := euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae hu₀_ae
      filter_upwards [hpre] with x hx; exact hHt_strict.monotone (abs_le.mp hx).2)
    ⟨Ht (-B), fun b hb ↦ by
      have hpre := euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae hu₀_ae
      have hle : ∀ᵐ x ∂volume, Ht (-B) ≤ v₀ x := hpre.mono fun x hx ↦
        hHt_strict.monotone (abs_le.mp hx).1
      obtain ⟨x, hx1, hx2⟩ := (hle.and (Filter.eventually_map.mp hb)).exists
      exact le_trans hx1 hx2⟩
  have hv_prod_bounds : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ),
      Ht (-B) ≤ v p.1 p.2 ∧ v p.1 p.2 ≤ Ht B := by
    filter_upwards [kruzkov_essInf_le_ae_prod (d := 1) le_rfl hG_cd hv₀_mem hv_sol,
      kruzkov_ae_le_essSup_prod (d := 1) le_rfl hG_cd hv₀_mem hv_sol] with p h1p h2p
    exact ⟨hv_inf.trans h1p, h2p.trans hv_sup⟩
  have hv_slice_bounds : ∀ t ≥ 0, ∀ᵐ x ∂volume,
      Ht (-B) ≤ v t x ∧ v t x ≤ Ht B := fun t ht ↦ by
    filter_upwards [kruzkov_essInf_le_ae (d := 1) le_rfl hG_cd hv₀_mem hv_sol ht,
      kruzkov_ae_le_essSup (d := 1) le_rfl hG_cd hv₀_mem hv_sol ht] with x h1x h2x
    exact ⟨hv_inf.trans h1x, h2x.trans hv_sup⟩
  have hu_prod_bounds : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ),
      u p.1 p.2 ∈ Icc (-B) B := by
    filter_upwards [hst_res.quasiMeasurePreserving.ae hv_prod_bounds] with p ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · change -B ≤ eHt.symm (v p.1 (euclid1Equiv p.2))
      rw [← eHt.symm_apply_apply (-B)]
      exact iso.symm.monotone (show iso (-B) ≤ v p.1 (euclid1Equiv p.2) from hlo)
    · change eHt.symm (v p.1 (euclid1Equiv p.2)) ≤ B
      rw [← eHt.symm_apply_apply B]
      exact iso.symm.monotone (show v p.1 (euclid1Equiv p.2) ≤ iso B from hhi)
  have hu_mem : MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) :=
    memLp_top_of_bound (hHt_symm_cd.continuous.comp_aestronglyMeasurable
      (hv_sol.memLp_top.aestronglyMeasurable.comp_quasiMeasurePreserving
        hst_res.quasiMeasurePreserving)) B
      (hu_prod_bounds.mono fun _ hp ↦ by rw [Real.norm_eq_abs, abs_le]; exact hp)
  have hHu_prod : (fun p : ℝ × ℝ ↦ H (u p.1 p.2)) =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)]
      (fun p : ℝ × ℝ ↦ v p.1 (euclid1Equiv p.2)) := by
    filter_upwards [hu_prod_bounds] with p hp
    change H (eHt.symm (v p.1 (euclid1Equiv p.2))) = v p.1 (euclid1Equiv p.2)
    rw [← hHt_eq hp]
    change eHt (eHt.symm (v p.1 (euclid1Equiv p.2))) = v p.1 (euclid1Equiv p.2)
    exact eHt.apply_symm_apply _
  have hHu_slice : ∀ t ≥ 0, (fun x ↦ H (u t x)) =ᵐ[volume] (fun x ↦ v t (euclid1Equiv x)) :=
    fun t ht ↦ by
    filter_upwards [euclid1Equiv.measurePreserving.quasiMeasurePreserving.ae
      (hv_slice_bounds t ht)] with x ⟨hlo, hhi⟩
    have hmem : u t x ∈ Icc (-B) B := by
      refine ⟨?_, ?_⟩
      · change -B ≤ eHt.symm (v t (euclid1Equiv x))
        rw [← eHt.symm_apply_apply (-B)]
        exact iso.symm.monotone (show iso (-B) ≤ v t (euclid1Equiv x) from hlo)
      · change eHt.symm (v t (euclid1Equiv x)) ≤ B
        rw [← eHt.symm_apply_apply B]
        exact iso.symm.monotone (show v t (euclid1Equiv x) ≤ iso B from hhi)
    change H (eHt.symm (v t (euclid1Equiv x))) = v t (euclid1Equiv x)
    rw [← hHt_eq hmem]
    change eHt (eHt.symm (v t (euclid1Equiv x))) = v t (euclid1Equiv x)
    exact eHt.apply_symm_apply _
  have hu_loc : ∀ t ≥ 0, LocallyIntegrable (fun x ↦ H (u t x)) volume := fun t ht ↦
    (locallyIntegrableOn_univ.mp (locallyIntegrableOn_comp_homeomorph euclid1Equiv.toHomeomorph
      euclid1Equiv.measurePreserving isOpen_univ isOpen_univ (fun _ _ ↦ trivial)
      (locallyIntegrableOn_univ.mpr (hv_sol.locallyIntegrable ht)))).congr
      (hHu_slice t ht).symm
  have hu_init : (fun x ↦ H (u 0 x)) =ᵐ[volume] (fun x ↦ H (u₀ x)) := by
    filter_upwards [hHu_slice 0 le_rfl,
      euclid1Equiv.measurePreserving.quasiMeasurePreserving.ae hv_sol.ae_eq_zero, hu₀_ae]
      with x h1 h2 h3
    rw [h1, h2]; dsimp only [v₀]; rw [euclid1Equiv.symm_apply_apply]
    exact hHt_eq (abs_le.mp h3)
  have hu_cont : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Tendsto (fun t ↦ eLpNorm (fun x ↦ H (u t x) - H (u t₀ x)) 1 (volume.restrict K))
        (nhdsWithin t₀ (Ici 0)) (nhds 0) := fun K hK t₀ ht₀ ↦ by
    have hKt := hK.image euclid1Equiv.continuous
    refine (hv_sol.tendsto_l1 hKt ht₀).congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have hmp_res : MeasurePreserving euclid1Equiv (volume.restrict K)
        (volume.restrict (euclid1Equiv '' K)) := by
      have hpre : euclid1Equiv ⁻¹' (euclid1Equiv '' K) = K :=
        Set.preimage_image_eq K euclid1Equiv.injective
      nth_rw 1 [← hpre]
      exact euclid1Equiv.measurePreserving.restrict_preimage hKt.measurableSet
    have h_eq1 : eLpNorm (fun x ↦ H (u t x) - H (u t₀ x)) 1 (volume.restrict K) =
        eLpNorm (fun x ↦ v t (euclid1Equiv x) - v t₀ (euclid1Equiv x)) 1 (volume.restrict K) :=
      eLpNorm_congr_ae (ae_restrict_of_ae (by
        filter_upwards [hHu_slice t ht, hHu_slice t₀ ht₀] with x hx1 hx2; rw [hx1, hx2]))
    have haesm : AEStronglyMeasurable (fun y ↦ v t y - v t₀ y)
        (volume.restrict (euclid1Equiv '' K)) :=
      ((hv_sol.locallyIntegrable ht).sub
        (hv_sol.locallyIntegrable ht₀)).aestronglyMeasurable.restrict
    have h_eq2 : eLpNorm (fun x ↦ v t (euclid1Equiv x) - v t₀ (euclid1Equiv x)) 1
          (volume.restrict K) =
        eLpNorm (fun y ↦ v t y - v t₀ y) 1 (volume.restrict (euclid1Equiv '' K)) :=
      eLpNorm_comp_measurePreserving haesm hmp_res
    exact h_eq2.symm.trans h_eq1.symm
  have h_ent : SatisfiesGenKruzkovEntropyOn (Ioi (0 : ℝ) ×ˢ univ) H F (Function.uncurry u) := by
    have hv_ent_pre : SatisfiesKruzkovEntropyOn (Prod.map id euclid1Equiv.symm ⁻¹'
        (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) G
        (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          (fun q : ℝ × ℝ ↦ v q.1 (euclid1Equiv q.2)) (p.1, euclid1Equiv.symm p.2)) := by
      rw [hD_map]
      have hv_fn : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          (fun q : ℝ × ℝ ↦ v q.1 (euclid1Equiv q.2)) (p.1, euclid1Equiv.symm p.2)) =
          Function.uncurry v := by
        ext ⟨t, x⟩; dsimp only [Function.uncurry]; rw [euclid1Equiv.apply_symm_apply]
      rw [hv_fn]
      exact hv_sol.satisfiesKruzkovEntropyOn
    have hlax := fun k ↦ satisfiesLaxEntropyIneqOn_of_satisfiesKruzkovEntropyOn_euclid1
      (u := fun q : ℝ × ℝ ↦ v q.1 (euclid1Equiv q.2)) (isOpen_Ioi.prod isOpen_univ) hv_ent_pre k
    have hloc_v : LocallyIntegrableOn (fun p : ℝ × ℝ ↦ v p.1 (euclid1Equiv p.2))
        (Ioi (0 : ℝ) ×ˢ univ) volume :=
      locallyIntegrableOn_comp_homeomorph stHomeo hst_mp (isOpen_Ioi.prod isOpen_univ)
        (isOpen_Ioi.prod isOpen_univ) (fun p hp ↦ ⟨hp.1, trivial⟩)
        hv_sol.satisfiesKruzkovEntropyOn.locallyIntegrableOn
    have hloc_Hu : LocallyIntegrableOn (H ∘ Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume :=
      hloc_v.congr hHu_prod.symm
    have hloc_G : LocallyIntegrableOn (fun p : ℝ × ℝ ↦ G (v p.1 (euclid1Equiv p.2)) 0)
        (Ioi (0 : ℝ) ×ˢ univ) volume := by
      have h := locallyIntegrableOn_comp_homeomorph stHomeo hst_mp (isOpen_Ioi.prod isOpen_univ)
        (isOpen_Ioi.prod isOpen_univ) (fun p hp ↦ ⟨hp.1, trivial⟩)
        hv_sol.satisfiesKruzkovEntropyOn.locallyIntegrableOn_flux
      intro p hp; obtain ⟨U, hU, hi⟩ := h p hp
      exact ⟨U, hU, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hi⟩
    have hG_eq_Fu : (fun p : ℝ × ℝ ↦ F (u p.1 p.2)) =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)]
        (fun p : ℝ × ℝ ↦ G (v p.1 (euclid1Equiv p.2)) 0) :=
      Eventually.of_forall fun p ↦ by simp [G, u]
    refine ⟨hloc_Hu, hloc_G.congr hG_eq_Fu.symm, fun k φ hφ ↦ ?_⟩
    have hφs := hφ.isSmoothCompactTestOn
    have hG0 : ∀ y, G y 0 = F (eHt.symm y) := fun y ↦ by simp [G]
    have hG_vp : ∀ p : ℝ × ℝ, G (v p.1 (euclid1Equiv p.2)) 0 = F (u p.1 p.2) :=
      fun p ↦ rfl
    by_cases hk_lo : k ≤ -B
    · have hin := (hlax (Ht (-B))).entropy_ineq hφ
      have hi_base := kruzkov_integrand_integrableOn hφs hloc_v hloc_G
        (Ht (-B)) (G (Ht (-B)) 0)
      have hi_const : IntegrableOn (fun p : ℝ × ℝ ↦
          (H (-B) - H k) * deriv (fun t ↦ φ (t, p.2)) p.1 +
            (F (-B) - F k) * deriv (fun x ↦ φ (p.1, x)) p.2)
          (Ioi (0 : ℝ) ×ˢ univ) volume :=
        ((integrable_deriv_t_smoothCompactTest hφs).const_mul _).integrableOn.add
          ((integrable_deriv_x_smoothCompactTest hφs).const_mul _).integrableOn
      have hcongr : (fun p : ℝ × ℝ ↦
          |H (u p.1 p.2) - H k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
            Real.sign (H (u p.1 p.2) - H k) * (F (u p.1 p.2) - F k) *
              deriv (fun x ↦ φ (p.1, x)) p.2) =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)]
          (fun p : ℝ × ℝ ↦
            (|v p.1 (euclid1Equiv p.2) - Ht (-B)| * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Real.sign (v p.1 (euclid1Equiv p.2) - Ht (-B)) *
                (G (v p.1 (euclid1Equiv p.2)) 0 - G (Ht (-B)) 0) *
                deriv (fun x ↦ φ (p.1, x)) p.2) +
              ((H (-B) - H k) * deriv (fun t ↦ φ (t, p.2)) p.1 +
                (F (-B) - F k) * deriv (fun x ↦ φ (p.1, x)) p.2)) := by
        filter_upwards [hu_prod_bounds, hHu_prod] with p hp hvp
        have hHu_ge : H (-B) ≤ H (u p.1 p.2) := hH_strict.monotone hp.1
        have hHk_le : H k ≤ H (-B) := hH_strict.monotone hk_lo
        have ha_eq : Ht (-B) = H (-B) := hHt_eq ⟨le_rfl, by linarith⟩
        have hG_a : G (Ht (-B)) 0 = F (-B) := by
          rw [hG0]; change F (eHt.symm (eHt (-B))) = F (-B); rw [eHt.symm_apply_apply]
        have h_id := kruzkov_integrand_eq_below (F := F)
          (dt := deriv (fun t ↦ φ (t, p.2)) p.1)
          (dx := deriv (fun x ↦ φ (p.1, x)) p.2) hk_lo hp.1
        have h1 : |v p.1 (euclid1Equiv p.2) - Ht (-B)| * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Real.sign (v p.1 (euclid1Equiv p.2) - Ht (-B)) *
                (G (v p.1 (euclid1Equiv p.2)) 0 - G (Ht (-B)) 0) *
                deriv (fun x ↦ φ (p.1, x)) p.2 =
            |H (u p.1 p.2) - H (-B)| * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Real.sign (H (u p.1 p.2) - H (-B)) * (F (u p.1 p.2) - F (-B)) *
                deriv (fun x ↦ φ (p.1, x)) p.2 := by
          rw [← hvp, ha_eq]
          have hG_vp' : G (H (u p.1 p.2)) 0 = F (u p.1 p.2) := by
            rw [hvp]; exact hG_vp p
          have hG_a' : G (H (-B)) 0 = F (-B) := by rw [← ha_eq]; exact hG_a
          rw [hG_vp', hG_a']
        -- Prove the shifted identity in `(H u, H (-B), H k)`
        rcases eq_or_lt_of_le hHu_ge with hu_eq | hu_lt
        · have hu_val : u p.1 p.2 = -B := hH_strict.injective hu_eq.symm
          rw [h1, hu_val]
          rcases eq_or_lt_of_le hk_lo with rfl | hk_lt
          · simp
          · have hlt_H : H k < H (-B) := hH_strict hk_lt
            rw [abs_of_pos (sub_pos.mpr hlt_H), Real.sign_of_pos (sub_pos.mpr hlt_H), sub_self,
              abs_zero, Real.sign_zero]
            ring
        · have hHk_lt : H k < H (u p.1 p.2) := lt_of_le_of_lt hHk_le hu_lt
          rw [h1, abs_of_pos (sub_pos.mpr hHk_lt), abs_of_pos (sub_pos.mpr hu_lt),
            Real.sign_of_pos (sub_pos.mpr hHk_lt), Real.sign_of_pos (sub_pos.mpr hu_lt)]
          ring
      change 0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|H (u p.1 p.2) - H k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
          Real.sign (H (u p.1 p.2) - H k) * (F (u p.1 p.2) - F k) *
            deriv (fun x ↦ φ (p.1, x)) p.2)
      rw [integral_congr_ae hcongr, integral_add hi_base hi_const,
        kruzkov_const_test_integral_eq_zero hφs, add_zero]
      exact hin
    · push Not at hk_lo
      by_cases hk_hi : B ≤ k
      · have hin := (hlax (Ht B)).entropy_ineq hφ
        have hi_base := kruzkov_integrand_integrableOn hφs hloc_v hloc_G (Ht B) (G (Ht B) 0)
        have hi_const : IntegrableOn (fun p : ℝ × ℝ ↦
            (H k - H B) * deriv (fun t ↦ φ (t, p.2)) p.1 +
              (F k - F B) * deriv (fun x ↦ φ (p.1, x)) p.2)
            (Ioi (0 : ℝ) ×ˢ univ) volume :=
          ((integrable_deriv_t_smoothCompactTest hφs).const_mul _).integrableOn.add
            ((integrable_deriv_x_smoothCompactTest hφs).const_mul _).integrableOn
        have hcongr : (fun p : ℝ × ℝ ↦
            |H (u p.1 p.2) - H k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Real.sign (H (u p.1 p.2) - H k) * (F (u p.1 p.2) - F k) *
                deriv (fun x ↦ φ (p.1, x)) p.2) =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)]
            (fun p : ℝ × ℝ ↦
              (|v p.1 (euclid1Equiv p.2) - Ht B| * deriv (fun t ↦ φ (t, p.2)) p.1 +
                Real.sign (v p.1 (euclid1Equiv p.2) - Ht B) *
                  (G (v p.1 (euclid1Equiv p.2)) 0 - G (Ht B) 0) *
                  deriv (fun x ↦ φ (p.1, x)) p.2) +
                ((H k - H B) * deriv (fun t ↦ φ (t, p.2)) p.1 +
                  (F k - F B) * deriv (fun x ↦ φ (p.1, x)) p.2)) := by
          filter_upwards [hu_prod_bounds, hHu_prod] with p hp hvp
          have hHu_le : H (u p.1 p.2) ≤ H B := hH_strict.monotone hp.2
          have hHk_ge : H B ≤ H k := hH_strict.monotone hk_hi
          have hb_eq : Ht B = H B := hHt_eq ⟨by linarith, le_rfl⟩
          have hG_b : G (Ht B) 0 = F B := by
            rw [hG0]; change F (eHt.symm (eHt B)) = F B; rw [eHt.symm_apply_apply]
          have h1 : |v p.1 (euclid1Equiv p.2) - Ht B| * deriv (fun t ↦ φ (t, p.2)) p.1 +
                Real.sign (v p.1 (euclid1Equiv p.2) - Ht B) *
                  (G (v p.1 (euclid1Equiv p.2)) 0 - G (Ht B) 0) *
                  deriv (fun x ↦ φ (p.1, x)) p.2 =
              |H (u p.1 p.2) - H B| * deriv (fun t ↦ φ (t, p.2)) p.1 +
                Real.sign (H (u p.1 p.2) - H B) * (F (u p.1 p.2) - F B) *
                  deriv (fun x ↦ φ (p.1, x)) p.2 := by
            rw [← hvp, hb_eq]
            have hG_vp' : G (H (u p.1 p.2)) 0 = F (u p.1 p.2) := by
              rw [hvp]; exact hG_vp p
            have hG_b' : G (H B) 0 = F B := by rw [← hb_eq]; exact hG_b
            rw [hG_vp', hG_b']
          rcases eq_or_lt_of_le hHu_le with hu_eq | hu_lt
          · have hu_val : u p.1 p.2 = B := hH_strict.injective hu_eq
            rw [h1, hu_val]
            rcases eq_or_lt_of_le hk_hi with rfl | hk_lt
            · simp
            · have hlt_H : H B < H k := hH_strict hk_lt
              rw [abs_of_neg (sub_neg.mpr hlt_H), Real.sign_of_neg (sub_neg.mpr hlt_H), sub_self,
                abs_zero, Real.sign_zero]
              ring
          · have hHk_lt : H (u p.1 p.2) < H k := lt_of_lt_of_le hu_lt hHk_ge
            rw [h1, abs_of_neg (sub_neg.mpr hHk_lt), abs_of_neg (sub_neg.mpr hu_lt),
              Real.sign_of_neg (sub_neg.mpr hHk_lt), Real.sign_of_neg (sub_neg.mpr hu_lt)]
            ring
        change 0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          (|H (u p.1 p.2) - H k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
            Real.sign (H (u p.1 p.2) - H k) * (F (u p.1 p.2) - F k) *
              deriv (fun x ↦ φ (p.1, x)) p.2)
        rw [integral_congr_ae hcongr, integral_add hi_base hi_const,
          kruzkov_const_test_integral_eq_zero hφs, add_zero]
        exact hin
      · push Not at hk_hi
        have hk_mem : k ∈ Icc (-B) B := ⟨hk_lo.le, hk_hi.le⟩
        have hin := (hlax (Ht k)).entropy_ineq hφ
        have hcongr : (fun p : ℝ × ℝ ↦
            |v p.1 (euclid1Equiv p.2) - Ht k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Real.sign (v p.1 (euclid1Equiv p.2) - Ht k) *
                (G (v p.1 (euclid1Equiv p.2)) 0 - G (Ht k) 0) *
                deriv (fun x ↦ φ (p.1, x)) p.2) =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)]
            fun p : ℝ × ℝ ↦
              |H (u p.1 p.2) - H k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
                Real.sign (H (u p.1 p.2) - H k) * (F (u p.1 p.2) - F k) *
                  deriv (fun x ↦ φ (p.1, x)) p.2 := by
          filter_upwards [hHu_prod] with p hvp
          have hG_k : G (Ht k) 0 = F k := by
            rw [hG0]; change F (eHt.symm (eHt k)) = F k; rw [eHt.symm_apply_apply]
          rw [hG_vp p, hG_k, ← hvp, hHt_eq hk_mem]
        change 0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          (|H (u p.1 p.2) - H k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
            Real.sign (H (u p.1 p.2) - H k) * (F (u p.1 p.2) - F k) *
              deriv (fun x ↦ φ (p.1, x)) p.2)
        rw [← integral_congr_ae hcongr]
        exact hin
  have hu_sol : IsGenKruzkovEntropySolution H F u₀ u :=
    ⟨hu_mem, hu_loc, hu_init, hu_cont, h_ent⟩
  refine ⟨u, hu_sol, fun w hw_sol t ht ↦ ?_⟩
  let Bw := max B (eLpNorm (Function.uncurry w) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ))).toReal
  have hBw : 0 ≤ Bw := le_trans hB (le_max_left _ _)
  obtain ⟨Htw, hHtw_cd, hHtw_pos, hHtw_strict, hHtw_surj, hHtw_eq⟩ :=
    exists_c1_pos_bijection_extension hH hHpos Bw hBw
  let isow : ℝ ≃o ℝ := hHtw_strict.orderIsoOfSurjective Htw hHtw_surj
  let eHtw : ℝ ≃ₜ ℝ := isow.toHomeomorph
  have hHtw_symm_cd : ContDiff ℝ 1 (eHtw.symm : ℝ → ℝ) :=
    eHtw.contDiff_symm_deriv (fun x ↦ (hHtw_pos x).ne')
      (fun x ↦ (hHtw_cd.differentiable one_ne_zero x).hasDerivAt) hHtw_cd
  let Gw : ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦ EuclideanSpace.single 0 (F (eHtw.symm y))
  have hGw_cd : ContDiff ℝ 1 Gw :=
    (euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
      (hF.comp hHtw_symm_cd)
  let vw₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Htw (u₀ (euclid1Equiv.symm x))
  have hvw₀_ae : ∀ᵐ x ∂volume, |vw₀ x| ≤ max (|Htw (-Bw)|) (|Htw Bw|) := by
    have hpre := euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae hu₀_ae
    filter_upwards [hpre] with x hx
    have hmem := abs_le.mp hx
    have hB_Bw : B ≤ Bw := le_max_left _ _
    have hlo : Htw (-Bw) ≤ vw₀ x := hHtw_strict.monotone (by linarith [hmem.1, hB_Bw])
    have hhi : vw₀ x ≤ Htw Bw := hHtw_strict.monotone (by linarith [hmem.2, hB_Bw])
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Htw (-Bw)), le_max_left (|Htw (-Bw)|) (|Htw Bw|)],
      by linarith [le_abs_self (Htw Bw), le_max_right (|Htw (-Bw)|) (|Htw Bw|)]⟩
  have hvw₀_mem : MemLp vw₀ ∞ volume :=
    memLp_top_of_bound (hHtw_cd.continuous.comp_aestronglyMeasurable
      (hu₀.aestronglyMeasurable.comp_quasiMeasurePreserving
        euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving))
      (max (|Htw (-Bw)|) (|Htw Bw|))
      (hvw₀_ae.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
  have hB_le_Bw : (eLpNorm u₀ ∞ volume).toReal ≤ Bw := le_max_left _ _
  have hu_prod_Bw : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), u p.1 p.2 ∈ Icc (-Bw) Bw := by
    filter_upwards [hu_prod_bounds] with p hp
    exact ⟨by linarith [hp.1, hB_le_Bw], by linarith [hp.2, hB_le_Bw]⟩
  have hu_slice_Bw : ∀ s ≥ 0, ∀ᵐ x ∂volume, Htw (u s x) = H (u s x) := fun s hs ↦ by
    filter_upwards [euclid1Equiv.measurePreserving.quasiMeasurePreserving.ae
      (hv_slice_bounds s hs)] with x ⟨hlo, hhi⟩
    have hmem : u s x ∈ Icc (-Bw) Bw := by
      have hlo' : -B ≤ u s x := by
        change -B ≤ eHt.symm (v s (euclid1Equiv x))
        rw [← eHt.symm_apply_apply (-B)]
        exact iso.symm.monotone (show iso (-B) ≤ v s (euclid1Equiv x) from hlo)
      have hhi' : u s x ≤ B := by
        change eHt.symm (v s (euclid1Equiv x)) ≤ B
        rw [← eHt.symm_apply_apply B]
        exact iso.symm.monotone (show v s (euclid1Equiv x) ≤ iso B from hhi)
      exact ⟨by linarith [hlo', hB_le_Bw], by linarith [hhi', hB_le_Bw]⟩
    exact hHtw_eq hmem
  have hw_prod_Bw : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), w p.1 p.2 ∈ Icc (-Bw) Bw := by
    filter_upwards [memLp_top_ae_abs_le hw_sol.1] with p hp
    exact abs_le.mp (hp.trans (le_max_right _ _))
  have hw_slice_Bw : ∀ s ≥ 0, ∀ᵐ x ∂volume, w s x ∈ Icc (-Bw) Bw :=
    scalarConservation_slice_bounds hH_strict hw_sol hw_prod_Bw
  have hw_slice_eq : ∀ s ≥ 0, ∀ᵐ x ∂volume, Htw (w s x) = H (w s x) := fun s hs ↦ by
    filter_upwards [hw_slice_Bw s hs] with x hx; exact hHtw_eq hx
  have hv_kruz := scalarConservation_to_kruzkov hH hF hHpos hu₀ hB_le_Bw hHtw_cd
    hHtw_pos hHtw_strict hHtw_surj hHtw_eq hu_sol hu_prod_Bw hu_slice_Bw
  have hw_kruz := scalarConservation_to_kruzkov hH hF hHpos hu₀ hB_le_Bw hHtw_cd
    hHtw_pos hHtw_strict hHtw_surj hHtw_eq hw_sol hw_prod_Bw hw_slice_eq
  have huniq_v := kruzkov_uniqueness_ae (d := 1) le_rfl hGw_cd hvw₀_mem hw_kruz hv_kruz ht
  have hpre := euclid1Equiv.measurePreserving.quasiMeasurePreserving.ae huniq_v
  filter_upwards [hpre] with x hx
  have hlin : Htw (w t x) = Htw (u t x) := by simpa using hx
  exact hHtw_strict.injective hlin

/-- **Theorem 3.4 (Global Existence and Uniqueness of Entropy Solutions for 1D Scalar
Conservation Laws)**: For $H, F \in C^1(\mathbb{R}; \mathbb{R})$ with $\dot{H}(u) \ne 0$
everywhere and any initial datum $u_0 \in L^\infty(\mathbb{R})$, there exists a global generalized
Kružkov entropy solution $u : [0, \infty) \times \mathbb{R} \to \mathbb{R}$ to
$\partial_t H(u) + \partial_x F(u) = 0$ with $u(0) = u_0$, and any two such entropy solutions
agree almost everywhere on $\mathbb{R}$ at every time slice $t \ge 0$. -/
theorem scalarConservation_ivp_exists_unique {H F : ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 1 F) (hH' : ∀ u : ℝ, deriv H u ≠ 0)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) :
    ∃ u : ℝ → ℝ → ℝ, IsGenKruzkovEntropySolution H F u₀ u ∧
      ∀ w : ℝ → ℝ → ℝ, IsGenKruzkovEntropySolution H F u₀ w →
        ∀ t ≥ 0, w t =ᵐ[volume] u t := by
  rcases deriv_pos_or_neg_of_ne_zero hH hH' with hHpos | hHneg
  · exact scalarConservation_ivp_exists_unique_pos hH hF hHpos hu₀
  · have hHpos' : ∀ u : ℝ, 0 < deriv (-H) u := fun u ↦ by
      rw [deriv.neg]
      linarith [hHneg u]
    obtain ⟨u, hu_sol, hu_uniq⟩ :=
      scalarConservation_ivp_exists_unique_pos hH.neg hF.neg hHpos' hu₀
    refine ⟨u, isGenKruzkovEntropySolution_neg.mp hu_sol, fun w hw t ht ↦ ?_⟩
    exact hu_uniq w (isGenKruzkovEntropySolution_neg.mpr hw) t ht

/-- **Piecewise-$C^1$ Lax Shock Admissibility**: across any piecewise-$C^1$ discontinuity curve
$x = X(t)$ ($t \in I$) of a generalized Kružkov entropy solution $u$ on an open space-time domain
$D \subseteq (0, \infty) \times \mathbb{R}$ with $H, F \in C^1$, $\dot{H} \ne 0$ everywhere,
strictly increasing characteristic speed $a = \dot{F}/\dot{H}$, and distinct trace states
$u_\ell \ne u_r$, the discontinuity satisfies both the Rankine–Hugoniot jump relation (3.5) and
the Lax shock entropy condition (3.4) $a(u_r) < \dot{X}(t) < a(u_\ell)$. -/
theorem isScalarShockAt_of_satisfiesGenKruzkovEntropyOn_piecewiseC1
    {D : Set (ℝ × ℝ)} {I Ω : Set ℝ} {X : ℝ → ℝ} {uLeft uRight u : ℝ × ℝ → ℝ}
    {H F : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 1 F)
    (hH' : ∀ s : ℝ, deriv H s ≠ 0) (ha : StrictMono (scalarCharSpeed H F))
    (hu_shock : IsPiecewiseC1ShockOn D I Ω X uLeft uRight u)
    (hent : SatisfiesGenKruzkovEntropyOn D H F u) {t : ℝ} (ht : t ∈ I)
    (hne : uLeft (t, X t) ≠ uRight (t, X t)) :
    IsScalarShockAt H F (deriv X t) (uLeft (t, X t)) (uRight (t, X t)) := by
  have h_pos_case : ∀ (H₁ F₁ : ℝ → ℝ), ContDiff ℝ 1 H₁ → ContDiff ℝ 1 F₁ →
      (∀ s : ℝ, 0 < deriv H₁ s) → StrictMono (scalarCharSpeed H₁ F₁) →
      SatisfiesGenKruzkovEntropyOn D H₁ F₁ u →
      IsScalarShockAt H₁ F₁ (deriv X t) (uLeft (t, X t)) (uRight (t, X t)) := by
    intro H₁ F₁ hH₁ hF₁ hH₁pos ha₁ hent₁
    have hH₁_strict : StrictMono H₁ := strictMono_of_deriv_pos hH₁pos
    let uM := uLeft (t, X t)
    let uP := uRight (t, X t)
    have h_diss : ∀ k : ℝ, SatisfiesShockEntropyDissipation
        (fun s ↦ |H₁ s - H₁ k|) (fun s ↦ Real.sign (H₁ s - H₁ k) * (F₁ s - F₁ k))
        (deriv X t) uM uP := fun k ↦ by
      have hloc_sign : LocallyIntegrableOn
          ((fun s ↦ Real.sign (H₁ s - H₁ k) * (F₁ s - F₁ k)) ∘ u) D volume :=
        locallyIntegrableOn_sign_mul_sub_scalar hent₁.1 hent₁.2.1 (H₁ k) (F₁ k)
      refine shockEntropyDissipation_of_satisfiesLaxEntropyIneqOn_piecewiseC1 hu_shock
        (continuous_abs.comp (hH₁.continuous.sub continuous_const)).continuousOn ?_
        ⟨((hent₁.1.sub (locallyIntegrableOn_const (H₁ k))).norm),
          hloc_sign, fun φ hφ ↦ hent₁.2.2 k φ hφ⟩ ht
      have hsign_cont : Continuous (fun s ↦ Real.sign (H₁ s - H₁ k) * (F₁ s - F₁ k)) := by
        rw [continuous_iff_continuousAt]
        intro s₀
        rcases lt_trichotomy s₀ k with hlt | rfl | hgt
        · refine (ContinuousAt.const_mul (f := fun s ↦ F₁ s - F₁ k)
              (hF₁.continuous.sub continuous_const).continuousAt (-1)).congr
            (eventually_of_mem (Iio_mem_nhds hlt) fun s (hs : s < k) ↦ ?_)
          dsimp only
          rw [Real.sign_of_neg (sub_neg.mpr (hH₁_strict hs)), neg_one_mul]
        · refine Metric.tendsto_nhds.mpr fun ε hε ↦
            ((Metric.tendsto_nhds.mp (hF₁.continuous.continuousAt.tendsto)) ε hε).mono
              fun s hs ↦ ?_
          rw [Real.dist_eq] at hs
          rw [Real.dist_eq]
          change |Real.sign (H₁ s - H₁ s₀) * (F₁ s - F₁ s₀) -
            Real.sign (H₁ s₀ - H₁ s₀) * (F₁ s₀ - F₁ s₀)| < ε
          rw [sub_self, Real.sign_zero, zero_mul, sub_zero, abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (abs_real_sign_le_one_scalar (H₁ s - H₁ s₀))).trans_lt hs
        · refine (ContinuousAt.const_mul (f := fun s ↦ F₁ s - F₁ k)
              (hF₁.continuous.sub continuous_const).continuousAt 1).congr
            (eventually_of_mem (Ioi_mem_nhds hgt) fun s (hs : k < s) ↦ ?_)
          dsimp only
          rw [Real.sign_of_pos (sub_pos.mpr (hH₁_strict hs)), one_mul]
      exact hsign_cont.continuousOn
    have hlo := (satisfiesShockEntropyDissipation_iff ..).mp (h_diss (min uM uP - 1))
    have hhi := (satisfiesShockEntropyDissipation_iff ..).mp (h_diss (max uM uP + 1))
    have hposP : 0 < H₁ uP - H₁ (min uM uP - 1) :=
      sub_pos.mpr (hH₁_strict (by linarith [min_le_right uM uP]))
    have hposM : 0 < H₁ uM - H₁ (min uM uP - 1) :=
      sub_pos.mpr (hH₁_strict (by linarith [min_le_left uM uP]))
    have hnegP : H₁ uP - H₁ (max uM uP + 1) < 0 :=
      sub_neg.mpr (hH₁_strict (by linarith [le_max_right uM uP]))
    have hnegM : H₁ uM - H₁ (max uM uP + 1) < 0 :=
      sub_neg.mpr (hH₁_strict (by linarith [le_max_left uM uP]))
    rw [Real.sign_of_pos hposP, Real.sign_of_pos hposM, abs_of_pos hposP, abs_of_pos hposM] at hlo
    rw [Real.sign_of_neg hnegP, Real.sign_of_neg hnegM, abs_of_neg hnegP, abs_of_neg hnegM] at hhi
    have hrh : deriv X t * (H₁ uM - H₁ uP) = F₁ uM - F₁ uP := by linarith
    have h_mvt_le : ∀ {a b : ℝ}, a < b →
        F₁ b - F₁ a ≤ deriv X t * (H₁ b - H₁ a) →
        ∃ c ∈ Ioo a b, scalarCharSpeed H₁ F₁ c ≤ deriv X t := by
      intro a b hab hle
      obtain ⟨c, hc, hcm⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F₁ (deriv F₁) hab
        hF₁.continuous.continuousOn (fun x _ ↦ (hF₁.differentiable one_ne_zero x).hasDerivAt)
        H₁ (deriv H₁) hH₁.continuous.continuousOn
        (fun x _ ↦ (hH₁.differentiable one_ne_zero x).hasDerivAt)
      have hH_pos : 0 < H₁ b - H₁ a := sub_pos.mpr (hH₁_strict hab)
      refine ⟨c, hc, ?_⟩
      rw [scalarCharSpeed_apply, div_le_iff₀ (hH₁pos c)]
      have h1 : (F₁ b - F₁ a) * deriv H₁ c ≤ deriv X t * (H₁ b - H₁ a) * deriv H₁ c :=
        mul_le_mul_of_nonneg_right hle (hH₁pos c).le
      rw [← hcm] at h1
      exact le_of_mul_le_mul_left (by linarith) hH_pos
    have h_mvt_ge : ∀ {a b : ℝ}, a < b →
        deriv X t * (H₁ b - H₁ a) ≤ F₁ b - F₁ a →
        ∃ c ∈ Ioo a b, deriv X t ≤ scalarCharSpeed H₁ F₁ c := by
      intro a b hab hle
      obtain ⟨c, hc, hcm⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F₁ (deriv F₁) hab
        hF₁.continuous.continuousOn (fun x _ ↦ (hF₁.differentiable one_ne_zero x).hasDerivAt)
        H₁ (deriv H₁) hH₁.continuous.continuousOn
        (fun x _ ↦ (hH₁.differentiable one_ne_zero x).hasDerivAt)
      have hH_pos : 0 < H₁ b - H₁ a := sub_pos.mpr (hH₁_strict hab)
      refine ⟨c, hc, ?_⟩
      rw [scalarCharSpeed_apply, le_div_iff₀ (hH₁pos c)]
      have h1 : deriv X t * (H₁ b - H₁ a) * deriv H₁ c ≤ (F₁ b - F₁ a) * deriv H₁ c :=
        mul_le_mul_of_nonneg_right hle (hH₁pos c).le
      rw [← hcm] at h1
      exact le_of_mul_le_mul_left (by linarith) hH_pos
    have h_not_lt : ¬ uM < uP := by
      intro hlt
      obtain ⟨k, hMk, hkP⟩ := exists_between hlt
      have hk := (satisfiesShockEntropyDissipation_iff ..).mp (h_diss k)
      have hpos_Pk : 0 < H₁ uP - H₁ k := sub_pos.mpr (hH₁_strict hkP)
      have hneg_Mk : H₁ uM - H₁ k < 0 := sub_neg.mpr (hH₁_strict hMk)
      rw [Real.sign_of_pos hpos_Pk, Real.sign_of_neg hneg_Mk, abs_of_pos hpos_Pk,
        abs_of_neg hneg_Mk] at hk
      obtain ⟨c₁, hc₁, ha1⟩ := h_mvt_ge hMk (by linarith)
      obtain ⟨c₂, hc₂, ha2⟩ := h_mvt_le hkP (by linarith)
      linarith [ha₁ (lt_trans hc₁.2 hc₂.1)]
    have hgt : uP < uM := lt_of_le_of_ne (not_lt.mp h_not_lt) hne.symm
    obtain ⟨k, hPk, hkM⟩ := exists_between hgt
    have hk := (satisfiesShockEntropyDissipation_iff ..).mp (h_diss k)
    have hneg_Pk : H₁ uP - H₁ k < 0 := sub_neg.mpr (hH₁_strict hPk)
    have hpos_Mk : 0 < H₁ uM - H₁ k := sub_pos.mpr (hH₁_strict hkM)
    rw [Real.sign_of_neg hneg_Pk, Real.sign_of_pos hpos_Mk, abs_of_neg hneg_Pk,
      abs_of_pos hpos_Mk] at hk
    obtain ⟨c₁, hc₁, ha1⟩ := h_mvt_le hPk (by linarith)
    obtain ⟨c₂, hc₂, ha2⟩ := h_mvt_ge hkM (by linarith)
    rw [isScalarShockAt_iff, satisfiesScalarJumpRelation_iff, satisfiesLaxShockEntropy_iff]
    exact ⟨hrh, lt_of_lt_of_le (ha₁ hc₁.1) ha1, lt_of_le_of_lt ha2 (ha₁ hc₂.2)⟩
  rcases deriv_pos_or_neg_of_ne_zero hH hH' with hHpos | hHneg
  · exact h_pos_case H F hH hF hHpos ha hent
  · have hHpos' : ∀ s : ℝ, 0 < deriv (-H) s := fun s ↦ by
      rw [deriv.neg]
      linarith [hHneg s]
    have hspeed : ∀ s : ℝ, scalarCharSpeed (-H) (-F) s = scalarCharSpeed H F s := fun s ↦ by
      rw [scalarCharSpeed_apply, scalarCharSpeed_apply, deriv.neg, deriv.neg, neg_div_neg_eq]
    have ha' : StrictMono (scalarCharSpeed (-H) (-F)) := fun x y hxy ↦ by
      rw [hspeed x, hspeed y]; exact ha hxy
    have hshock' := h_pos_case (-H) (-F) hH.neg hF.neg hHpos' ha'
      (satisfiesGenKruzkovEntropyOn_neg.mpr hent)
    rw [isScalarShockAt_iff, satisfiesScalarJumpRelation_iff,
      satisfiesLaxShockEntropy_iff] at hshock' ⊢
    refine ⟨?_, ?_, ?_⟩
    · have hrh' := hshock'.1
      simp only [Pi.neg_apply] at hrh'
      linarith
    · simpa [hspeed] using hshock'.2.1
    · simpa [hspeed] using hshock'.2.2

/-- Corollary of piecewise-$C^1$ Lax shock admissibility specialized to global generalized Kružkov
entropy solutions `IsGenKruzkovEntropySolution`. -/
theorem isScalarShockAt_of_isGenKruzkovEntropySolution_piecewiseC1
    {D : Set (ℝ × ℝ)} {I Ω : Set ℝ} {X : ℝ → ℝ} {uLeft uRight : ℝ × ℝ → ℝ}
    {H F u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hD_sub : D ⊆ Ioi (0 : ℝ) ×ˢ univ) (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 1 F)
    (hH' : ∀ s : ℝ, deriv H s ≠ 0) (ha : StrictMono (scalarCharSpeed H F))
    (hu_shock : IsPiecewiseC1ShockOn D I Ω X uLeft uRight (Function.uncurry u))
    (hsol : IsGenKruzkovEntropySolution H F u₀ u) {t : ℝ} (ht : t ∈ I)
    (hne : uLeft (t, X t) ≠ uRight (t, X t)) :
    IsScalarShockAt H F (deriv X t) (uLeft (t, X t)) (uRight (t, X t)) := by
  have hent_D : SatisfiesGenKruzkovEntropyOn D H F (Function.uncurry u) := by
    refine ⟨hsol.2.2.2.2.1.mono_set hD_sub, hsol.2.2.2.2.2.1.mono_set hD_sub, fun k φ hφ ↦ ?_⟩
    have hφs := hφ.isSmoothCompactTestOn
    have hφ' : IsNonnegSmoothCompactTestOn (Ioi (0 : ℝ) ×ˢ univ) φ :=
      ⟨⟨hφs.contDiff, hφs.hasCompactSupport, hφs.tsupport_subset.trans hD_sub⟩, hφ.2⟩
    have h_ineq := hsol.2.2.2.2.2.2 k φ hφ'
    have h_out : ∀ p ∉ D,
        |H (Function.uncurry u p) - H k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          Real.sign (H (Function.uncurry u p) - H k) * (F (Function.uncurry u p) - F k) *
            deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := fun p hp ↦ by
      obtain ⟨hdt0, hdx0⟩ := deriv_t_x_smoothCompactTest_zero_of_notMem hφs
        (fun hm ↦ hp (hφs.tsupport_subset hm))
      simp [hdt0, hdx0]
    have h_eq : ∫ p in D,
        (|H (Function.uncurry u p) - H k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          Real.sign (H (Function.uncurry u p) - H k) * (F (Function.uncurry u p) - F k) *
            deriv (fun x ↦ φ (p.1, x)) p.2) =
        ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          (|H (Function.uncurry u p) - H k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            Real.sign (H (Function.uncurry u p) - H k) * (F (Function.uncurry u p) - F k) *
              deriv (fun x ↦ φ (p.1, x)) p.2) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_out,
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun p hp ↦ h_out p fun hm ↦ hp (hD_sub hm))]
    rwa [h_eq]
  exact isScalarShockAt_of_satisfiesGenKruzkovEntropyOn_piecewiseC1 hH hF hH' ha hu_shock
    hent_D ht hne

end ScalarConservationLaws

end Papers.arxiv_2203_06857
