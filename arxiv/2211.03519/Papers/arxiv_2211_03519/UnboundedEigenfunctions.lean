module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu Paşa, "Unbounded eigenfunctions in the
   stability problem for a three-layer flow in porous media", arXiv:2211.03519,
   https://arxiv.org/abs/2211.03519. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2211_03519.AsymptoticDispersion

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Unbounded Eigenfunctions in Three-Layer Hele-Shaw Flow

This module formalizes the high-wavenumber eigenfunction amplitude analysis, the unconditional
existence of unbounded normal-mode eigenfunctions, and the sharp asymptotic regime classification
for constant, polynomial, and bounded oscillatory modal amplitudes from Sections 3–4 of Gelu Paşa,
*Unbounded eigenfunctions in the stability problem for a three-layer flow in porous media*
(`arXiv:2211.03519v1`), under standard Lean axioms.

Along a growth-rate branch satisfying $d(k) \to 0$ as $k \to \infty$, eliminating the upstream and
downstream interface equations yields the amplitude ratio $Y(k) = -g(k) / h(k)$ and the downstream
relation $B(k) e^{-k a} = Y(k) A(k) e^{k (2 b - a)} = Y(k) (A(k) e^{k a}) e^{2 k (b - a)}$.
Headline Proposition 2 (`exists_unbounded_eigenfunction`), Case ii under $U > 0$
(`constant_amplitude_tendsto_zero_of_neg`), and non-existence of $\lim_{k \to \infty} f(a, k)$ for
bounded oscillatory modes (`exists_bounded_eigenfunction_not_tendsto`) hold without any
surface-tension ratio exclusion. Eventual high-wavenumber boundedness of $Y(k)$ requires
$T_b / T_a \ne (\mu_R - \mu) / (\mu_L + \mu)$ (`coeffRatioY_unbounded_counterexample`), while the
constant-amplitude and polynomial-amplitude blow-up subcases (Cases i and iii) require only
$T_b / T_a \ne (\mu_R + \mu) / (\mu_L + \mu)$
(`constant_amplitude_degenerate_ratio_counterexample`).

The intermediate-layer thickness analysis (Section 3, Remark 4) and joint intended-domain benchmark
are formalized in `Papers.arxiv_2211_03519.LayerThickness`.

## Main declarations

- `coeffRatioY`, `tendsto_coeffRatioY_of_tendsto_coeffD`, `eventually_abs_coeffRatioY_bounded`,
  `eventually_pos_le_abs_coeffRatioY`: the downstream amplitude ratio $Y(k) = -g(k) / h(k)$, its
  high-wavenumber limit, and sharp eventual upper and positive lower bounds.
- `neg_two_mu_mul_exp_eq`, `tendsto_neg_two_mu_mul_exp_of_bounded`, `tendsto_A_mul_exp_of_bounded`:
  upstream elimination $(-2\mu) A(k) e^{k a} = -d(k) f(a, k)$ and vanishing limit under bounded
  upstream amplitude $f(a, k)$.
- `B_mul_exp_neg_eq_coeffRatioY`, `B_mul_exp_neg_eq_coeffRatioY_mul_exp_sub`,
  `isAmplitudeSolution_of_dispersionLHS_eq_zero`: downstream elimination formulas for
  $B(k) e^{-k a}$ and explicit amplitude-pair construction from `dispersionLHS = 0`.
- `eventually_nonresonant_coeffH`, `eventually_coeffH_dispersionBranch1_ne_zero`: under the
  standing physical assumptions $0 < \mu_L < \mu < \mu_R$ and $U > 0$, finite-wavenumber
  $h$-resonance fails for all sufficiently large $k$ and $h(k)$ is eventually nonzero along
  `dispersionBranch1` without any surface-tension ratio restriction.
- `exists_unbounded_eigenfunction`, `exists_unbounded_interfaceJump_eigenfunction`: unconditional
  existence of normal-mode eigenfunctions (for both the algebraic system and the viscosity-scaled
  lateral interface jump problem) whose upstream trace $|f(a, k)|$ diverges as $k \to \infty$.
- `constant_amplitude_unbounded_of_pos`, `constant_amplitude_unbounded_minus_ten_minus_one`,
  `constant_amplitude_tendsto_zero_of_neg`,
  `constant_amplitude_tendsto_zero_minus_two_minus_three_halves`,
  `polynomial_amplitude_unbounded_of_pos`, `polynomial_amplitude_unbounded_minus_ten_minus_one`,
  `exists_bounded_eigenfunction_not_tendsto`: sharp asymptotic regime classification for constant,
  polynomial, and bounded oscillatory modal amplitudes with minimal hypotheses.
- `constant_amplitude_degenerate_ratio_counterexample`, `coeffRatioY_unbounded_counterexample`:
  explicit standing-assumption-compliant counterexamples at the degenerate surface-tension ratios
  $T_b / T_a = (\mu_R \pm \mu) / (\mu_L + \mu)$.

## Source correspondence

- Upstream boundedness elimination ( in Section 3, Proposition 2):
  `neg_two_mu_mul_exp_eq`, `tendsto_neg_two_mu_mul_exp_of_bounded`, and
  `tendsto_A_mul_exp_of_bounded`.
- Amplitude ratio $Y(k) = -g(k) / h(k)$ and downstream relations (,  in
  Section 3, Proposition 2): `coeffRatioY`, `tendsto_coeffRatioY_of_tendsto_coeffD`,
  `eventually_abs_coeffRatioY_bounded`, `B_mul_exp_neg_eq_coeffRatioY`, and
  `B_mul_exp_neg_eq_coeffRatioY_mul_exp_sub`.
- Unbounded eigenfunction existence (Section 3, Proposition 2 and Section 4 conclusions):
  `exists_unbounded_eigenfunction` and `exists_unbounded_interfaceJump_eigenfunction`.
- Constant-amplitude, polynomial-amplitude, and non-convergent subcases (Section 3, Proposition 2,
  Cases i–iii and final remark): `constant_amplitude_unbounded_of_pos`,
  `constant_amplitude_unbounded_minus_ten_minus_one`, `constant_amplitude_tendsto_zero_of_neg`,
  `constant_amplitude_tendsto_zero_minus_two_minus_three_halves`,
  `polynomial_amplitude_unbounded_of_pos`, `polynomial_amplitude_unbounded_minus_ten_minus_one`, and
  `exists_bounded_eigenfunction_not_tendsto`.

## Formalization Notes

1. **Surface-tension non-degeneracy in Section 3, Proposition 2 (`Y(k)` boundedness and Cases i,
   iii)**:
   In `arXiv:2211.03519v1`, the proof of Proposition 2 infers from – that
   $Y(k) = -g(k) / h(k)$ is bounded for large $k$, and concludes in Cases i and iii (on
   $(a, b) = (-10, -1)$ with $2 b - a = 8 > 0$) that $|B(k) e^{-k a}| \to \infty$ whenever $A(k)$ is
   a nonzero constant or polynomial. Under the paper's standing physical assumptions, two
   surface-tension ratio degeneracies can occur along the $d(k) \to 0$ dispersion branch:
   - When $T_b / T_a = (\mu_R - \mu) / (\mu_L + \mu)$, $\lim_{k \to \infty} h(k) = 0$ while
     $\lim_{k \to \infty} g(k) = 2\mu > 0$, so $|Y(k)| \to \infty$ rather than remaining bounded
     (`coeffRatioY_unbounded_counterexample`), requiring
     $T_b / T_a \ne (\mu_R - \mu) / (\mu_L + \mu)$ for boundedness of $Y(k)$
     (`eventually_abs_coeffRatioY_bounded`). Nevertheless, for $U > 0$ we have $|Y(k)| = O(k^2)$,
     so Case ii ($f(a, k) \to 0$ when $2 b - a < 0$) still holds without any surface-tension ratio
     exclusion (`constant_amplitude_tendsto_zero_of_neg`).
   - When $T_b / T_a = (\mu_R + \mu) / (\mu_L + \mu)$, $g(k)$ and $d(k)$ vanish together at order
     $O(e^{k (a - b)})$, so on $(a, b) = (-10, -1)$ with constant amplitude $A(k) = 1$,
     $B(k) e^{-k a} = O(e^{-k}) \to 0$ and $f(a, k) \to 0$ instead of diverging
     (`constant_amplitude_degenerate_ratio_counterexample`).
   Adding the single condition $T_b / T_a \ne (\mu_R + \mu) / (\mu_L + \mu)$ restores Cases i and
   iii (`constant_amplitude_unbounded_of_pos`, `polynomial_amplitude_unbounded_of_pos`), while
   headline Proposition 2 and the bounded oscillatory non-convergence claim hold unconditionally
   without any surface-tension ratio assumption (`exists_unbounded_eigenfunction`,
   `exists_bounded_eigenfunction_not_tendsto`).
-/

public section

namespace Papers.arxiv_2211_03519

/-! ### 1. Downstream Amplitude Ratio and Elimination Formulas -/

/-- Downstream modal amplitude ratio $Y(k) = -g(k) / h(k)$. -/
noncomputable def coeffRatioY (μ μR U Tb : ℝ) (σ : ℝ → ℝ) (k : ℝ) : ℝ :=
  -coeffG μ μR U Tb σ k / coeffH μ μR U Tb σ k

/-- Definitional unfolding of `coeffRatioY`. -/
theorem coeffRatioY_def (μ μR U Tb : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    coeffRatioY μ μR U Tb σ k = -coeffG μ μR U Tb σ k / coeffH μ μR U Tb σ k := by
  rfl

/-- Pointwise congruence for `coeffRatioY` when two growth-rate functions agree at $k$. -/
theorem coeffRatioY_congr_apply {μ μR U Tb : ℝ} {σ₁ σ₂ : ℝ → ℝ} {k : ℝ} (h : σ₁ k = σ₂ k) :
    coeffRatioY μ μR U Tb σ₁ k = coeffRatioY μ μR U Tb σ₂ k := by
  rw [coeffRatioY_def, coeffRatioY_def, coeffG_congr_apply h, coeffH_congr_apply h]

/-- When $d(k) \to 0$ as $k \to \infty$ with $\mu \ne 0$, $\mu_L + \mu \ne 0$, $T_a \ne 0$, and
non-resonant surface-tension ratio $T_b / T_a \ne (\mu_R - \mu) / (\mu_L + \mu)$, the amplitude
ratio $Y(k)$ converges to
$-(\mu_R + \mu - (T_b / T_a)(\mu_L + \mu)) / (\mu_R - \mu - (T_b / T_a)(\mu_L + \mu))$. -/
theorem tendsto_coeffRatioY_of_tendsto_coeffD {μL μ μR U Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hμ : μ ≠ 0) (hμLμ : μL + μ ≠ 0) (hTa : Ta ≠ 0)
    (hH_ne : Tb / Ta ≠ (μR - μ) / (μL + μ))
    (hD : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (coeffRatioY μ μR U Tb σ) Filter.atTop
      (nhds (-(μR + μ - Tb / Ta * (μL + μ)) / (μR - μ - Tb / Ta * (μL + μ)))) :=
  (tendsto_neg_coeffG_div_coeffH_of_tendsto_coeffD hμ hμLμ hTa hH_ne hD).congr fun k ↦
    (coeffRatioY_def μ μR U Tb σ k).symm

/-- Eventual high-wavenumber boundedness of $|Y(k)|$ when $d(k) \to 0$ and
$T_b / T_a \ne (\mu_R - \mu) / (\mu_L + \mu)$. -/
theorem eventually_abs_coeffRatioY_bounded {μL μ μR U Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hμ : μ ≠ 0) (hμLμ : μL + μ ≠ 0) (hTa : Ta ≠ 0)
    (hH_ne : Tb / Ta ≠ (μR - μ) / (μL + μ))
    (hD : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0)) :
    ∃ M > 0, ∀ᶠ k in Filter.atTop, |coeffRatioY μ μR U Tb σ k| ≤ M := by
  let Y0 : ℝ := -(μR + μ - Tb / Ta * (μL + μ)) / (μR - μ - Tb / Ta * (μL + μ))
  have hlim : Filter.Tendsto (fun k ↦ |coeffRatioY μ μR U Tb σ k|) Filter.atTop (nhds |Y0|) :=
    (tendsto_coeffRatioY_of_tendsto_coeffD hμ hμLμ hTa hH_ne hD).abs
  refine ⟨|Y0| + 1, by positivity, ?_⟩
  filter_upwards [hlim.eventually (Iio_mem_nhds (lt_add_one |Y0|))] with k hk
  exact hk.le

/-- Eventual uniform positive lower bound on $|Y(k)|$ and non-vanishing of $h(k)$ when $d(k) \to 0$
and $T_b / T_a$ avoids both $(\mu_R + \mu) / (\mu_L + \mu)$ and $(\mu_R - \mu) / (\mu_L + \mu)$. -/
theorem eventually_pos_le_abs_coeffRatioY {μL μ μR U Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hμ : μ ≠ 0) (hμLμ : μL + μ ≠ 0) (hTa : Ta ≠ 0)
    (hG_ne : Tb / Ta ≠ (μR + μ) / (μL + μ))
    (hH_ne : Tb / Ta ≠ (μR - μ) / (μL + μ))
    (hD : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0)) :
    ∃ m > 0, ∀ᶠ k in Filter.atTop,
      m ≤ |coeffRatioY μ μR U Tb σ k| ∧ coeffH μ μR U Tb σ k ≠ 0 := by
  have hlimG_ne : μR + μ - Tb / Ta * (μL + μ) ≠ 0 := fun h0 ↦
    hG_ne ((eq_div_iff hμLμ).2 (by linarith))
  have hlimH_ne : μR - μ - Tb / Ta * (μL + μ) ≠ 0 := fun h0 ↦
    hH_ne ((eq_div_iff hμLμ).2 (by linarith))
  let Y0 : ℝ := -(μR + μ - Tb / Ta * (μL + μ)) / (μR - μ - Tb / Ta * (μL + μ))
  have hY0_ne : Y0 ≠ 0 := div_ne_zero (neg_ne_zero.2 hlimG_ne) hlimH_ne
  have hY0_pos : 0 < |Y0| := abs_pos.2 hY0_ne
  have hlimY := (tendsto_coeffRatioY_of_tendsto_coeffD hμ hμLμ hTa hH_ne hD).abs
  have hlimH := tendsto_coeffH_of_tendsto_coeffD (μR := μR) (Tb := Tb) hμ hTa hD
  refine ⟨|Y0| / 2, half_pos hY0_pos, ?_⟩
  filter_upwards [hlimY.eventually (Ioi_mem_nhds (half_lt_self hY0_pos)),
    hlimH.eventually_ne hlimH_ne] with k hkY hkH
  exact ⟨hkY.le, hkH⟩

/-- Exact algebraic elimination at the upstream interface $x = a$: for any solution $(A, B)$ of the
algebraic stability system with $a \le b$, $(-2\mu) A e^{k a} = -d(k) f(a, k)$. -/
theorem neg_two_mu_mul_exp_eq {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k A B : ℝ}
    (hab : a ≤ b) (hamp : IsAmplitudeSolution μL μ μR U a b Ta Tb σ k A B) :
    (-2 * μ) * A * Real.exp (k * a) =
      -coeffD μL μ U Ta σ k * modalProfile a b k A B a := by
  have h1 := (isAmplitudeSolution_iff.1 hamp).1
  have hcd := coeffC_sub_coeffD μL μ U Ta σ k
  rw [modalProfile_apply_left hab]
  linear_combination h1 - A * Real.exp (k * a) * hcd

/-- If $d(k) \to 0$ as $k \to \infty$ and a family of amplitude solutions $(A(k), B(k))$ has
eventually bounded upstream trace $|f(a, k)|$, then $(-2\mu) A(k) e^{k a} \to 0$. -/
theorem tendsto_neg_two_mu_mul_exp_of_bounded {μL μ μR U a b Ta Tb : ℝ} {σ A B : ℝ → ℝ}
    (hab : a ≤ b)
    (hD : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0))
    (hamp : ∀ᶠ k in Filter.atTop, IsAmplitudeSolution μL μ μR U a b Ta Tb σ k (A k) (B k))
    (hbdd : ∃ M : ℝ, ∀ᶠ k in Filter.atTop, |modalProfile a b k (A k) (B k) a| ≤ M) :
    Filter.Tendsto (fun k ↦ (-2 * μ) * A k * Real.exp (k * a)) Filter.atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := hbdd
  let M' : ℝ := max 0 M
  have hupper : Filter.Tendsto (fun k ↦ |coeffD μL μ U Ta σ k| * M') Filter.atTop (nhds 0) := by
    simpa using hD.abs.mul (tendsto_const_nhds (x := M'))
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [hamp, hM] with k hk_amp hk_bdd
  rw [Real.norm_eq_abs, neg_two_mu_mul_exp_eq hab hk_amp, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left (hk_bdd.trans (le_max_right 0 M)) (abs_nonneg _)

/-- Nonzero-viscosity corollary of `tendsto_neg_two_mu_mul_exp_of_bounded`: when $\mu \ne 0$,
$d(k) \to 0$, and $|f(a, k)|$ is eventually bounded, $A(k) e^{k a} \to 0$ as $k \to \infty$. -/
theorem tendsto_A_mul_exp_of_bounded {μL μ μR U a b Ta Tb : ℝ} {σ A B : ℝ → ℝ}
    (hab : a ≤ b) (hμ : μ ≠ 0)
    (hD : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0))
    (hamp : ∀ᶠ k in Filter.atTop, IsAmplitudeSolution μL μ μR U a b Ta Tb σ k (A k) (B k))
    (hbdd : ∃ M : ℝ, ∀ᶠ k in Filter.atTop, |modalProfile a b k (A k) (B k) a| ≤ M) :
    Filter.Tendsto (fun k ↦ A k * Real.exp (k * a)) Filter.atTop (nhds 0) := by
  have hlim := (tendsto_neg_two_mu_mul_exp_of_bounded hab hD hamp hbdd).div_const (-2 * μ)
  have hne : -2 * μ ≠ 0 := mul_ne_zero (by norm_num) hμ
  rw [zero_div] at hlim
  exact hlim.congr fun k ↦ by
    rw [mul_assoc, mul_div_cancel_left₀ _ hne]

/-- Downstream amplitude elimination formula: whenever $(A, B)$ solves the algebraic stability
system and $h(k) \ne 0$, $B e^{-k a} = Y(k) A e^{k (2 b - a)}$. -/
theorem B_mul_exp_neg_eq_coeffRatioY {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k A B : ℝ}
    (hamp : IsAmplitudeSolution μL μ μR U a b Ta Tb σ k A B)
    (hH : coeffH μ μR U Tb σ k ≠ 0) :
    B * Real.exp (-k * a) =
      coeffRatioY μ μR U Tb σ k * A * Real.exp (k * (2 * b - a)) := by
  have h2 := (isAmplitudeSolution_iff.1 hamp).2
  have hB_exp : B * Real.exp (-k * b) =
      coeffRatioY μ μR U Tb σ k * A * Real.exp (k * b) := by
    rw [coeffRatioY_def, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hH]
    linear_combination h2
  have hexp_left : Real.exp (-k * a) = Real.exp (-k * b) * Real.exp (k * (b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have hexp_right : Real.exp (k * (2 * b - a)) = Real.exp (k * b) * Real.exp (k * (b - a)) := by
    rw [← Real.exp_add]; ring_nf
  calc
    B * Real.exp (-k * a) = (B * Real.exp (-k * b)) * Real.exp (k * (b - a)) := by
      rw [hexp_left]; ring
    _ = (coeffRatioY μ μR U Tb σ k * A * Real.exp (k * b)) * Real.exp (k * (b - a)) := by
      rw [hB_exp]
    _ = coeffRatioY μ μR U Tb σ k * A * Real.exp (k * (2 * b - a)) := by
      rw [hexp_right]; ring

/-- Factored downstream elimination formula separating $A e^{k a}$ and the thickness factor
$e^{2 k (b - a)}$: whenever $(A, B)$ solves the algebraic stability system and $h(k) \ne 0$,
$B e^{-k a} = Y(k) (A e^{k a}) e^{2 k (b - a)}$. -/
theorem B_mul_exp_neg_eq_coeffRatioY_mul_exp_sub {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k A B : ℝ}
    (hamp : IsAmplitudeSolution μL μ μR U a b Ta Tb σ k A B)
    (hH : coeffH μ μR U Tb σ k ≠ 0) :
    B * Real.exp (-k * a) =
      coeffRatioY μ μR U Tb σ k * (A * Real.exp (k * a)) * Real.exp (2 * k * (b - a)) := by
  rw [B_mul_exp_neg_eq_coeffRatioY hamp hH]
  have hexp : Real.exp (k * (2 * b - a)) = Real.exp (k * a) * Real.exp (2 * k * (b - a)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  ring

/-- Converse amplitude-pair constructor: at any wavenumber $k$ satisfying `dispersionLHS = 0` and
$h(k) \ne 0$, every upstream amplitude $A \in \mathbb{R}$ pairs with
$B = Y(k) e^{2 k b} A$ to solve `IsAmplitudeSolution`. -/
theorem isAmplitudeSolution_of_dispersionLHS_eq_zero {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k : ℝ}
    (hdisp : dispersionLHS μL μ μR U a b Ta Tb σ k = 0)
    (hH : coeffH μ μR U Tb σ k ≠ 0) (A : ℝ) :
    IsAmplitudeSolution μL μ μR U a b Ta Tb σ k A
      (coeffRatioY μ μR U Tb σ k * Real.exp (2 * k * b) * A) := by
  rw [isAmplitudeSolution_iff, coeffRatioY_def]
  rw [dispersionLHS_def] at hdisp
  refine ⟨?_, ?_⟩
  · have hexp1 : Real.exp (k * a) = Real.exp (k * (2 * b - a)) * Real.exp (2 * k * (a - b)) := by
      rw [← Real.exp_add]; ring_nf
    have hexp2 : Real.exp (2 * k * b) * Real.exp (-k * a) = Real.exp (k * (2 * b - a)) := by
      rw [← Real.exp_add]; ring_nf
    apply mul_left_cancel₀ hH
    rw [mul_zero]
    have hcalc : coeffH μ μR U Tb σ k *
        (A * Real.exp (k * a) * coeffC μL μ U Ta σ k +
          -coeffG μ μR U Tb σ k / coeffH μ μR U Tb σ k * Real.exp (2 * k * b) * A *
            Real.exp (-k * a) * coeffD μL μ U Ta σ k) =
        A * Real.exp (k * (2 * b - a)) *
          (Real.exp (2 * k * (a - b)) * coeffC μL μ U Ta σ k * coeffH μ μR U Tb σ k -
            coeffG μ μR U Tb σ k * coeffD μL μ U Ta σ k) := by
      calc
        coeffH μ μR U Tb σ k *
            (A * Real.exp (k * a) * coeffC μL μ U Ta σ k +
              -coeffG μ μR U Tb σ k / coeffH μ μR U Tb σ k * Real.exp (2 * k * b) * A *
                Real.exp (-k * a) * coeffD μL μ U Ta σ k) =
            A * Real.exp (k * a) * coeffC μL μ U Ta σ k * coeffH μ μR U Tb σ k +
              (coeffH μ μR U Tb σ k * (-coeffG μ μR U Tb σ k / coeffH μ μR U Tb σ k)) *
                (Real.exp (2 * k * b) * Real.exp (-k * a)) * A * coeffD μL μ U Ta σ k := by
          ring
        _ = A * Real.exp (k * (2 * b - a)) *
            (Real.exp (2 * k * (a - b)) * coeffC μL μ U Ta σ k * coeffH μ μR U Tb σ k -
              coeffG μ μR U Tb σ k * coeffD μL μ U Ta σ k) := by
          rw [mul_div_cancel₀ _ hH, hexp1, hexp2]; ring
    rw [hcalc, hdisp, mul_zero]
  · have hexp : Real.exp (2 * k * b) * Real.exp (-k * b) = Real.exp (k * b) := by
      rw [← Real.exp_add]; ring_nf
    calc
      A * Real.exp (k * b) * coeffG μ μR U Tb σ k +
          -coeffG μ μR U Tb σ k / coeffH μ μR U Tb σ k * Real.exp (2 * k * b) * A *
            Real.exp (-k * b) * coeffH μ μR U Tb σ k =
          A * Real.exp (k * b) * coeffG μ μR U Tb σ k +
            (-coeffG μ μR U Tb σ k / coeffH μ μR U Tb σ k * coeffH μ μR U Tb σ k) *
              (Real.exp (2 * k * b) * Real.exp (-k * b)) * A := by
        ring
      _ = 0 := by
        rw [div_mul_cancel₀ _ hH, hexp]; ring

/-- Under the standing physical inequalities $0 < \mu_L < \mu < \mu_R$ and $U > 0$, the
finite-wavenumber resonance relation $(\mu_R - \mu) E_a(k) = (\mu_L + \mu) E_b(k)$ fails for all
sufficiently large wavenumbers $k$, regardless of the surface-tension values $T_a, T_b \in
\mathbb{R}$. -/
theorem eventually_nonresonant_coeffH {μL μ μR U Ta Tb : ℝ}
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR) (hU : 0 < U) :
    ∀ᶠ k in Filter.atTop,
      (μR - μ) * edgeTermA μL μ U Ta k ≠ (μL + μ) * edgeTermB μ μR U Tb k := by
  have hμ_pos : 0 < μ := lt_trans hμL hμ
  have hμR_sub : 0 < μR - μ := sub_pos.2 hμR
  let C₁ : ℝ := 2 * μL * (μR - μ) * U
  let C₃ : ℝ := (μL + μ) * Tb - (μR - μ) * Ta
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hident : ∀ k : ℝ,
      (μR - μ) * edgeTermA μL μ U Ta k = (μL + μ) * edgeTermB μ μR U Tb k →
        k * (C₃ * k ^ 2 - C₁) = 0 := fun k hres ↦ by
    have hmul : (μR - μ) * (μ * edgeTermA μL μ U Ta k) -
        (μL + μ) * (μ * edgeTermB μ μR U Tb k) = 0 := by
      linear_combination μ * hres
    rw [mul_edgeTermA μL U Ta k hμ_pos.ne', mul_edgeTermB μR U Tb k hμ_pos.ne'] at hmul
    dsimp only [C₁, C₃]
    linear_combination hmul
  by_cases hC₃ : C₃ = 0
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with k hk hres
    have h0 := (mul_eq_zero.1 (hident k hres)).resolve_left hk.ne'
    rw [hC₃, zero_mul, zero_sub, neg_eq_zero] at h0
    exact hC₁_pos.ne' h0
  · have hC₃_abs : 0 < |C₃| := abs_pos.2 hC₃
    filter_upwards [Filter.eventually_gt_atTop (max 1 (C₁ / |C₃|))] with k hk hres
    have hk1 : 1 < k := lt_of_le_of_lt (le_max_left _ _) hk
    have hk_pos : 0 < k := lt_trans zero_lt_one hk1
    have hk_div : C₁ / |C₃| < k := lt_of_le_of_lt (le_max_right _ _) hk
    have hk_sq : k ≤ k ^ 2 := by nlinarith
    have hgt : C₁ < |C₃| * k ^ 2 := by
      have h1 : C₁ < |C₃| * k := by
        have h := (div_lt_iff₀ hC₃_abs).1 hk_div
        linarith
      nlinarith
    have h0 := sub_eq_zero.1 ((mul_eq_zero.1 (hident k hres)).resolve_left hk_pos.ne')
    have habs : |C₃| * k ^ 2 = C₁ := by
      have h := congr_arg abs h0
      rwa [abs_mul, abs_pow, abs_of_pos hk_pos, abs_of_pos hC₁_pos] at h
    linarith

/-- Under the standing physical assumptions $0 < \mu_L < \mu < \mu_R$, $U > 0$, $a < b$, and
$T_a, T_b > 0$, the downstream coefficient $h(k)$ is eventually nonzero along `dispersionBranch1`
without any surface-tension ratio restriction. -/
theorem eventually_coeffH_dispersionBranch1_ne_zero {μL μ μR U a b Ta Tb : ℝ}
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR) (hU : 0 < U)
    (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb) :
    ∀ᶠ k in Filter.atTop,
      coeffH μ μR U Tb (dispersionBranch1 μL μ μR U a b Ta Tb) k ≠ 0 := by
  have hμ_pos : 0 < μ := lt_trans hμL hμ
  filter_upwards [Filter.eventually_gt_atTop (branchThreshold μL μ μR U Ta Tb),
    eventually_nonresonant_coeffH (Ta := Ta) (Tb := Tb) hμL hμ hμR hU] with k hk hresH
  obtain ⟨hσ_ne, hdisp⟩ :=
    dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_gt hμL hμ hμR hab hTa hTb hk
  obtain ⟨hEa, hEb⟩ := edgeTerms_lt_zero_of_gt_branchThreshold hμ_pos hTa hTb hk
  have hresCG : (μR + μ) * edgeTermA μL μ U Ta k ≠ (μL - μ) * edgeTermB μ μR U Tb k := by
    have hneg : (μR + μ) * edgeTermA μL μ U Ta k < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hEa
    have hpos : 0 < (μL - μ) * edgeTermB μ μR U Tb k :=
      mul_pos_of_neg_of_neg (by linarith) hEb
    linarith
  exact (coeffs_ne_zero_of_dispersionLHS_eq_zero hdisp hμ_pos.ne' hσ_ne hresH hresCG).2.2.2

/-! ### 2. Unconditional Existence of Unbounded Normal-Mode Eigenfunctions -/

/-- Unconditional existence of unbounded eigenfunctions for the algebraic stability system: for any
viscosities $0 < \mu_L < \mu < \mu_R$, velocity $U \in \mathbb{R}$, interfaces $a < b$, and surface
tensions $T_a, T_b > 0$, there exist a continuous high-wavenumber growth-rate branch $\sigma$ on
$[K, \infty)$ ($K > 0$) and nontrivial modal amplitudes $(A(k), B(k))$ solving the algebraic
stability system, middle-layer ODE, and outer exponential decay such that
$|f(a, k)| \to +\infty$ as $k \to \infty$. -/
theorem exists_unbounded_eigenfunction {μL μ μR : ℝ}
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR) (U : ℝ)
    {a b : ℝ} (hab : a < b) {Ta Tb : ℝ} (hTa : 0 < Ta) (hTb : 0 < Tb) :
    ∃ (σ A B : ℝ → ℝ) (K : ℝ),
      0 < K ∧
      ContinuousOn σ (Set.Ici K) ∧
      (∀ k ≥ K, σ k ≠ 0 ∧ dispersionLHS μL μ μR U a b Ta Tb σ k = 0) ∧
      (∀ k ≥ K, (A k ≠ 0 ∨ B k ≠ 0) ∧
        IsAmplitudeSolution μL μ μR U a b Ta Tb σ k (A k) (B k) ∧
        IsMiddleLayerODESolution a b k (modalProfile a b k (A k) (B k)) ∧
        IsOuterDecayProfile a b k (modalProfile a b k (A k) (B k))) ∧
      Filter.Tendsto (fun k ↦ |modalProfile a b k (A k) (B k) a|) Filter.atTop Filter.atTop := by
  have hμ_pos : 0 < μ := lt_trans hμL hμ
  let σ : ℝ → ℝ := dispersionBranch1 μL μ μR U a b Ta Tb
  let K : ℝ := branchThreshold μL μ μR U Ta Tb + 1
  let A : ℝ → ℝ := fun k ↦ -coeffD μL μ U Ta σ k * Real.exp (k * (2 * b - 3 * a))
  let B : ℝ → ℝ := fun k ↦ coeffC μL μ U Ta σ k * Real.exp (k * (2 * b - a))
  have hK_pos : 0 < K := by
    have h1 := one_le_branchThreshold μL μ μR U Ta Tb
    dsimp only [K]; linarith
  refine ⟨σ, A, B, K, hK_pos,
    continuousOn_dispersionBranch1 hμL hμ hμR hab hTa hTb, ?_, ?_, ?_⟩
  · intro k hk
    have hgt : branchThreshold μL μ μR U Ta Tb < k := by dsimp only [K] at hk; linarith
    exact dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_gt hμL hμ hμR hab hTa hTb hgt
  · intro k hk
    have hgt : branchThreshold μL μ μR U Ta Tb < k := by dsimp only [K] at hk; linarith
    have hdisp :=
      (dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_gt hμL hμ hμR hab hTa hTb hgt).2
    refine ⟨?_, ?_, isMiddleLayerODESolution_modalProfile a b k (A k) (B k),
      isOuterDecayProfile_modalProfile hab.le k (A k) (B k)⟩
    · by_contra! hzero
      rcases hzero with ⟨hA0, hB0⟩
      have hD0 : coeffD μL μ U Ta σ k = 0 := by
        have hmul : -coeffD μL μ U Ta σ k = 0 :=
          (mul_eq_zero.1 hA0).resolve_right (Real.exp_ne_zero _)
        linarith
      have hC0 : coeffC μL μ U Ta σ k = 0 :=
        (mul_eq_zero.1 hB0).resolve_right (Real.exp_ne_zero _)
      have hsub := coeffC_sub_coeffD μL μ U Ta σ k
      rw [hC0, hD0] at hsub
      linarith
    · rw [isAmplitudeSolution_iff]
      rw [dispersionLHS_def] at hdisp
      refine ⟨?_, ?_⟩
      · have he1 : Real.exp (k * (2 * b - 3 * a)) * Real.exp (k * a) =
            Real.exp (2 * k * (b - a)) := by
          rw [← Real.exp_add]; ring_nf
        have he2 : Real.exp (k * (2 * b - a)) * Real.exp (-k * a) =
            Real.exp (2 * k * (b - a)) := by
          rw [← Real.exp_add]; ring_nf
        dsimp only [A, B]
        calc
          -coeffD μL μ U Ta σ k * Real.exp (k * (2 * b - 3 * a)) * Real.exp (k * a) *
                coeffC μL μ U Ta σ k +
              coeffC μL μ U Ta σ k * Real.exp (k * (2 * b - a)) * Real.exp (-k * a) *
                coeffD μL μ U Ta σ k =
              -coeffD μL μ U Ta σ k * (Real.exp (k * (2 * b - 3 * a)) * Real.exp (k * a)) *
                coeffC μL μ U Ta σ k +
              coeffC μL μ U Ta σ k * (Real.exp (k * (2 * b - a)) * Real.exp (-k * a)) *
                coeffD μL μ U Ta σ k := by
            ring
          _ = 0 := by
            rw [he1, he2]; ring
      · have he1 : Real.exp (k * (2 * b - 3 * a)) * Real.exp (k * b) =
            Real.exp (3 * k * (b - a)) := by
          rw [← Real.exp_add]; ring_nf
        have he2 : Real.exp (k * (2 * b - a)) * Real.exp (-k * b) =
            Real.exp (3 * k * (b - a)) * Real.exp (2 * k * (a - b)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        dsimp only [A, B]
        calc
          -coeffD μL μ U Ta σ k * Real.exp (k * (2 * b - 3 * a)) * Real.exp (k * b) *
                coeffG μ μR U Tb σ k +
              coeffC μL μ U Ta σ k * Real.exp (k * (2 * b - a)) * Real.exp (-k * b) *
                coeffH μ μR U Tb σ k =
              -coeffD μL μ U Ta σ k * (Real.exp (k * (2 * b - 3 * a)) * Real.exp (k * b)) *
                coeffG μ μR U Tb σ k +
              coeffC μL μ U Ta σ k * (Real.exp (k * (2 * b - a)) * Real.exp (-k * b)) *
                coeffH μ μR U Tb σ k := by
            ring
          _ = Real.exp (3 * k * (b - a)) *
                (Real.exp (2 * k * (a - b)) * coeffC μL μ U Ta σ k * coeffH μ μR U Tb σ k -
                  coeffG μ μR U Tb σ k * coeffD μL μ U Ta σ k) := by
            rw [he1, he2]; ring
          _ = 0 := by
            rw [hdisp, mul_zero]
  · have hlin : Filter.Tendsto (fun k : ℝ ↦ (2 * (b - a)) * k) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) Filter.tendsto_id
    have hexp : Filter.Tendsto (fun k : ℝ ↦ (2 * μ) * Real.exp ((2 * (b - a)) * k))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) (Real.tendsto_exp_atTop.comp hlin)
    refine hexp.congr fun k ↦ ?_
    dsimp only [Function.comp_apply, A, B]
    rw [modalProfile_apply_left hab.le]
    have he1 : Real.exp (k * (2 * b - 3 * a)) * Real.exp (k * a) =
        Real.exp ((2 * (b - a)) * k) := by
      rw [← Real.exp_add]; ring_nf
    have he2 : Real.exp (k * (2 * b - a)) * Real.exp (-k * a) =
        Real.exp ((2 * (b - a)) * k) := by
      rw [← Real.exp_add]; ring_nf
    have hval : -coeffD μL μ U Ta σ k * Real.exp (k * (2 * b - 3 * a)) * Real.exp (k * a) +
        coeffC μL μ U Ta σ k * Real.exp (k * (2 * b - a)) * Real.exp (-k * a) =
        (coeffC μL μ U Ta σ k - coeffD μL μ U Ta σ k) * Real.exp ((2 * (b - a)) * k) := by
      calc
        -coeffD μL μ U Ta σ k * Real.exp (k * (2 * b - 3 * a)) * Real.exp (k * a) +
            coeffC μL μ U Ta σ k * Real.exp (k * (2 * b - a)) * Real.exp (-k * a) =
            -coeffD μL μ U Ta σ k * (Real.exp (k * (2 * b - 3 * a)) * Real.exp (k * a)) +
            coeffC μL μ U Ta σ k * (Real.exp (k * (2 * b - a)) * Real.exp (-k * a)) := by
          ring
        _ = (coeffC μL μ U Ta σ k - coeffD μL μ U Ta σ k) * Real.exp ((2 * (b - a)) * k) := by
          rw [he1, he2]; ring
    rw [hval, coeffC_sub_coeffD, abs_mul, abs_of_neg (by linarith : -2 * μ < 0),
      abs_of_pos (Real.exp_pos _)]
    ring

/-- Unconditional existence of unbounded eigenfunctions solving the differential boundary-value
problem with lateral interface jump conditions: for any $0 < \mu_L < \mu < \mu_R$,
$U \in \mathbb{R}$, $a < b$, and $T_a, T_b > 0$, rescaling the growth-rate branch by $\mu$ yields
nontrivial global normal-mode profiles satisfying the middle-layer ODE, outer exponential decay,
and both lateral interface jump conditions while $|f(a, k)| \to +\infty$ as $k \to \infty$. -/
theorem exists_unbounded_interfaceJump_eigenfunction {μL μ μR : ℝ}
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR) (U : ℝ)
    {a b : ℝ} (hab : a < b) {Ta Tb : ℝ} (hTa : 0 < Ta) (hTb : 0 < Tb) :
    ∃ (σ A B : ℝ → ℝ) (K : ℝ),
      0 < K ∧
      ContinuousOn σ (Set.Ici K) ∧
      (∀ k ≥ K, σ k ≠ 0 ∧ (A k ≠ 0 ∨ B k ≠ 0) ∧
        IsMiddleLayerODESolution a b k (modalProfile a b k (A k) (B k)) ∧
        IsOuterDecayProfile a b k (modalProfile a b k (A k) (B k)) ∧
        IsInterfaceJumpSolution μL μ μR U a b Ta Tb k (σ k) (modalProfile a b k (A k) (B k))) ∧
      Filter.Tendsto (fun k ↦ |modalProfile a b k (A k) (B k) a|) Filter.atTop Filter.atTop := by
  have hμ_pos : 0 < μ := lt_trans hμL hμ
  obtain ⟨σ₀, A, B, K, hK_pos, hσ₀_cont, hσ₀_disp, hAB_sol, hunbdd⟩ :=
    exists_unbounded_eigenfunction hμL hμ hμR U hab hTa hTb
  let σ : ℝ → ℝ := fun k ↦ μ * σ₀ k
  refine ⟨σ, A, B, K, hK_pos, continuousOn_const.mul hσ₀_cont, ?_, hunbdd⟩
  intro k hk
  have hk_pos : 0 < k := lt_of_lt_of_le hK_pos hk
  have hσ_ne : σ k ≠ 0 := mul_ne_zero hμ_pos.ne' (hσ₀_disp k hk).1
  obtain ⟨hAB_ne, hamp, hode, hout⟩ := hAB_sol k hk
  refine ⟨hσ_ne, hAB_ne, hode, hout, ?_⟩
  rw [isInterfaceJumpSolution_modalProfile_iff (σ := σ) hab hk_pos hμ_pos.ne' hσ_ne]
  have hscale : (fun q ↦ σ q / μ) = σ₀ := by
    ext q
    exact mul_div_cancel_left₀ (σ₀ q) hμ_pos.ne'
  rwa [hscale]

/-! ### 3. Constant, Polynomial, and Oscillatory Amplitude Regimes -/

private lemma tendsto_abs_sum_atTop_of_tendsto_zero {f g : ℝ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0))
    (hg : Filter.Tendsto (fun k ↦ |g k|) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k ↦ |f k + g k|) Filter.atTop Filter.atTop := by
  have hdiff : Filter.Tendsto (fun k ↦ |g k| - |f k|) Filter.atTop Filter.atTop :=
    hg.atTop_add hf.abs.neg
  refine Filter.tendsto_atTop_mono (fun k ↦ ?_) hdiff
  have htri := abs_sub_abs_le_abs_sub (g k) (-f k)
  rw [abs_neg, sub_neg_eq_add, add_comm] at htri
  exact htri

private lemma not_eventually_abs_le_of_tendsto_atTop {f : ℝ → ℝ}
    (hf : Filter.Tendsto (fun k ↦ |f k|) Filter.atTop Filter.atTop) :
    ¬ ∃ M : ℝ, ∀ᶠ k in Filter.atTop, |f k| ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨k, hk1, hk2⟩ := (hM.and (hf.eventually_gt_atTop M)).exists
  linarith

private lemma tendsto_exp_mul_of_lt_zero {c : ℝ} (hc : c < 0) :
    Filter.Tendsto (fun k : ℝ ↦ Real.exp (k * c)) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun k : ℝ ↦ c * k) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg hc Filter.tendsto_id
  exact (Real.tendsto_exp_atBot.comp hlin).congr fun k ↦ by
    dsimp only [Function.comp_apply]; ring_nf

private lemma tendsto_eval_mul_exp_of_lt_zero (P : Polynomial ℝ) {a : ℝ} (ha : a < 0) :
    Filter.Tendsto (fun k ↦ P.eval k * Real.exp (k * a)) Filter.atTop (nhds 0) := by
  induction P using Polynomial.induction_on' with
  | monomial n c =>
    have hneg_pos : 0 < -a := neg_pos.2 ha
    have hu : Filter.Tendsto (fun k : ℝ ↦ (-a) * k) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hneg_pos Filter.tendsto_id
    have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hu
    have hmul := (tendsto_const_nhds (x := c / (-a) ^ n)).mul hpow
    rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Polynomial.eval_monomial, mul_pow]
    have hpow_ne : (-a) ^ n ≠ 0 := pow_ne_zero n hneg_pos.ne'
    have hexp : Real.exp (-((-a) * k)) = Real.exp (k * a) := by ring_nf
    rw [hexp]
    field_simp [hpow_ne]
  | add p q hp hq =>
    simpa [Polynomial.eval_add, add_mul] using hp.add hq

private lemma eventually_pos_le_abs_eval {P : Polynomial ℝ} (hP : P ≠ 0) :
    ∃ c > 0, ∀ᶠ k in Filter.atTop, c ≤ |P.eval k| := by
  rcases lt_or_ge 0 P.degree with hdeg | hdeg
  · exact ⟨1, zero_lt_one, (P.abs_tendsto_atTop hdeg).eventually_ge_atTop 1⟩
  · refine ⟨|P.coeff 0|, abs_pos.2 fun h0 ↦ hP ?_, Filter.Eventually.of_forall fun k ↦ ?_⟩
    · rw [Polynomial.eq_C_of_degree_le_zero hdeg, h0, map_zero]
    · have heval := congr_arg (Polynomial.eval k) (Polynomial.eq_C_of_degree_le_zero hdeg)
      rw [Polynomial.eval_C] at heval
      rw [heval]

private lemma tendsto_abs_B_mul_exp_neg_atTop {μL μ μR U a b Ta Tb : ℝ} {σ A B : ℝ → ℝ}
    (h2ba : 0 < 2 * b - a) (hμ : 0 < μ) (hμLμ : 0 < μL + μ) (hTa : 0 < Ta)
    (hG_ne : Tb / Ta ≠ (μR + μ) / (μL + μ))
    (hA_lb : ∃ c > 0, ∀ᶠ k in Filter.atTop, c ≤ |A k|)
    (hd : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0))
    (hamp : ∀ᶠ k in Filter.atTop, IsAmplitudeSolution μL μ μR U a b Ta Tb σ k (A k) (B k)) :
    Filter.Tendsto (fun k ↦ |B k * Real.exp (-k * a)|) Filter.atTop Filter.atTop := by
  obtain ⟨c, hc_pos, hc⟩ := hA_lb
  let g₀ : ℝ := μR + μ - Tb / Ta * (μL + μ)
  let h₀ : ℝ := μR - μ - Tb / Ta * (μL + μ)
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦
    hG_ne ((eq_div_iff hμLμ.ne').2 (by dsimp only [g₀] at h0; linarith))
  have hg₀_pos : 0 < |g₀| := abs_pos.2 hg₀_ne
  have hh₀_pos : 0 < |h₀| + 1 := by positivity
  have hg_lim := (tendsto_coeffG_of_tendsto_coeffD (μR := μR) (Tb := Tb) hμ.ne' hTa.ne' hd).abs
  have hh_lim := (tendsto_coeffH_of_tendsto_coeffD (μR := μR) (Tb := Tb) hμ.ne' hTa.ne' hd).abs
  have hg_ev : ∀ᶠ k in Filter.atTop, |g₀| / 2 ≤ |coeffG μ μR U Tb σ k| := by
    filter_upwards [hg_lim.eventually (Ioi_mem_nhds (half_lt_self hg₀_pos))] with k hk
    exact hk.le
  have hh_ev : ∀ᶠ k in Filter.atTop, |coeffH μ μR U Tb σ k| ≤ |h₀| + 1 := by
    filter_upwards [hh_lim.eventually (Iio_mem_nhds (lt_add_one |h₀|))] with k hk
    exact hk.le
  have hlin : Filter.Tendsto (fun k : ℝ ↦ (2 * b - a) * k) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop h2ba Filter.tendsto_id
  have hexp : Filter.Tendsto
      (fun k : ℝ ↦ ((|g₀| / 2 * c / (|h₀| + 1)) * Real.exp ((2 * b - a) * k)))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) (Real.tendsto_exp_atTop.comp hlin)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hexp
  filter_upwards [hamp, hc, hg_ev, hh_ev] with k hk_amp hk_c hk_g hk_h
  have h2 := (isAmplitudeSolution_iff.1 hk_amp).2
  have he1 : Real.exp (-k * a) = Real.exp (-k * b) * Real.exp (k * (b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp ((2 * b - a) * k) = Real.exp (k * b) * Real.exp (k * (b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have hrel : (B k * Real.exp (-k * a)) * coeffH μ μR U Tb σ k =
      -(A k * Real.exp ((2 * b - a) * k) * coeffG μ μR U Tb σ k) := by
    rw [he1, he2]
    linear_combination Real.exp (k * (b - a)) * h2
  have habs : |B k * Real.exp (-k * a)| * |coeffH μ μR U Tb σ k| =
      |A k| * Real.exp ((2 * b - a) * k) * |coeffG μ μR U Tb σ k| := by
    calc
      |B k * Real.exp (-k * a)| * |coeffH μ μR U Tb σ k| =
          |(B k * Real.exp (-k * a)) * coeffH μ μR U Tb σ k| := (abs_mul _ _).symm
      _ = |-(A k * Real.exp ((2 * b - a) * k) * coeffG μ μR U Tb σ k)| := by rw [hrel]
      _ = |A k| * Real.exp ((2 * b - a) * k) * |coeffG μ μR U Tb σ k| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hh₀_pos]
  have hlow : (|g₀| / 2 * c) * Real.exp ((2 * b - a) * k) ≤
      |A k| * Real.exp ((2 * b - a) * k) * |coeffG μ μR U Tb σ k| := by
    have hgc : |g₀| / 2 * c ≤ |A k| * |coeffG μ μR U Tb σ k| := by
      have hmul := mul_le_mul hk_g hk_c hc_pos.le (abs_nonneg _)
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right hgc (Real.exp_pos ((2 * b - a) * k)).le
    linarith
  have hup : |B k * Real.exp (-k * a)| * |coeffH μ μR U Tb σ k| ≤
      |B k * Real.exp (-k * a)| * (|h₀| + 1) :=
    mul_le_mul_of_nonneg_left hk_h (abs_nonneg _)
  linarith

/-- Constant-amplitude high-wavenumber blow-up when $2 b - a > 0$: under $a < b \le 0$,
$0 < 2 b - a$, $\mu > 0$, $\mu_L + \mu > 0$, $T_a > 0$, the single surface-tension condition
$T_b / T_a \ne (\mu_R + \mu) / (\mu_L + \mu)$, $D \ne 0$, and $d(k) \to 0$, any family of amplitude
solutions $(D, B(k))$ satisfies $D e^{k a} \to 0$, $|B(k) e^{-k a}| \to +\infty$, and
$|f(a, k)| \to +\infty$ (hence $f(a, k)$ is not eventually bounded). -/
theorem constant_amplitude_unbounded_of_pos {μL μ μR U a b Ta Tb D : ℝ} {σ B : ℝ → ℝ}
    (hab : a < b) (hb : b ≤ 0) (h2ba : 0 < 2 * b - a)
    (hμ : 0 < μ) (hμLμ : 0 < μL + μ) (hTa : 0 < Ta)
    (hG_ne : Tb / Ta ≠ (μR + μ) / (μL + μ))
    (hD_ne : D ≠ 0)
    (hd : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0))
    (hamp : ∀ᶠ k in Filter.atTop, IsAmplitudeSolution μL μ μR U a b Ta Tb σ k D (B k)) :
    Filter.Tendsto (fun k ↦ D * Real.exp (k * a)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ |B k * Real.exp (-k * a)|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k ↦ |modalProfile a b k D (B k) a|) Filter.atTop Filter.atTop ∧
      ¬ ∃ M : ℝ, ∀ᶠ k in Filter.atTop, |modalProfile a b k D (B k) a| ≤ M := by
  have ha : a < 0 := lt_of_lt_of_le hab hb
  have hA_lim : Filter.Tendsto (fun k ↦ D * Real.exp (k * a)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := D)).mul (tendsto_exp_mul_of_lt_zero ha)
  have hB_lim : Filter.Tendsto (fun k ↦ |B k * Real.exp (-k * a)|) Filter.atTop Filter.atTop :=
    tendsto_abs_B_mul_exp_neg_atTop h2ba hμ hμLμ hTa hG_ne
      ⟨|D|, abs_pos.2 hD_ne, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩ hd hamp
  have hmod_lim :
      Filter.Tendsto (fun k ↦ |modalProfile a b k D (B k) a|) Filter.atTop Filter.atTop :=
    (tendsto_abs_sum_atTop_of_tendsto_zero hA_lim hB_lim).congr fun k ↦ by
      rw [modalProfile_apply_left hab.le]
  exact ⟨hA_lim, hB_lim, hmod_lim, not_eventually_abs_le_of_tendsto_atTop hmod_lim⟩

/-- Concrete specialization of `constant_amplitude_unbounded_of_pos` on the interval
$(a, b) = (-10, -1)$ ($2 b - a = 8 > 0$) along `dispersionBranch1` under $U > 0$ and the sole
surface-tension condition $T_b / T_a \ne (\mu_R + \mu) / (\mu_L + \mu)$. -/
theorem constant_amplitude_unbounded_minus_ten_minus_one {μL μ μR U : ℝ}
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR) (hU : 0 < U)
    {Ta Tb : ℝ} (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hG_ne : Tb / Ta ≠ (μR + μ) / (μL + μ))
    {D : ℝ} (hD_ne : D ≠ 0) :
    let σ := dispersionBranch1 μL μ μR U (-10) (-1) Ta Tb
    let B := fun k ↦ coeffRatioY μ μR U Tb σ k * Real.exp (-2 * k) * D
    (∀ᶠ k in Filter.atTop, IsAmplitudeSolution μL μ μR U (-10) (-1) Ta Tb σ k D (B k)) ∧
      Filter.Tendsto (fun k ↦ D * Real.exp (k * (-10))) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ |B k * Real.exp (-k * (-10))|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k ↦ |modalProfile (-10) (-1) k D (B k) (-10)|) Filter.atTop Filter.atTop ∧
      ¬ ∃ M : ℝ, ∀ᶠ k in Filter.atTop, |modalProfile (-10) (-1) k D (B k) (-10)| ≤ M := by
  intro σ B
  have hμ_pos : 0 < μ := lt_trans hμL hμ
  have hμLμ_pos : 0 < μL + μ := by linarith
  have hab : (-10 : ℝ) < -1 := by norm_num
  have hd : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0) :=
    tendsto_coeffD_dispersionBranch1 hμ_pos hab hTa hTb
  have hH_ev := eventually_coeffH_dispersionBranch1_ne_zero hμL hμ hμR hU hab hTa hTb
  have hamp : ∀ᶠ k in Filter.atTop, IsAmplitudeSolution μL μ μR U (-10) (-1) Ta Tb σ k D (B k) := by
    filter_upwards [Filter.eventually_gt_atTop (branchThreshold μL μ μR U Ta Tb), hH_ev]
      with k hk_gt hk_H
    have hdisp :=
      (dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_gt hμL hμ hμR hab hTa hTb hk_gt).2
    have hsol := isAmplitudeSolution_of_dispersionLHS_eq_zero hdisp hk_H D
    have hexp : Real.exp (2 * k * (-1 : ℝ)) = Real.exp (-2 * k) := by ring_nf
    rwa [hexp] at hsol
  exact ⟨hamp, constant_amplitude_unbounded_of_pos hab (by norm_num) (by norm_num)
    hμ_pos hμLμ_pos hTa hG_ne hD_ne hd hamp⟩

/-- Constant-amplitude high-wavenumber decay when $2 b - a < 0$: under the standing physical
assumptions $0 < \mu_L < \mu < \mu_R$, $U > 0$, $a < b$, $2 b - a < 0$, $T_a > 0$, and
$d(k) \to 0$ (with no surface-tension ratio restriction), any family of amplitude solutions
$(D, B(k))$ satisfies $D e^{k a} \to 0$, $B(k) e^{-k a} \to 0$, and $f(a, k) \to 0$ as
$k \to \infty$. -/
theorem constant_amplitude_tendsto_zero_of_neg {μL μ μR U a b Ta Tb : ℝ} (D : ℝ) {σ B : ℝ → ℝ}
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR) (hU : 0 < U)
    (hab : a < b) (h2ba : 2 * b - a < 0) (hTa : 0 < Ta)
    (hd : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0))
    (hamp : ∀ᶠ k in Filter.atTop, IsAmplitudeSolution μL μ μR U a b Ta Tb σ k D (B k)) :
    Filter.Tendsto (fun k ↦ D * Real.exp (k * a)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ B k * Real.exp (-k * a)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ modalProfile a b k D (B k) a) Filter.atTop (nhds 0) := by
  have hμ_pos : 0 < μ := lt_trans hμL hμ
  have hμLμ_pos : 0 < μL + μ := by linarith
  have ha : a < 0 := by linarith
  have hA_lim : Filter.Tendsto (fun k ↦ D * Real.exp (k * a)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := D)).mul (tendsto_exp_mul_of_lt_zero ha)
  have hB_lim : Filter.Tendsto (fun k ↦ B k * Real.exp (-k * a)) Filter.atTop (nhds 0) := by
    by_cases hD0 : D = 0
    · subst hD0
      have hσ_ev : ∀ᶠ k in Filter.atTop, σ k ≠ 0 := by
        filter_upwards [hd.eventually_ne (by linarith : (0 : ℝ) ≠ μL + μ)] with k hk hσ0
        apply hk.symm
        rw [coeffD_def, hσ0, div_zero, sub_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hamp, hσ_ev,
        eventually_nonresonant_coeffH (Ta := Ta) (Tb := Tb) hμL hμ hμR hU]
        with k hk_amp hk_σ hresH
      by_contra hne
      have hB_ne : B k ≠ 0 := fun hB0 ↦ hne (by rw [hB0, zero_mul])
      have h1 := (isAmplitudeSolution_iff.1 hk_amp).1
      rw [zero_mul, zero_mul, zero_add] at h1
      have hD_zero : coeffD μL μ U Ta σ k = 0 :=
        (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hB_ne (Real.exp_ne_zero _))
      exact hresH (resonance_of_coeffD_eq_zero hk_amp (Or.inr hB_ne) hμ_pos.ne' hk_σ hD_zero).2.2
    · by_cases hH_ne : Tb / Ta ≠ (μR - μ) / (μL + μ)
      · have hlimH_ne : μR - μ - Tb / Ta * (μL + μ) ≠ 0 := fun h0 ↦
          hH_ne ((eq_div_iff hμLμ_pos.ne').2 (by linarith))
        have hY_lim := tendsto_coeffRatioY_of_tendsto_coeffD
          (μR := μR) (Tb := Tb) hμ_pos.ne' hμLμ_pos.ne' hTa.ne' hH_ne hd
        have hH_ev := (tendsto_coeffH_of_tendsto_coeffD (μR := μR) (Tb := Tb)
          hμ_pos.ne' hTa.ne' hd).eventually_ne hlimH_ne
        have hprod := (hY_lim.mul (tendsto_const_nhds (x := D))).mul
          (tendsto_exp_mul_of_lt_zero h2ba)
        rw [mul_zero] at hprod
        refine hprod.congr' ?_
        filter_upwards [hamp, hH_ev] with k hk_amp hk_H
        exact (B_mul_exp_neg_eq_coeffRatioY hk_amp hk_H).symm
      · push Not at hH_ne
        let r₀ : ℝ := (μR - μ) / (μL + μ)
        have hμR_sub : 0 < μR - μ := sub_pos.2 hμR
        have hTb_eq : Tb = r₀ * Ta := by
          dsimp only [r₀]; rw [← hH_ne, div_mul_cancel₀ _ hTa.ne']
        have hr₀_mul : r₀ * (μL + μ) = μR - μ := div_mul_cancel₀ _ hμLμ_pos.ne'
        let C₁ : ℝ := 2 * μL * (μR - μ) * U / ((μL + μ) * μ)
        have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
        let C₂ : ℝ := C₁ * μ / Ta * (μL + μ)
        have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
        have hEb_sub : ∀ k : ℝ,
            edgeTermB μ μR U Tb k - r₀ * edgeTermA μL μ U Ta k = C₁ * k := fun k ↦ by
          rw [edgeTermB_def, edgeTermA_def, hTb_eq]
          dsimp only [C₁, r₀]
          field_simp [hμ_pos.ne', hμLμ_pos.ne']
          ring
        have hH_sub : ∀ k : ℝ,
            coeffH μ μR U Tb σ k - r₀ * coeffD μL μ U Ta σ k = -(C₁ * k) / σ k := fun k ↦ by
          rw [coeffH_def, coeffD_def]
          have hlin : (μR - μ - edgeTermB μ μR U Tb k / σ k) -
              r₀ * (μL + μ - edgeTermA μL μ U Ta k / σ k) =
              ((μR - μ) - r₀ * (μL + μ)) -
                (edgeTermB μ μR U Tb k - r₀ * edgeTermA μL μ U Ta k) / σ k := by ring
          rw [hlin, hr₀_mul, sub_self, zero_sub, hEb_sub]
          ring
        have hEa_cube : Filter.Tendsto (fun k : ℝ ↦ edgeTermA μL μ U Ta k / k ^ 3)
            Filter.atTop (nhds (-Ta / μ)) := by
          have hinv2 : Filter.Tendsto (fun k : ℝ ↦ k⁻¹ * k⁻¹) Filter.atTop (nhds 0) := by
            simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
          have hraw := (((tendsto_const_nhds (x := (μ - μL) * U)).mul hinv2).sub
            (tendsto_const_nhds (x := Ta))).div_const μ
          have hval : ((μ - μL) * U * 0 - Ta) / μ = -Ta / μ := by ring
          rw [hval] at hraw
          refine hraw.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with k hk
          rw [edgeTermA_def]
          field_simp [hk.ne']
        have hstep3 : Filter.Tendsto
            (fun k ↦ k ^ 2 * (coeffH μ μR U Tb σ k - r₀ * coeffD μL μ U Ta σ k))
            Filter.atTop (nhds C₂) := by
          have hden_ne : -Ta / μ ≠ 0 := div_ne_zero (neg_ne_zero.2 hTa.ne') hμ_pos.ne'
          have hq1 := (tendsto_const_nhds (x := -C₁)).div hEa_cube hden_ne
          have hq1_val : -C₁ / (-Ta / μ) = C₁ * μ / Ta := by
            field_simp [hTa.ne', hμ_pos.ne']
          rw [hq1_val] at hq1
          have hprod := hq1.mul (tendsto_edgeTermA_div_of_tendsto_coeffD hd)
          refine hprod.congr' ?_
          filter_upwards [eventually_edgeTermA_ne_zero (μL := μL) (U := U) hμ_pos.ne' hTa.ne']
            with k hEa
          simp only [Pi.div_apply]
          rw [div_div_eq_mul_div, div_mul_div_cancel₀ hEa, hH_sub]
          ring
        have hg_lim : Filter.Tendsto (coeffG μ μR U Tb σ) Filter.atTop (nhds (2 * μ)) := by
          have h := tendsto_coeffG_of_tendsto_coeffD (μR := μR) (Tb := Tb) hμ_pos.ne' hTa.ne' hd
          have hval : μR + μ - Tb / Ta * (μL + μ) = 2 * μ := by
            rw [hH_ne, div_mul_cancel₀ _ hμLμ_pos.ne']; ring
          rwa [hval] at h
        have hh_lim : Filter.Tendsto (coeffH μ μR U Tb σ) Filter.atTop (nhds 0) := by
          have h := tendsto_coeffH_of_tendsto_coeffD (μR := μR) (Tb := Tb) hμ_pos.ne' hTa.ne' hd
          have hval : μR - μ - Tb / Ta * (μL + μ) = 0 := by
            rw [hH_ne, div_mul_cancel₀ _ hμLμ_pos.ne']; ring
          rwa [hval] at h
        have hc_lim := tendsto_coeffC_of_tendsto_coeffD hd
        have hg_bounds : ∀ᶠ k in Filter.atTop,
            μ ≤ |coeffG μ μR U Tb σ k| ∧ |coeffG μ μR U Tb σ k| ≤ 3 * μ := by
          have habs2μ : |2 * μ| = 2 * μ := abs_of_pos (by linarith)
          filter_upwards [hg_lim.abs.eventually
            (Ioo_mem_nhds (by rw [habs2μ]; linarith : μ < |2 * μ|)
              (by rw [habs2μ]; linarith : |2 * μ| < 3 * μ))]
            with k hk
          exact ⟨hk.1.le, hk.2.le⟩
        have hc_le : ∀ᶠ k in Filter.atTop, |coeffC μL μ U Ta σ k| ≤ 3 * μ := by
          filter_upwards [hc_lim.abs.eventually
            (Iio_mem_nhds (by rw [abs_of_neg (by linarith : -2 * μ < 0)]; linarith :
              |-2 * μ| < 3 * μ))]
            with k hk
          exact hk.le
        have hh_le : ∀ᶠ k in Filter.atTop, |coeffH μ μR U Tb σ k| ≤ 1 := by
          filter_upwards [hh_lim.abs.eventually
            (Iio_mem_nhds (by rw [abs_zero]; exact zero_lt_one : |(0 : ℝ)| < 1))] with k hk
          exact hk.le
        have hk2D_lim : Filter.Tendsto (fun k ↦ k ^ 2 * coeffD μL μ U Ta σ k)
            Filter.atTop (nhds 0) := by
          have hup : Filter.Tendsto
              (fun k ↦ (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2).eval k *
                Real.exp (k * (2 * (a - b))))
              Filter.atTop (nhds 0) :=
            tendsto_eval_mul_exp_of_lt_zero _ (by linarith)
          refine squeeze_zero_norm' ?_ hup
          filter_upwards [hamp, hg_bounds, hc_le, hh_le] with k hk_amp ⟨hg_ge, _⟩ hck hhk
          have hdisp : dispersionLHS μL μ μR U a b Ta Tb σ k = 0 :=
            (exists_nontrivial_isAmplitudeSolution_iff μL μ μR U a b Ta Tb σ k).1
              ⟨D, B k, Or.inl hD0, hk_amp⟩
          rw [dispersionLHS_def] at hdisp
          have hgd_eq : |coeffG μ μR U Tb σ k| * |coeffD μL μ U Ta σ k| =
              Real.exp (2 * k * (a - b)) * |coeffC μL μ U Ta σ k| * |coeffH μ μR U Tb σ k| := by
            have hid : coeffG μ μR U Tb σ k * coeffD μL μ U Ta σ k =
                Real.exp (2 * k * (a - b)) * coeffC μL μ U Ta σ k * coeffH μ μR U Tb σ k := by
              linarith
            have habs := congr_arg abs hid
            rwa [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)] at habs
          have hD_le : |coeffD μL μ U Ta σ k| ≤ 3 * Real.exp (2 * k * (a - b)) := by
            have h1 : μ * |coeffD μL μ U Ta σ k| ≤
                |coeffG μ μR U Tb σ k| * |coeffD μL μ U Ta σ k| :=
              mul_le_mul_of_nonneg_right hg_ge (abs_nonneg _)
            have h2 : |coeffC μL μ U Ta σ k| * |coeffH μ μR U Tb σ k| ≤ 3 * μ := by
              have hmul := mul_le_mul hck hhk (abs_nonneg _) (by positivity)
              linarith
            have h3 : Real.exp (2 * k * (a - b)) * |coeffC μL μ U Ta σ k| *
                |coeffH μ μR U Tb σ k| ≤ Real.exp (2 * k * (a - b)) * (3 * μ) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
            nlinarith
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          have hexp : Real.exp (2 * k * (a - b)) = Real.exp (k * (2 * (a - b))) := by ring_nf
          rw [hexp] at hD_le
          have hmul := mul_le_mul_of_nonneg_left hD_le (sq_nonneg k)
          linarith
        have hk2H_lim : Filter.Tendsto (fun k ↦ k ^ 2 * coeffH μ μR U Tb σ k)
            Filter.atTop (nhds C₂) := by
          have hsum := hstep3.add ((tendsto_const_nhds (x := r₀)).mul hk2D_lim)
          have hval : C₂ + r₀ * 0 = C₂ := by ring
          rw [hval] at hsum
          exact hsum.congr fun k ↦ by ring
        have hk2H_ge : ∀ᶠ k in Filter.atTop, C₂ / 2 ≤ k ^ 2 * |coeffH μ μR U Tb σ k| := by
          filter_upwards [hk2H_lim.abs.eventually
            (Ioi_mem_nhds (by rw [abs_of_pos hC₂_pos]; exact half_lt_self hC₂_pos))] with k hk
          rw [abs_mul, abs_pow, sq_abs] at hk
          exact hk.le
        have hB_up : Filter.Tendsto
            (fun k ↦ (Polynomial.C (6 * μ / C₂ * |D|) * Polynomial.X ^ 2).eval k *
              Real.exp (k * (2 * b - a)))
            Filter.atTop (nhds 0) :=
          tendsto_eval_mul_exp_of_lt_zero _ h2ba
        refine squeeze_zero_norm' ?_ hB_up
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hamp, hg_bounds, hk2H_ge]
          with k hk0 hk_amp ⟨_, hg_le⟩ hk2H
        have hH_pos : 0 < |coeffH μ μR U Tb σ k| := by
          by_contra hle
          have h0 : |coeffH μ μR U Tb σ k| = 0 := le_antisymm (not_lt.1 hle) (abs_nonneg _)
          rw [h0, mul_zero] at hk2H
          linarith
        have hY_le : |coeffRatioY μ μR U Tb σ k| ≤ 6 * μ / C₂ * k ^ 2 := by
          rw [coeffRatioY_def, abs_div, abs_neg, div_le_iff₀ hH_pos]
          have h1 : C₂ * |coeffG μ μR U Tb σ k| ≤ 3 * μ * C₂ :=
            by nlinarith
          have h2 : 3 * μ * C₂ ≤ 6 * μ * (k ^ 2 * |coeffH μ μR U Tb σ k|) :=
            by nlinarith
          have h3 : C₂ * |coeffG μ μR U Tb σ k| ≤
              C₂ * (6 * μ / C₂ * k ^ 2 * |coeffH μ μR U Tb σ k|) := by
            have hsimp : C₂ * (6 * μ / C₂ * k ^ 2 * |coeffH μ μR U Tb σ k|) =
                6 * μ * (k ^ 2 * |coeffH μ μR U Tb σ k|) := by
              field_simp [hC₂_pos.ne']
            linarith
          exact le_of_mul_le_mul_left h3 hC₂_pos
        rw [Real.norm_eq_abs, B_mul_exp_neg_eq_coeffRatioY hk_amp (abs_pos.1 hH_pos),
          abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hmulD : |coeffRatioY μ μR U Tb σ k| * |D| ≤ 6 * μ / C₂ * |D| * k ^ 2 := by
          have h := mul_le_mul_of_nonneg_right hY_le (abs_nonneg D)
          linarith
        exact mul_le_mul_of_nonneg_right hmulD (Real.exp_pos _).le
  have hmod_lim : Filter.Tendsto (fun k ↦ modalProfile a b k D (B k) a) Filter.atTop (nhds 0) := by
    have hsum := hA_lim.add hB_lim
    rw [add_zero] at hsum
    exact hsum.congr fun k ↦ (modalProfile_apply_left hab.le k D (B k)).symm
  exact ⟨hA_lim, hB_lim, hmod_lim⟩

/-- Concrete specialization of `constant_amplitude_tendsto_zero_of_neg` on the interval
$(a, b) = (-2, -3 / 2)$ ($2 b - a = -1 < 0$) along `dispersionBranch1` under only the standing
physical assumptions (with zero surface-tension ratio exclusions). -/
theorem constant_amplitude_tendsto_zero_minus_two_minus_three_halves {μL μ μR U : ℝ}
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR) (hU : 0 < U) (D : ℝ)
    {Ta Tb : ℝ} (hTa : 0 < Ta) (hTb : 0 < Tb) :
    let σ := dispersionBranch1 μL μ μR U (-2) (-3 / 2) Ta Tb
    let B := fun k ↦ coeffRatioY μ μR U Tb σ k * Real.exp (-3 * k) * D
    (∀ᶠ k in Filter.atTop, IsAmplitudeSolution μL μ μR U (-2) (-3 / 2) Ta Tb σ k D (B k)) ∧
      Filter.Tendsto (fun k ↦ D * Real.exp (k * (-2))) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ B k * Real.exp (-k * (-2))) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ modalProfile (-2) (-3 / 2) k D (B k) (-2))
        Filter.atTop (nhds 0) := by
  intro σ B
  have hμ_pos : 0 < μ := lt_trans hμL hμ
  have hab : (-2 : ℝ) < -3 / 2 := by norm_num
  have hd : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0) :=
    tendsto_coeffD_dispersionBranch1 hμ_pos hab hTa hTb
  have hH_ev := eventually_coeffH_dispersionBranch1_ne_zero hμL hμ hμR hU hab hTa hTb
  have hamp :
      ∀ᶠ k in Filter.atTop, IsAmplitudeSolution μL μ μR U (-2) (-3 / 2) Ta Tb σ k D (B k) := by
    filter_upwards [Filter.eventually_gt_atTop (branchThreshold μL μ μR U Ta Tb), hH_ev]
      with k hk_gt hk_H
    have hdisp :=
      (dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_gt hμL hμ hμR hab hTa hTb hk_gt).2
    have hsol := isAmplitudeSolution_of_dispersionLHS_eq_zero hdisp hk_H D
    have hexp : Real.exp (2 * k * (-3 / 2 : ℝ)) = Real.exp (-3 * k) := by ring_nf
    rwa [hexp] at hsol
  exact ⟨hamp, constant_amplitude_tendsto_zero_of_neg D hμL hμ hμR hU hab (by norm_num)
    hTa hd hamp⟩

/-- Polynomial-amplitude high-wavenumber blow-up when $2 b - a > 0$: for every nonzero polynomial
$P \in \mathbb{R}[X]$, under $a < b \le 0$, $0 < 2 b - a$, $\mu > 0$, $\mu_L + \mu > 0$, $T_a > 0$,
the single surface-tension condition $T_b / T_a \ne (\mu_R + \mu) / (\mu_L + \mu)$, and
$d(k) \to 0$, any family of amplitude solutions $(P(k), B(k))$ satisfies $P(k) e^{k a} \to 0$,
$|B(k) e^{-k a}| \to +\infty$, and $|f(a, k)| \to +\infty$ (hence $f(a, k)$ is not eventually
bounded). -/
theorem polynomial_amplitude_unbounded_of_pos {μL μ μR U a b Ta Tb : ℝ}
    {P : Polynomial ℝ} {σ B : ℝ → ℝ}
    (hab : a < b) (hb : b ≤ 0) (h2ba : 0 < 2 * b - a)
    (hμ : 0 < μ) (hμLμ : 0 < μL + μ) (hTa : 0 < Ta)
    (hG_ne : Tb / Ta ≠ (μR + μ) / (μL + μ))
    (hP : P ≠ 0)
    (hd : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0))
    (hamp : ∀ᶠ k in Filter.atTop,
      IsAmplitudeSolution μL μ μR U a b Ta Tb σ k (P.eval k) (B k)) :
    Filter.Tendsto (fun k ↦ P.eval k * Real.exp (k * a)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ |B k * Real.exp (-k * a)|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k ↦ |modalProfile a b k (P.eval k) (B k) a|)
        Filter.atTop Filter.atTop ∧
      ¬ ∃ M : ℝ, ∀ᶠ k in Filter.atTop, |modalProfile a b k (P.eval k) (B k) a| ≤ M := by
  have ha : a < 0 := lt_of_lt_of_le hab hb
  have hA_lim : Filter.Tendsto (fun k ↦ P.eval k * Real.exp (k * a)) Filter.atTop (nhds 0) :=
    tendsto_eval_mul_exp_of_lt_zero P ha
  have hB_lim : Filter.Tendsto (fun k ↦ |B k * Real.exp (-k * a)|) Filter.atTop Filter.atTop :=
    tendsto_abs_B_mul_exp_neg_atTop h2ba hμ hμLμ hTa hG_ne
      (eventually_pos_le_abs_eval hP) hd hamp
  have hmod_lim : Filter.Tendsto
      (fun k ↦ |modalProfile a b k (P.eval k) (B k) a|) Filter.atTop Filter.atTop :=
    (tendsto_abs_sum_atTop_of_tendsto_zero hA_lim hB_lim).congr fun k ↦ by
      rw [modalProfile_apply_left hab.le]
  exact ⟨hA_lim, hB_lim, hmod_lim, not_eventually_abs_le_of_tendsto_atTop hmod_lim⟩

/-- Concrete specialization of `polynomial_amplitude_unbounded_of_pos` on the interval
$(a, b) = (-10, -1)$ ($2 b - a = 8 > 0$) along `dispersionBranch1` under $U > 0$ and the sole
surface-tension condition $T_b / T_a \ne (\mu_R + \mu) / (\mu_L + \mu)$. -/
theorem polynomial_amplitude_unbounded_minus_ten_minus_one {μL μ μR U : ℝ}
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR) (hU : 0 < U)
    {Ta Tb : ℝ} (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hG_ne : Tb / Ta ≠ (μR + μ) / (μL + μ))
    {P : Polynomial ℝ} (hP : P ≠ 0) :
    let σ := dispersionBranch1 μL μ μR U (-10) (-1) Ta Tb
    let B := fun k ↦ coeffRatioY μ μR U Tb σ k * Real.exp (-2 * k) * P.eval k
    (∀ᶠ k in Filter.atTop,
      IsAmplitudeSolution μL μ μR U (-10) (-1) Ta Tb σ k (P.eval k) (B k)) ∧
      Filter.Tendsto (fun k ↦ P.eval k * Real.exp (k * (-10))) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ |B k * Real.exp (-k * (-10))|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k ↦ |modalProfile (-10) (-1) k (P.eval k) (B k) (-10)|)
        Filter.atTop Filter.atTop ∧
      ¬ ∃ M : ℝ, ∀ᶠ k in Filter.atTop,
        |modalProfile (-10) (-1) k (P.eval k) (B k) (-10)| ≤ M := by
  intro σ B
  have hμ_pos : 0 < μ := lt_trans hμL hμ
  have hμLμ_pos : 0 < μL + μ := by linarith
  have hab : (-10 : ℝ) < -1 := by norm_num
  have hd : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0) :=
    tendsto_coeffD_dispersionBranch1 hμ_pos hab hTa hTb
  have hH_ev := eventually_coeffH_dispersionBranch1_ne_zero hμL hμ hμR hU hab hTa hTb
  have hamp : ∀ᶠ k in Filter.atTop,
      IsAmplitudeSolution μL μ μR U (-10) (-1) Ta Tb σ k (P.eval k) (B k) := by
    filter_upwards [Filter.eventually_gt_atTop (branchThreshold μL μ μR U Ta Tb), hH_ev]
      with k hk_gt hk_H
    have hdisp :=
      (dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_gt hμL hμ hμR hab hTa hTb hk_gt).2
    have hsol := isAmplitudeSolution_of_dispersionLHS_eq_zero hdisp hk_H (P.eval k)
    have hexp : Real.exp (2 * k * (-1 : ℝ)) = Real.exp (-2 * k) := by ring_nf
    rwa [hexp] at hsol
  exact ⟨hamp, polynomial_amplitude_unbounded_of_pos hab (by norm_num) (by norm_num)
    hμ_pos hμLμ_pos hTa hG_ne hP hd hamp⟩

/-- Unconditional existence of bounded oscillatory normal-mode eigenfunctions whose high-wavenumber
upstream trace $\lim_{k \to \infty} f(a, k)$ does not exist: for any $0 < \mu_L < \mu < \mu_R$,
$U \in \mathbb{R}$, $a < b$, and $T_a, T_b > 0$ (with zero surface-tension ratio hypotheses),
scaling the canonical dispersion-branch mode along `dispersionBranch1` by $2 + \sin(\pi k / 2)$
produces nontrivial eigenfunctions with $|f(a, k)| \le 6 \mu$ whose upstream trace oscillates
between $-4\mu$ and $-6\mu$ and therefore fails to converge as $k \to \infty$. -/
theorem exists_bounded_eigenfunction_not_tendsto {μL μ μR : ℝ}
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR) (U : ℝ)
    {a b : ℝ} (hab : a < b) {Ta Tb : ℝ} (hTa : 0 < Ta) (hTb : 0 < Tb) :
    let σ := dispersionBranch1 μL μ μR U a b Ta Tb
    ∃ A B : ℝ → ℝ,
      (∀ᶠ k in Filter.atTop, (A k ≠ 0 ∨ B k ≠ 0) ∧
        IsAmplitudeSolution μL μ μR U a b Ta Tb σ k (A k) (B k) ∧
        IsMiddleLayerODESolution a b k (modalProfile a b k (A k) (B k)) ∧
        IsOuterDecayProfile a b k (modalProfile a b k (A k) (B k))) ∧
      (∃ M > 0, ∀ᶠ k in Filter.atTop, |modalProfile a b k (A k) (B k) a| ≤ M) ∧
      ¬ ∃ L : ℝ,
        Filter.Tendsto (fun k ↦ modalProfile a b k (A k) (B k) a) Filter.atTop (nhds L) := by
  intro σ
  have hμ_pos : 0 < μ := lt_trans hμL hμ
  let s : ℝ → ℝ := fun k ↦ 2 + Real.sin (Real.pi * k / 2)
  let A : ℝ → ℝ := fun k ↦ -s k * coeffD μL μ U Ta σ k * Real.exp (-k * a)
  let B : ℝ → ℝ := fun k ↦ s k * coeffC μL μ U Ta σ k * Real.exp (k * a)
  have hs_bounds : ∀ k : ℝ, 1 ≤ s k ∧ s k ≤ 3 := fun k ↦
    ⟨by dsimp only [s]; linarith [Real.neg_one_le_sin (Real.pi * k / 2)],
      by dsimp only [s]; linarith [Real.sin_le_one (Real.pi * k / 2)]⟩
  have hmod_eq : ∀ k : ℝ, modalProfile a b k (A k) (B k) a = -2 * μ * s k := fun k ↦ by
    rw [modalProfile_apply_left hab.le]
    have he1 : Real.exp (-k * a) * Real.exp (k * a) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have he2 : Real.exp (k * a) * Real.exp (-k * a) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    have hcd := coeffC_sub_coeffD μL μ U Ta σ k
    dsimp only [A, B]
    calc
      -s k * coeffD μL μ U Ta σ k * Real.exp (-k * a) * Real.exp (k * a) +
          s k * coeffC μL μ U Ta σ k * Real.exp (k * a) * Real.exp (-k * a) =
          -s k * coeffD μL μ U Ta σ k * (Real.exp (-k * a) * Real.exp (k * a)) +
          s k * coeffC μL μ U Ta σ k * (Real.exp (k * a) * Real.exp (-k * a)) := by
        ring
      _ = s k * (coeffC μL μ U Ta σ k - coeffD μL μ U Ta σ k) := by
        rw [he1, he2]; ring
      _ = -2 * μ * s k := by
        rw [hcd]; ring
  refine ⟨A, B, ?_, ?_, ?_⟩
  · filter_upwards [Filter.eventually_gt_atTop (branchThreshold μL μ μR U Ta Tb)] with k hk_gt
    have hdisp :=
      (dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_gt hμL hμ hμR hab hTa hTb hk_gt).2
    refine ⟨?_, ?_, isMiddleLayerODESolution_modalProfile a b k (A k) (B k),
      isOuterDecayProfile_modalProfile hab.le k (A k) (B k)⟩
    · by_contra! hzero
      rcases hzero with ⟨hA0, hB0⟩
      have hm := hmod_eq k
      rw [modalProfile_apply_left hab.le, hA0, hB0, zero_mul, zero_mul, add_zero] at hm
      have hs1 := (hs_bounds k).1
      nlinarith
    · rw [isAmplitudeSolution_iff]
      rw [dispersionLHS_def] at hdisp
      refine ⟨?_, ?_⟩
      · have he1 : Real.exp (-k * a) * Real.exp (k * a) = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        have he2 : Real.exp (k * a) * Real.exp (-k * a) = 1 := by
          rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
        dsimp only [A, B]
        calc
          -s k * coeffD μL μ U Ta σ k * Real.exp (-k * a) * Real.exp (k * a) *
                coeffC μL μ U Ta σ k +
              s k * coeffC μL μ U Ta σ k * Real.exp (k * a) * Real.exp (-k * a) *
                coeffD μL μ U Ta σ k =
              -s k * coeffD μL μ U Ta σ k * (Real.exp (-k * a) * Real.exp (k * a)) *
                coeffC μL μ U Ta σ k +
              s k * coeffC μL μ U Ta σ k * (Real.exp (k * a) * Real.exp (-k * a)) *
                coeffD μL μ U Ta σ k := by
            ring
          _ = 0 := by
            rw [he1, he2]; ring
      · have he1 : Real.exp (-k * a) * Real.exp (k * b) = Real.exp (k * (b - a)) := by
          rw [← Real.exp_add]; ring_nf
        have he2 : Real.exp (k * a) * Real.exp (-k * b) =
            Real.exp (k * (b - a)) * Real.exp (2 * k * (a - b)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        dsimp only [A, B]
        calc
          -s k * coeffD μL μ U Ta σ k * Real.exp (-k * a) * Real.exp (k * b) *
                coeffG μ μR U Tb σ k +
              s k * coeffC μL μ U Ta σ k * Real.exp (k * a) * Real.exp (-k * b) *
                coeffH μ μR U Tb σ k =
              -s k * coeffD μL μ U Ta σ k * (Real.exp (-k * a) * Real.exp (k * b)) *
                coeffG μ μR U Tb σ k +
              s k * coeffC μL μ U Ta σ k * (Real.exp (k * a) * Real.exp (-k * b)) *
                coeffH μ μR U Tb σ k := by
            ring
          _ = s k * Real.exp (k * (b - a)) *
                (Real.exp (2 * k * (a - b)) * coeffC μL μ U Ta σ k * coeffH μ μR U Tb σ k -
                  coeffG μ μR U Tb σ k * coeffD μL μ U Ta σ k) := by
            rw [he1, he2]; ring
          _ = 0 := by
            rw [hdisp, mul_zero]
  · refine ⟨6 * μ, by positivity, Filter.Eventually.of_forall fun k ↦ ?_⟩
    rw [hmod_eq k, abs_mul, abs_of_neg (by linarith : -2 * μ < 0),
      abs_of_nonneg (le_trans zero_le_one (hs_bounds k).1)]
    have hs3 := (hs_bounds k).2
    nlinarith
  · rintro ⟨L, hL⟩
    let u : ℕ → ℝ := fun n ↦ 4 * (n : ℝ)
    let v : ℕ → ℝ := fun n ↦ 4 * (n : ℝ) + 1
    have hu_top : Filter.Tendsto u Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    have hv_top : Filter.Tendsto v Filter.atTop Filter.atTop :=
      hu_top.atTop_add tendsto_const_nhds
    have hu_lim : Filter.Tendsto (fun n ↦ modalProfile a b (u n) (A (u n)) (B (u n)) a)
        Filter.atTop (nhds (-4 * μ)) := by
      refine (tendsto_const_nhds (x := -4 * μ)).congr fun n ↦ ?_
      rw [hmod_eq (u n)]
      dsimp only [s, u]
      have hang : Real.pi * (4 * (n : ℝ)) / 2 = 0 + (n : ℝ) * (2 * Real.pi) := by ring
      rw [hang, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
      ring
    have hv_lim : Filter.Tendsto (fun n ↦ modalProfile a b (v n) (A (v n)) (B (v n)) a)
        Filter.atTop (nhds (-6 * μ)) := by
      refine (tendsto_const_nhds (x := -6 * μ)).congr fun n ↦ ?_
      rw [hmod_eq (v n)]
      dsimp only [s, v]
      have hang : Real.pi * (4 * (n : ℝ) + 1) / 2 = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
        ring
      rw [hang, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
      ring
    have hL4 : L = -4 * μ := tendsto_nhds_unique (hL.comp hu_top) hu_lim
    have hL6 : L = -6 * μ := tendsto_nhds_unique (hL.comp hv_top) hv_lim
    linarith

/-! ### 4. Degenerate Surface-Tension Ratio Counterexamples -/

/-- Standing-assumption-compliant counterexample at the degenerate surface-tension ratio
$T_b / T_a = (\mu_R + \mu) / (\mu_L + \mu)$: on
$(\mu_L, \mu, \mu_R, U, a, b, T_a, T_b) = (1, 2, 4, 1, -10, -1, 1, 2)$ (where $2 b - a = 8 > 0$
and $T_b / T_a = 2 = (4 + 2) / (1 + 2)$), along `dispersionBranch1` with constant upstream
amplitude $A(k) = 1$, both $B(k) e^{-k (-10)} \to 0$ and $f(-10, k) \to 0$ as $k \to \infty$
rather than diverging. -/
theorem constant_amplitude_degenerate_ratio_counterexample :
    let σ := dispersionBranch1 1 2 4 1 (-10) (-1) 1 2
    let B := fun k ↦ coeffRatioY 2 4 1 2 σ k * Real.exp (-2 * k)
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 4 ∧ (-10 : ℝ) < -1 ∧ (-1 : ℝ) ≤ 0 ∧
      (0 : ℝ) < 2 * (-1 : ℝ) - (-10) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2) ∧
    (2 : ℝ) / 1 = (4 + 2) / (1 + 2) ∧
    Filter.Tendsto (coeffD 1 2 1 1 σ) Filter.atTop (nhds 0) ∧
    (∀ᶠ k in Filter.atTop, σ k ≠ 0 ∧
      dispersionLHS 1 2 4 1 (-10) (-1) 1 2 σ k = 0 ∧
      IsAmplitudeSolution 1 2 4 1 (-10) (-1) 1 2 σ k 1 (B k)) ∧
    Filter.Tendsto (fun k ↦ B k * Real.exp (-k * (-10))) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ modalProfile (-10) (-1) k 1 (B k) (-10)) Filter.atTop (nhds 0) := by
  intro σ B
  have hab : (-10 : ℝ) < -1 := by norm_num
  have hd : Filter.Tendsto (coeffD 1 2 1 1 σ) Filter.atTop (nhds 0) :=
    tendsto_coeffD_dispersionBranch1 (by norm_num) hab (by norm_num) (by norm_num)
  have hc : Filter.Tendsto (coeffC 1 2 1 1 σ) Filter.atTop (nhds (-4)) := by
    have h := tendsto_coeffC_of_tendsto_coeffD hd
    norm_num at h; exact h
  have hh : Filter.Tendsto (coeffH 2 4 1 2 σ) Filter.atTop (nhds (-4)) := by
    have h := tendsto_coeffH_of_tendsto_coeffD (μR := 4) (Tb := 2) (by norm_num) (by norm_num) hd
    have hval : (4 : ℝ) - 2 - 2 / 1 * (1 + 2) = -4 := by norm_num
    rwa [hval] at h
  have hG_eq_two_D : ∀ k : ℝ, coeffG 2 4 1 2 σ k = 2 * coeffD 1 2 1 1 σ k := fun k ↦ by
    have hEb : edgeTermB 2 4 1 2 k = 2 * edgeTermA 1 2 1 1 k := by
      rw [edgeTermB_def, edgeTermA_def]; ring
    rw [coeffG_def, coeffD_def, hEb]; ring
  have hc_abs : ∀ᶠ k in Filter.atTop, |coeffC 1 2 1 1 σ k| ≤ 8 := by
    filter_upwards [hc.abs.eventually (Iio_mem_nhds (by norm_num : |(-4 : ℝ)| < 8))] with k hk
    exact hk.le
  have hh_bounds : ∀ᶠ k in Filter.atTop, 2 ≤ |coeffH 2 4 1 2 σ k| ∧ |coeffH 2 4 1 2 σ k| ≤ 8 := by
    filter_upwards [hh.abs.eventually (Ioo_mem_nhds (by norm_num : (2 : ℝ) < |(-4 : ℝ)|)
      (by norm_num : |(-4 : ℝ)| < 8))] with k hk
    exact ⟨hk.1.le, hk.2.le⟩
  have hev_sol : ∀ᶠ k in Filter.atTop, σ k ≠ 0 ∧
      dispersionLHS 1 2 4 1 (-10) (-1) 1 2 σ k = 0 ∧
      IsAmplitudeSolution 1 2 4 1 (-10) (-1) 1 2 σ k 1 (B k) := by
    filter_upwards [Filter.eventually_gt_atTop (branchThreshold 1 2 4 1 1 2), hh_bounds]
      with k hk_gt ⟨hk_H_ge, _⟩
    obtain ⟨hσ_ne, hdisp⟩ := dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_gt
      (by norm_num) (by norm_num) (by norm_num) hab (by norm_num) (by norm_num) hk_gt
    have hH_ne : coeffH 2 4 1 2 σ k ≠ 0 := abs_pos.1 (by linarith)
    have hsol := isAmplitudeSolution_of_dispersionLHS_eq_zero hdisp hH_ne 1
    have hexp : Real.exp (2 * k * (-1 : ℝ)) = Real.exp (-2 * k) := by ring_nf
    rw [hexp, mul_one] at hsol
    exact ⟨hσ_ne, hdisp, hsol⟩
  have hB_zero : Filter.Tendsto (fun k ↦ B k * Real.exp (-k * (-10))) Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun k : ℝ ↦ 6 * Real.exp (k * (-1))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (6 : ℝ))).mul
        (tendsto_exp_mul_of_lt_zero (by norm_num : (-1 : ℝ) < 0))
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [hev_sol, hc_abs, hh_bounds] with k ⟨_, hdisp, _⟩ hc_le ⟨hh_ge, hh_le⟩
    rw [dispersionLHS_def, hG_eq_two_D k] at hdisp
    have hexp18 : Real.exp (2 * k * (-10 - -1 : ℝ)) = Real.exp (-18 * k) := by ring_nf
    rw [hexp18] at hdisp
    have hsq_eq : 2 * |coeffD 1 2 1 1 σ k| ^ 2 =
        Real.exp (-18 * k) * |coeffC 1 2 1 1 σ k| * |coeffH 2 4 1 2 σ k| := by
      have hid : 2 * coeffD 1 2 1 1 σ k ^ 2 =
          Real.exp (-18 * k) * coeffC 1 2 1 1 σ k * coeffH 2 4 1 2 σ k := by linarith
      have habs := congr_arg abs hid
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
        abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)] at habs
    have hCH_le : |coeffC 1 2 1 1 σ k| * |coeffH 2 4 1 2 σ k| ≤ 64 := by
      have hmul := mul_le_mul hc_le hh_le (abs_nonneg _) (by norm_num)
      linarith
    have hsq_le : |coeffD 1 2 1 1 σ k| ^ 2 ≤ (6 * Real.exp (-9 * k)) ^ 2 := by
      have hexp_sq : Real.exp (-18 * k) = Real.exp (-9 * k) ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      have h1 : 2 * |coeffD 1 2 1 1 σ k| ^ 2 ≤ Real.exp (-18 * k) * 64 := by
        rw [hsq_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left hCH_le (Real.exp_pos _).le
      rw [hexp_sq] at h1
      nlinarith [Real.exp_pos (-9 * k)]
    have hD_le : |coeffD 1 2 1 1 σ k| ≤ 6 * Real.exp (-9 * k) := by
      have hpos6 : 0 < 6 * Real.exp (-9 * k) := mul_pos (by norm_num) (Real.exp_pos _)
      nlinarith [abs_nonneg (coeffD 1 2 1 1 σ k), hpos6, hsq_le]
    have hY_le : |coeffRatioY 2 4 1 2 σ k| ≤ 6 * Real.exp (-9 * k) := by
      rw [coeffRatioY_def, hG_eq_two_D k, abs_div, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by linarith)]
      have hmul := mul_le_mul hD_le hh_ge (by norm_num) (by positivity)
      linarith
    dsimp only [B]
    have hexp_prod : Real.exp (-2 * k) * Real.exp (-k * (-10)) = Real.exp (8 * k) := by
      rw [← Real.exp_add]; ring_nf
    have hexp_fin : Real.exp (-9 * k) * Real.exp (8 * k) = Real.exp (k * (-1)) := by
      rw [← Real.exp_add]; ring_nf
    rw [Real.norm_eq_abs, mul_assoc, hexp_prod, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |coeffRatioY 2 4 1 2 σ k| * Real.exp (8 * k) ≤
          (6 * Real.exp (-9 * k)) * Real.exp (8 * k) :=
        mul_le_mul_of_nonneg_right hY_le (Real.exp_pos _).le
      _ = 6 * Real.exp (k * (-1)) := by rw [mul_assoc, hexp_fin]
  have hmod_zero :
      Filter.Tendsto (fun k ↦ modalProfile (-10) (-1) k 1 (B k) (-10)) Filter.atTop (nhds 0) := by
    have hA_zero : Filter.Tendsto (fun k : ℝ ↦ 1 * Real.exp (k * (-10))) Filter.atTop (nhds 0) := by
      simpa using tendsto_exp_mul_of_lt_zero (by norm_num : (-10 : ℝ) < 0)
    have hsum := hA_zero.add hB_zero
    rw [add_zero] at hsum
    exact hsum.congr fun k ↦ (modalProfile_apply_left hab.le k 1 (B k)).symm
  exact ⟨by norm_num, by norm_num, hd, hev_sol, hB_zero, hmod_zero⟩

/-- Standing-assumption-compliant counterexample to high-wavenumber boundedness of $Y(k)$ at the
degenerate surface-tension ratio $T_b / T_a = (\mu_R - \mu) / (\mu_L + \mu)$: on
$(\mu_L, \mu, \mu_R, U, a, b, T_a, T_b) = (1, 2, 5, 1, -2, -3 / 2, 1, 1)$ (where $2 b - a = -1 < 0$
and $T_b / T_a = 1 = (5 - 2) / (1 + 2)$), `dispersionBranch1` satisfies $\sigma(k) \ne 0$,
`dispersionLHS = 0`, and $h(k) \ne 0$ for every $k > 0$ with $d(k) \to 0$, yet
$|Y(k)| \to +\infty$ as $k \to \infty$. -/
theorem coeffRatioY_unbounded_counterexample :
    let σ := dispersionBranch1 1 2 5 1 (-2) (-3 / 2) 1 1
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 5 ∧ (-2 : ℝ) < -3 / 2 ∧ (-3 / 2 : ℝ) ≤ 0 ∧
      2 * (-3 / 2 : ℝ) - (-2) < 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1) ∧
    (1 : ℝ) / 1 = (5 - 2) / (1 + 2) ∧
    (∀ k > 0, σ k ≠ 0 ∧ dispersionLHS 1 2 5 1 (-2) (-3 / 2) 1 1 σ k = 0 ∧
      coeffH 2 5 1 1 σ k ≠ 0) ∧
    Filter.Tendsto (coeffD 1 2 1 1 σ) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ |coeffRatioY 2 5 1 1 σ k|) Filter.atTop Filter.atTop := by
  intro σ
  have hab : (-2 : ℝ) < -3 / 2 := by norm_num
  have hd : Filter.Tendsto (coeffD 1 2 1 1 σ) Filter.atTop (nhds 0) :=
    tendsto_coeffD_dispersionBranch1 (by norm_num) hab (by norm_num) (by norm_num)
  have hg : Filter.Tendsto (coeffG 2 5 1 1 σ) Filter.atTop (nhds 4) := by
    have h := tendsto_coeffG_of_tendsto_coeffD (μR := 5) (Tb := 1) (by norm_num) (by norm_num) hd
    have hval : (5 : ℝ) + 2 - 1 / 1 * (1 + 2) = 4 := by norm_num
    rwa [hval] at h
  have hh : Filter.Tendsto (coeffH 2 5 1 1 σ) Filter.atTop (nhds 0) := by
    have h := tendsto_coeffH_of_tendsto_coeffD (μR := 5) (Tb := 1) (by norm_num) (by norm_num) hd
    have hval : (5 : ℝ) - 2 - 1 / 1 * (1 + 2) = 0 := by norm_num
    rwa [hval] at h
  have hall_pos : ∀ k > 0, σ k ≠ 0 ∧ dispersionLHS 1 2 5 1 (-2) (-3 / 2) 1 1 σ k = 0 ∧
      coeffH 2 5 1 1 σ k ≠ 0 := by
    intro k hk
    obtain ⟨hσ_ne, hdisp⟩ := dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_pos
      (μL := 1) (μ := 2) (μR := 5) (U := 1) (a := -2) (b := -3 / 2) (Ta := 1) (Tb := 1) (k := k)
      (by norm_num) (by norm_num) (by norm_num) hab (by norm_num) hk
    refine ⟨hσ_ne, hdisp, fun hH0 ↦ ?_⟩
    obtain ⟨A, B, hAB, hamp⟩ :=
      (exists_nontrivial_isAmplitudeSolution_iff 1 2 5 1 (-2) (-3 / 2) 1 1 σ k).2 hdisp
    have hD0 : coeffD 1 2 1 1 σ k = 0 :=
      (coeffD_eq_zero_iff_coeffH_eq_zero hamp hAB (by norm_num)).2 hH0
    have hres := (resonance_of_coeffD_eq_zero hamp hAB (by norm_num) hσ_ne hD0).2.2
    rw [edgeTermA_def, edgeTermB_def] at hres
    linarith
  refine ⟨by norm_num, by norm_num, hall_pos, hd, ?_⟩
  rw [Filter.tendsto_atTop]
  intro M
  let M' : ℝ := max 1 M
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hg_ge : ∀ᶠ k in Filter.atTop, 2 ≤ |coeffG 2 5 1 1 σ k| := by
    filter_upwards [hg.abs.eventually (Ioi_mem_nhds (by norm_num : (2 : ℝ) < |4|))] with k hk
    exact hk.le
  have hh_lt : ∀ᶠ k in Filter.atTop, |coeffH 2 5 1 1 σ k| < 2 / M' :=
    hh.abs.eventually (Iio_mem_nhds (by rw [abs_zero]; positivity))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hg_ge, hh_lt] with k hk0 hgk hhk
  have hH_pos : 0 < |coeffH 2 5 1 1 σ k| := abs_pos.2 (hall_pos k hk0).2.2
  rw [coeffRatioY_def, abs_div, abs_neg]
  have hle : M' ≤ |coeffG 2 5 1 1 σ k| / |coeffH 2 5 1 1 σ k| := by
    rw [le_div_iff₀ hH_pos]
    have hmul : M' * |coeffH 2 5 1 1 σ k| < 2 := (lt_div_iff₀' hM'_pos).1 hhk
    linarith
  exact (le_max_right 1 M).trans hle

end Papers.arxiv_2211_03519
