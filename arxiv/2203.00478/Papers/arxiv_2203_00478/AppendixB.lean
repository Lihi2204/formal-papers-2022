module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Long-term properties of finite-correlation time isotropic stochastic systems",
   arXiv:2203.00478, https://arxiv.org/abs/2203.00478, DOI:
   https://doi.org/10.1103/PhysRevE.105.054130. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Appendix B: Correlation Splitting and Simultaneous Causal Furutsu–Novikov Formula

This module formalizes Appendix B of Il'yn, Kopyev, Sirota, and Zybin (`arXiv:2203.00478`,
lines 983–1065), proven under standard Lean axioms:

* **Symmetric mollifier half-line integrals**:
  For any continuous, even, integrable regularizing kernel `\delta_\varepsilon : \mathbb{R} \to
  \mathbb{R}` normalized by `\int_{\mathbb{R}} \delta_\varepsilon(u)\,du = 1`, the past-half-line
  integral satisfies `\int_{-\infty}^t \delta_\varepsilon(t - s)\,ds = 1 / 2`
  (`integral_Iic_even_mollifier`), and its cumulative mass function
  `F(y) = \int_{-\infty}^y \delta_\varepsilon(u)\,du` (`cumulativeMollifier`) satisfies
  `F(0) = 1 / 2`, `F'(y) = \delta_\varepsilon(y)`, and `\lim_{y \to \infty} F(y) = 1`.
* **Boundary-spike `n`-fold past-cone integral (line 1046)**:
  For every `n : \mathbb{N}` and `t \in \mathbb{R}`,
  `\int_{(-\infty, t]^n} \prod_{l=1}^n \delta_\varepsilon(t - x_l)\,dx = 2^{-n}`
  (`integral_Iic_pi_mollifier`).
* **Internal-spike `n`-fold past-cone integral (line 1050)**:
  For every `n \ge 1`, `k \in \mathrm{Fin}\,n`, and `t \in \mathbb{R}`, Fubini reduction and the
  antiderivative `\frac{d}{dy}\frac{F(y)^n}{n} = \delta_\varepsilon(y) F(y)^{n-1}` evaluate the
  internal-spike integral to `\frac{1}{n}(1 - 2^{-n})` (`integral_Iic_pi_mollifier_internal`).
* **Symmetrized `(n + 1)`-point kernel and simultaneous causal Furutsu–Novikov formula
  (`\ref{FN-delta}`, line 1053)**:
  Summing the `k = 0` boundary-spike contribution `2^{-n}` and the `n` internal-spike
  contributions `n \cdot \frac{1}{n}(1 - 2^{-n}) = 1 - 2^{-n}` yields unit total weight, so the
  symmetrized `(n + 1)`-point cumulant kernel `symmetrizedDeltaKernel` integrates over
  `(-\infty, t]^n` to `w / (n + 1)` (`symmetrized_delta_kernel_integral`). Multiplying by the
  Furutsu–Novikov prefactor `1 / n!` produces `(n + 1)!^{-1} w` (`causal_furutsu_novikov_coeff`),
  demonstrating the discontinuity at `t' = t` relative to `t' < t` (`\ref{AppB-2}`) and why the
  naive Gaussian convention `I_{[0,\infty)}(0) = 1/2` fails for `n \ge 2`
  (`naive_half_convention_ne_causal_furutsu_novikov_coeff`).

## Main declarations

* `cumulativeMollifier`, `cumulativeMollifier_def`, `hasDerivAt_cumulativeMollifier`,
  `tendsto_cumulativeMollifier_atTop`:
  Cumulative past mass `F(y) = \int_{-\infty}^y \delta_\varepsilon(u)\,du` and its FTC/limit API.
* `integral_Iic_even_mollifier`:
  Half-line normalization `\int_{-\infty}^t \delta_\varepsilon(t - s)\,ds = 1 / 2`.
* `integral_Iic_pi_mollifier`:
  `n`-fold past-cone product integral `= (1 / 2) ^ n` (line 1046).
* `integral_Iic_pi_mollifier_internal`:
  `n`-fold internal-spike past-cone integral `= (1 / n) * (1 - (1 / 2) ^ n)` (line 1050).
* `symmetrizedDeltaKernel`, `symmetrized_delta_kernel_integral`, `causal_furutsu_novikov_coeff`,
  `causal_furutsu_novikov_term_integral`, `naive_half_convention_ne_causal_furutsu_novikov_coeff`:
  Symmetrized `(n + 1)`-point kernel past-cone integral and simultaneous causal Furutsu–Novikov
  coefficient `\ref{FN-delta}`.

## Source correspondence

* `main.tex`:
  Appendix B (`\ref{AppB-0}`–`\ref{FN-delta}`, lines 983–1065).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Interval

namespace Papers.arxiv_2203_00478

/-! ### 1. Symmetric Mollifier Half-Line Integrals and Cumulative Mass Function -/

section MollifierHalfLine

private lemma measurableEmbedding_subLeft (t : ℝ) : MeasurableEmbedding (fun s : ℝ ↦ t - s) :=
  (Homeomorph.subLeft t).measurableEmbedding

private lemma integrable_comp_sub_left {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun s : ℝ ↦ f (t - s)) :=
  (Measure.measurePreserving_sub_left volume t).integrable_comp_emb
    (measurableEmbedding_subLeft t) |>.mpr hf

/-- Cumulative past mass `F(y) = \int_{-\infty}^y \delta_\varepsilon(u)\,du` of a regularizing
kernel `\delta_\varepsilon`. -/
@[expose] def cumulativeMollifier (δ_ε : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ u in Set.Iic y, δ_ε u

/-- Unfolding lemma for `cumulativeMollifier`. -/
theorem cumulativeMollifier_def (δ_ε : ℝ → ℝ) (y : ℝ) :
    cumulativeMollifier δ_ε y = ∫ u in Set.Iic y, δ_ε u :=
  rfl

/-- For an even normalized integrable kernel `\delta_\varepsilon`, the cumulative mass at `0`
equals `1 / 2`. -/
theorem cumulativeMollifier_zero {δ_ε : ℝ → ℝ} (heven : ∀ u : ℝ, δ_ε (-u) = δ_ε u)
    (hint : Integrable δ_ε) (hnorm : ∫ u : ℝ, δ_ε u = 1) :
    cumulativeMollifier δ_ε 0 = 1 / 2 := by
  have hneg : (∫ u in Set.Iic (0 : ℝ), δ_ε u) = ∫ u in Set.Ioi (0 : ℝ), δ_ε u := by
    calc
      (∫ u in Set.Iic (0 : ℝ), δ_ε u) = ∫ u in Set.Iic (0 : ℝ), δ_ε (-u) := by
        simp_rw [heven]
      _ = ∫ u in Set.Ioi (-0 : ℝ), δ_ε u := integral_comp_neg_Iic 0 δ_ε
      _ = ∫ u in Set.Ioi (0 : ℝ), δ_ε u := by simp
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    hint.integrableOn hint.integrableOn
  rw [cumulativeMollifier_def]
  linarith

/-- Past-half-line integral `\int_{-\infty}^t \delta_\varepsilon(t - s)\,ds = 1 / 2` for a
continuous, even, normalized integrable kernel `\delta_\varepsilon` (Appendix B, line 1046). -/
theorem integral_Iic_even_mollifier {δ_ε : ℝ → ℝ} (hcont : Continuous δ_ε)
    (heven : ∀ u : ℝ, δ_ε (-u) = δ_ε u) (hint : Integrable δ_ε)
    (hnorm : ∫ u : ℝ, δ_ε u = 1) (t : ℝ) :
    (∫ s in Set.Iic t, δ_ε (t - s)) = 1 / 2 := by
  have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic t := by
    ext s
    simp
  have hshift : (∫ s in Set.Iic t, δ_ε (t - s)) = ∫ u in Set.Ici (0 : ℝ), δ_ε u := by
    rw [← hpre]
    exact (Measure.measurePreserving_sub_left volume t).setIntegral_preimage_emb
      (measurableEmbedding_subLeft t) δ_ε (Set.Ici 0)
  have hneg : (∫ u in Set.Iic (0 : ℝ), δ_ε u) = ∫ u in Set.Ioi (0 : ℝ), δ_ε u := by
    calc
      (∫ u in Set.Iic (0 : ℝ), δ_ε u) = ∫ u in Set.Iic (0 : ℝ), δ_ε (-u) := by
        simp_rw [heven]
      _ = ∫ u in Set.Ioi (-0 : ℝ), δ_ε u := integral_comp_neg_Iic 0 δ_ε
      _ = ∫ u in Set.Ioi (0 : ℝ), δ_ε u := by simp
  have hint_left : IntegrableOn δ_ε (Set.Iic 0) :=
    ⟨hcont.aestronglyMeasurable, hint.integrableOn.2⟩
  have hint_right : IntegrableOn δ_ε (Set.Ioi 0) :=
    ⟨hcont.aestronglyMeasurable, hint.integrableOn.2⟩
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint_left hint_right
  rw [hshift, MeasureTheory.integral_Ici_eq_integral_Ioi]
  linarith

/-- Translation-reflection identity `\int_{-\infty}^t \delta_\varepsilon(s - u)\,du = F(t - s)`
for an even kernel `\delta_\varepsilon`. -/
theorem integral_Iic_sub_eq_cumulativeMollifier {δ_ε : ℝ → ℝ}
    (heven : ∀ u : ℝ, δ_ε (-u) = δ_ε u) (s t : ℝ) :
    (∫ u in Set.Iic t, δ_ε (s - u)) = cumulativeMollifier δ_ε (t - s) := by
  have hpre : (fun u : ℝ ↦ s - u) ⁻¹' Set.Ici (s - t) = Set.Iic t := by
    ext u
    simp
  have hshift : (∫ u in Set.Iic t, δ_ε (s - u)) = ∫ v in Set.Ici (s - t), δ_ε v := by
    rw [← hpre]
    exact (Measure.measurePreserving_sub_left volume s).setIntegral_preimage_emb
      (measurableEmbedding_subLeft s) δ_ε (Set.Ici (s - t))
  rw [hshift, MeasureTheory.integral_Ici_eq_integral_Ioi, cumulativeMollifier_def]
  calc
    (∫ v in Set.Ioi (s - t), δ_ε v) = ∫ v in Set.Ioi (-(t - s)), δ_ε v := by
      rw [neg_sub]
    _ = ∫ w in Set.Iic (t - s), δ_ε (-w) := (integral_comp_neg_Iic (t - s) δ_ε).symm
    _ = ∫ w in Set.Iic (t - s), δ_ε w := by simp_rw [heven]

/-- Derivative of the cumulative past mass: `F'(y) = \delta_\varepsilon(y)` everywhere on
`\mathbb{R}`. -/
theorem hasDerivAt_cumulativeMollifier {δ_ε : ℝ → ℝ} (hcont : Continuous δ_ε)
    (hint : Integrable δ_ε) (y : ℝ) :
    HasDerivAt (cumulativeMollifier δ_ε) (δ_ε y) y := by
  have hdecomp : cumulativeMollifier δ_ε =
      fun u : ℝ ↦ cumulativeMollifier δ_ε 0 + ∫ s in (0 : ℝ)..u, δ_ε s := by
    funext u
    rw [cumulativeMollifier_def, cumulativeMollifier_def,
      ← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]
    ring
  rw [hdecomp]
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 y)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add _

/-- Asymptotic normalization of the cumulative past mass: `\lim_{y \to \infty} F(y) = 1`. -/
theorem tendsto_cumulativeMollifier_atTop {δ_ε : ℝ → ℝ} (heven : ∀ u : ℝ, δ_ε (-u) = δ_ε u)
    (hint : Integrable δ_ε) (hnorm : ∫ u : ℝ, δ_ε u = 1) :
    Tendsto (cumulativeMollifier δ_ε) atTop (𝓝 1) := by
  have heq : cumulativeMollifier δ_ε = fun y : ℝ ↦ 1 - ∫ u in Set.Iic (-y), δ_ε u := by
    funext y
    have hneg : (∫ u in Set.Iic y, δ_ε u) = ∫ u in Set.Ioi (-y), δ_ε u := by
      calc
        (∫ u in Set.Iic y, δ_ε u) = ∫ u in Set.Iic y, δ_ε (-u) := by simp_rw [heven]
        _ = ∫ u in Set.Ioi (-y), δ_ε u := integral_comp_neg_Iic y δ_ε
    have hsum := intervalIntegral.integral_Iic_add_Ioi (b := -y)
      hint.integrableOn hint.integrableOn
    rw [cumulativeMollifier_def, hneg]
    linarith
  rw [heq]
  have hlim : Tendsto (fun y : ℝ ↦ ∫ u in Set.Iic (-y), δ_ε u) atTop (𝓝 0) :=
    MeasureTheory.tendsto_integral_Iic_zero tendsto_neg_atTop_atBot
  simpa using tendsto_const_nhds.sub hlim

/-- Uniform bound `|F(y)| \le \int_{\mathbb{R}} |\delta_\varepsilon(u)|\,du`. -/
theorem abs_cumulativeMollifier_le {δ_ε : ℝ → ℝ} (hint : Integrable δ_ε) (y : ℝ) :
    |cumulativeMollifier δ_ε y| ≤ ∫ u : ℝ, |δ_ε u| := by
  rw [cumulativeMollifier_def, ← Real.norm_eq_abs]
  calc
    ‖∫ u in Set.Iic y, δ_ε u‖ ≤ ∫ u in Set.Iic y, ‖δ_ε u‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, ‖δ_ε u‖ :=
      setIntegral_le_integral hint.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    _ = ∫ u : ℝ, |δ_ε u| := by simp_rw [Real.norm_eq_abs]

end MollifierHalfLine

/-! ### 2. Boundary-Spike and Internal-Spike `n`-Fold Past-Cone Integrals -/

section PastConeIntegrals

private lemma integrable_pi_mollifier {δ_ε : ℝ → ℝ} (hint : Integrable δ_ε) (n : ℕ) (s : ℝ) :
    Integrable (fun x : Fin n → ℝ ↦ ∏ l : Fin n, δ_ε (s - x l)) := by
  rw [volume_pi]
  exact Integrable.fintype_prod fun _ : Fin n ↦ integrable_comp_sub_left hint s

private lemma integrableOn_Iic_pi_mollifier {δ_ε : ℝ → ℝ} (hint : Integrable δ_ε)
    (n : ℕ) (s t : ℝ) :
    IntegrableOn (fun x : Fin n → ℝ ↦ ∏ l : Fin n, δ_ε (s - x l))
      (Set.pi Set.univ (fun _ ↦ Set.Iic t)) :=
  (integrable_pi_mollifier hint n s).integrableOn

/-- `n`-fold past-cone product integral `\int_{(-\infty, t]^n} \prod_{l=1}^n \delta_\varepsilon(t -
x_l)\,dx = 2^{-n}` (Appendix B, line 1046). -/
theorem integral_Iic_pi_mollifier {δ_ε : ℝ → ℝ} (hcont : Continuous δ_ε)
    (heven : ∀ u : ℝ, δ_ε (-u) = δ_ε u) (hint : Integrable δ_ε)
    (hnorm : ∫ u : ℝ, δ_ε u = 1) (n : ℕ) (t : ℝ) :
    (∫ x : Fin n → ℝ in Set.pi Set.univ (fun _ ↦ Set.Iic t),
      ∏ l : Fin n, δ_ε (t - x l)) = (1 / 2 : ℝ) ^ n := by
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fin_nat_prod_eq_prod (fun _ (s : ℝ) ↦ δ_ε (t - s))]
  simp_rw [integral_Iic_even_mollifier hcont heven hint hnorm t, Finset.prod_const,
    Finset.card_fin]

private lemma integral_Iic_pi_mollifier_shifted {δ_ε : ℝ → ℝ}
    (heven : ∀ u : ℝ, δ_ε (-u) = δ_ε u) (n : ℕ) (s t : ℝ) :
    (∫ x : Fin n → ℝ in Set.pi Set.univ (fun _ ↦ Set.Iic t),
      ∏ l : Fin n, δ_ε (s - x l)) = cumulativeMollifier δ_ε (t - s) ^ n := by
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fin_nat_prod_eq_prod (fun _ (u : ℝ) ↦ δ_ε (s - u))]
  simp_rw [integral_Iic_sub_eq_cumulativeMollifier heven s t, Finset.prod_const,
    Finset.card_fin]

private lemma integrable_prod_internal_spike {δ_ε : ℝ → ℝ} (hcont : Continuous δ_ε)
    (hint : Integrable δ_ε) (m : ℕ) (t : ℝ) :
    Integrable (fun p : ℝ × (Fin m → ℝ) ↦ δ_ε (t - p.1) * ∏ j : Fin m, δ_ε (p.1 - p.2 j))
      (volume.prod volume) := by
  have haesm : AEStronglyMeasurable
      (fun p : ℝ × (Fin m → ℝ) ↦ δ_ε (t - p.1) * ∏ j : Fin m, δ_ε (p.1 - p.2 j))
      (volume.prod volume) := by
    have hc : Continuous (fun p : ℝ × (Fin m → ℝ) ↦
        δ_ε (t - p.1) * ∏ j : Fin m, δ_ε (p.1 - p.2 j)) := by
      fun_prop
    exact hc.aestronglyMeasurable
  rw [integrable_prod_iff haesm]
  refine ⟨ae_of_all _ fun s ↦ (integrable_pi_mollifier hint m s).const_mul (δ_ε (t - s)), ?_⟩
  have hnorm_eq : (fun s : ℝ ↦ ∫ y : Fin m → ℝ, ‖δ_ε (t - s) * ∏ j : Fin m, δ_ε (s - y j)‖) =
      fun s : ℝ ↦ ‖δ_ε (t - s)‖ * (∫ u : ℝ, ‖δ_ε u‖) ^ m := by
    funext s
    simp_rw [norm_mul, integral_const_mul, norm_prod]
    rw [volume_pi, integral_fin_nat_prod_eq_prod (fun _ (u : ℝ) ↦ ‖δ_ε (s - u)‖)]
    have h1d : (∫ u : ℝ, ‖δ_ε (s - u)‖) = ∫ u : ℝ, ‖δ_ε u‖ :=
      integral_sub_left_eq_self (fun u ↦ ‖δ_ε u‖) volume s
    simp_rw [h1d, Finset.prod_const, Finset.card_fin]
  rw [hnorm_eq]
  exact (integrable_comp_sub_left hint t).norm.mul_const _

private lemma integrableOn_Iic_pi_mollifier_internal {δ_ε : ℝ → ℝ} (hcont : Continuous δ_ε)
    (hint : Integrable δ_ε) {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (t : ℝ) :
    IntegrableOn (fun x : Fin n → ℝ ↦
        δ_ε (t - x k) * ∏ l ∈ Finset.univ.erase k, δ_ε (x k - x l))
      (Set.pi Set.univ (fun _ ↦ Set.Iic t)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have hpre : e ⁻¹' (Set.Iic t ×ˢ Set.pi Set.univ (fun _ ↦ Set.Iic t)) =
      Set.pi Set.univ (fun _ ↦ Set.Iic t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left, e,
      MeasurableEquiv.piFinSuccAbove_apply]
    refine ⟨fun h l ↦ ?_, fun h ↦ ⟨h k, fun j ↦ h (k.succAbove j)⟩⟩
    by_cases hlk : l = k
    · subst hlk
      exact h.1
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hlk
      exact h.2 j
  have hcomp : (fun p : ℝ × (Fin m → ℝ) ↦ δ_ε (t - p.1) * ∏ j : Fin m, δ_ε (p.1 - p.2 j)) ∘ e =
      fun x : Fin (m + 1) → ℝ ↦
        δ_ε (t - x k) * ∏ l ∈ Finset.univ.erase k, δ_ε (x k - x l) := by
    funext x
    simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply]
    congr 1
    refine Finset.prod_bij (fun (j : Fin m) _ ↦ k.succAbove j) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne k j, Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h
      exact Fin.succAbove_right_injective h
    · intro l hl
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr (Finset.ne_of_mem_erase hl)
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · intro _ _
      rfl
  rw [← hpre, ← hcomp]
  exact ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k).integrableOn_comp_preimage
    e.measurableEmbedding).mpr (integrable_prod_internal_spike hcont hint m t).integrableOn

private lemma integral_Ioi_mollifier_mul_cumulative_pow {δ_ε : ℝ → ℝ} (hcont : Continuous δ_ε)
    (heven : ∀ u : ℝ, δ_ε (-u) = δ_ε u) (hint : Integrable δ_ε)
    (hnorm : ∫ u : ℝ, δ_ε u = 1) (m : ℕ) :
    (∫ y in Set.Ioi (0 : ℝ), δ_ε y * cumulativeMollifier δ_ε y ^ m) =
      (1 / ((m : ℝ) + 1)) * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
  let G : ℝ → ℝ := fun y ↦ cumulativeMollifier δ_ε y ^ (m + 1) / ((m : ℝ) + 1)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt G (δ_ε y * cumulativeMollifier δ_ε y ^ m) y := by
    intro y _
    have hF := hasDerivAt_cumulativeMollifier hcont hint y
    have hpow := (hasDerivAt_pow (m + 1) (cumulativeMollifier δ_ε y)).comp y hF
    have hdiv := hpow.div_const ((m : ℝ) + 1)
    convert hdiv using 1
    · rfl
    · simp only [Nat.add_sub_cancel]
      push_cast
      field_simp [hm1]
  have hint_prod :
      IntegrableOn (fun y : ℝ ↦ δ_ε y * cumulativeMollifier δ_ε y ^ m) (Set.Ioi 0) := by
    let C : ℝ := ∫ u : ℝ, |δ_ε u|
    have hC_nn : 0 ≤ C := integral_nonneg fun u ↦ abs_nonneg (δ_ε u)
    have hcont_F : Continuous (cumulativeMollifier δ_ε) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_cumulativeMollifier hcont hint z).continuousAt
    have haesm : AEStronglyMeasurable (fun y : ℝ ↦ δ_ε y * cumulativeMollifier δ_ε y ^ m)
        (volume.restrict (Set.Ioi 0)) :=
      (hcont.mul (hcont_F.pow m)).aestronglyMeasurable
    refine (hint.norm.const_mul (C ^ m)).integrableOn.mono' haesm (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
    refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_cumulativeMollifier_le hint y) m)
      (le_of_eq (Real.norm_eq_abs _).symm) (abs_nonneg _) (pow_nonneg hC_nn m)
  have hlim : Tendsto G atTop (𝓝 ((1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1))) :=
    ((tendsto_cumulativeMollifier_atTop heven hint hnorm).pow (m + 1)).div_const ((m : ℝ) + 1)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_prod hlim]
  simp only [G, cumulativeMollifier_zero heven hint hnorm, one_pow]
  field_simp [hm1]

/-- `n`-fold past-cone integral with an internal spike at coordinate `k` (`1 ≤ n`):
`\int_{(-\infty, t]^n} \delta_\varepsilon(t - x_k) \prod_{l \ne k} \delta_\varepsilon(x_k -
x_l)\,dx = \frac{1}{n}\left(1 - \frac{1}{2^n}\right)` (Appendix B, line 1050). -/
theorem integral_Iic_pi_mollifier_internal {δ_ε : ℝ → ℝ} (hcont : Continuous δ_ε)
    (heven : ∀ u : ℝ, δ_ε (-u) = δ_ε u) (hint : Integrable δ_ε)
    (hnorm : ∫ u : ℝ, δ_ε u = 1) {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (t : ℝ) :
    (∫ x : Fin n → ℝ in Set.pi Set.univ (fun _ ↦ Set.Iic t),
      δ_ε (t - x k) * ∏ l ∈ Finset.univ.erase k, δ_ε (x k - x l)) =
      (1 / (n : ℝ)) * (1 - (1 / 2 : ℝ) ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have hpre : e ⁻¹' (Set.Iic t ×ˢ Set.pi Set.univ (fun _ ↦ Set.Iic t)) =
      Set.pi Set.univ (fun _ ↦ Set.Iic t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left, e,
      MeasurableEquiv.piFinSuccAbove_apply]
    refine ⟨fun h l ↦ ?_, fun h ↦ ⟨h k, fun j ↦ h (k.succAbove j)⟩⟩
    by_cases hlk : l = k
    · subst hlk
      exact h.1
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hlk
      exact h.2 j
  have hcomp : (fun p : ℝ × (Fin m → ℝ) ↦ δ_ε (t - p.1) * ∏ j : Fin m, δ_ε (p.1 - p.2 j)) ∘ e =
      fun x : Fin (m + 1) → ℝ ↦
        δ_ε (t - x k) * ∏ l ∈ Finset.univ.erase k, δ_ε (x k - x l) := by
    funext x
    simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply]
    congr 1
    refine Finset.prod_bij (fun (j : Fin m) _ ↦ k.succAbove j) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne k j, Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h
      exact Fin.succAbove_right_injective h
    · intro l hl
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr (Finset.ne_of_mem_erase hl)
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · intro _ _
      rfl
  have hsplit : (∫ x : Fin (m + 1) → ℝ in Set.pi Set.univ (fun _ ↦ Set.Iic t),
        δ_ε (t - x k) * ∏ l ∈ Finset.univ.erase k, δ_ε (x k - x l)) =
      ∫ p : ℝ × (Fin m → ℝ) in Set.Iic t ×ˢ Set.pi Set.univ (fun _ ↦ Set.Iic t),
        δ_ε (t - p.1) * ∏ j : Fin m, δ_ε (p.1 - p.2 j) := by
    rw [← hpre, ← hcomp]
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k).setIntegral_preimage_emb
      e.measurableEmbedding
      (fun p : ℝ × (Fin m → ℝ) ↦ δ_ε (t - p.1) * ∏ j : Fin m, δ_ε (p.1 - p.2 j))
      (Set.Iic t ×ˢ Set.pi Set.univ (fun _ ↦ Set.Iic t))
  rw [hsplit, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _
    (integrable_prod_internal_spike hcont hint m t).integrableOn]
  have hinner : ∀ s : ℝ,
      (∫ y : Fin m → ℝ in Set.pi Set.univ (fun _ ↦ Set.Iic t),
        δ_ε (t - s) * ∏ j : Fin m, δ_ε (s - y j)) =
      δ_ε (t - s) * cumulativeMollifier δ_ε (t - s) ^ m := by
    intro s
    rw [integral_const_mul, integral_Iic_pi_mollifier_shifted heven m s t]
  simp_rw [hinner]
  have hpre_Ici : (fun s : ℝ ↦ t - s) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic t := by
    ext s
    simp
  rw [← hpre_Ici, (Measure.measurePreserving_sub_left volume t).setIntegral_preimage_emb
    (measurableEmbedding_subLeft t) (fun y : ℝ ↦ δ_ε y * cumulativeMollifier δ_ε y ^ m)
    (Set.Ici 0), MeasureTheory.integral_Ici_eq_integral_Ioi,
    integral_Ioi_mollifier_mul_cumulative_pow hcont heven hint hnorm m]
  push_cast
  rfl

end PastConeIntegrals

/-! ### 3. Symmetrized `(n + 1)`-Point Kernel and Simultaneous Causal Furutsu–Novikov Coefficient -/

section CausalFurutsuNovikov

/-- Symmetrized `(n + 1)`-point regularizing cumulant kernel
`S_{n+1}(x_0, \dots, x_n) = \frac{w}{n + 1} \sum_{k=0}^n \prod_{l \ne k}
\delta_\varepsilon(x_k - x_l)` (Appendix B, line 1039). -/
@[expose] def symmetrizedDeltaKernel (δ_ε : ℝ → ℝ) (w : ℝ) (n : ℕ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  (w / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1), ∏ l ∈ Finset.univ.erase k, δ_ε (x k - x l)

/-- Unfolding lemma for `symmetrizedDeltaKernel`. -/
theorem symmetrizedDeltaKernel_def (δ_ε : ℝ → ℝ) (w : ℝ) (n : ℕ) (x : Fin (n + 1) → ℝ) :
    symmetrizedDeltaKernel δ_ε w n x =
      (w / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1), ∏ l ∈ Finset.univ.erase k, δ_ε (x k - x l) :=
  rfl

/-- Coordinate-permutation symmetry of `symmetrizedDeltaKernel`. -/
theorem symmetrizedDeltaKernel_comp_equiv (δ_ε : ℝ → ℝ) (w : ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℝ) :
    symmetrizedDeltaKernel δ_ε w n (x ∘ σ) = symmetrizedDeltaKernel δ_ε w n x := by
  simp only [symmetrizedDeltaKernel_def]
  congr 1
  have hsum :
      (∑ k : Fin (n + 1), ∏ l ∈ Finset.univ.erase k, δ_ε ((x ∘ σ) k - (x ∘ σ) l)) =
        ∑ k : Fin (n + 1), ∏ l ∈ Finset.univ.erase (σ k), δ_ε (x (σ k) - x l) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Function.comp_apply]
    refine Finset.prod_bij (fun l _ ↦ σ l) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl ⊢
      exact σ.injective.ne hl
    · intro l₁ _ l₂ _ h
      exact σ.injective h
    · intro m hm
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm ⊢
      refine ⟨σ.symm m, fun h ↦ hm ?_, σ.apply_symm_apply m⟩
      rw [← h, σ.apply_symm_apply]
    · intro _ _
      rfl
  rw [hsum]
  exact Equiv.sum_comp σ (fun k : Fin (n + 1) ↦ ∏ l ∈ Finset.univ.erase k, δ_ε (x k - x l))

/-- Decomposition of `symmetrizedDeltaKernel δ_ε w n (Fin.cons t x)` into the `k = 0` boundary
spike and the `n` internal spikes `k = j.succ` (`j : Fin n`). -/
theorem symmetrizedDeltaKernel_cons {δ_ε : ℝ → ℝ} (heven : ∀ u : ℝ, δ_ε (-u) = δ_ε u)
    (w : ℝ) (n : ℕ) (t : ℝ) (x : Fin n → ℝ) :
    symmetrizedDeltaKernel δ_ε w n (Fin.cons t x) =
      (w / ((n : ℝ) + 1)) *
        ((∏ l : Fin n, δ_ε (t - x l)) +
          ∑ j : Fin n, δ_ε (t - x j) * ∏ l ∈ Finset.univ.erase j, δ_ε (x j - x l)) := by
  simp only [symmetrizedDeltaKernel_def]
  congr 1
  rw [Fin.sum_univ_succ]
  congr 1
  · have herase0 : Finset.univ.erase (0 : Fin (n + 1)) = Finset.univ.map (Fin.succEmb n) := by
      ext l
      simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_map,
        Fin.coe_succEmb]
      exact ⟨fun h ↦ let ⟨y, hy⟩ := Fin.exists_succ_eq.mpr h; ⟨y, trivial, hy⟩,
        fun ⟨y, _, hy⟩ ↦ hy ▸ Fin.succ_ne_zero y⟩
    rw [herase0, Finset.prod_map]
    simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have herase_succ : Finset.univ.erase j.succ =
        insert (0 : Fin (n + 1)) ((Finset.univ.erase j).map (Fin.succEmb n)) := by
      ext l
      cases l using Fin.cases with
      | zero =>
          simp [(Fin.succ_ne_zero j).symm]
      | succ i =>
          simp only [Finset.mem_erase, ne_eq, Fin.succ_inj, Finset.mem_univ, and_true,
            Finset.mem_insert, Fin.succ_ne_zero, Finset.mem_map, Fin.coe_succEmb, false_or]
          exact ⟨fun h ↦ ⟨i, h, rfl⟩, fun ⟨i', hi', h⟩ ↦ h ▸ hi'⟩
    have hnotmem : (0 : Fin (n + 1)) ∉ (Finset.univ.erase j).map (Fin.succEmb n) := by
      simp
    rw [herase_succ, Finset.prod_insert hnotmem, Finset.prod_map]
    simp only [Fin.cons_succ, Fin.cons_zero, Fin.coe_succEmb]
    rw [← heven (t - x j), neg_sub]

/-- Past-cone integral of the symmetrized `(n + 1)`-point kernel:
`\int_{(-\infty, t]^n} S_{n+1}(t, x_1, \dots, x_n)\,dx = \frac{w}{n + 1}` for every `n : \mathbb{N}`
and `t \in \mathbb{R}` (Appendix B, lines 1046–1053). -/
theorem symmetrized_delta_kernel_integral {δ_ε : ℝ → ℝ} (hcont : Continuous δ_ε)
    (heven : ∀ u : ℝ, δ_ε (-u) = δ_ε u) (hint : Integrable δ_ε)
    (hnorm : ∫ u : ℝ, δ_ε u = 1) (w : ℝ) (n : ℕ) (t : ℝ) :
    (∫ x : Fin n → ℝ in Set.pi Set.univ (fun _ ↦ Set.Iic t),
      symmetrizedDeltaKernel δ_ε w n (Fin.cons t x)) = w / ((n : ℝ) + 1) := by
  simp_rw [symmetrizedDeltaKernel_cons heven w n t]
  rw [integral_const_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have hpi0 : Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Iic t) = Set.univ := by
      ext x
      simp
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ : Fin 0 ↦ Set.univ := by
      ext x
      simp
    have hvol : (volume.real (Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Iic t))) = 1 := by
      rw [hpi0, huniv, Measure.real, volume_pi_pi]
      simp
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, add_zero,
      CharP.cast_eq_zero, zero_add, div_one]
    rw [setIntegral_const, smul_eq_mul, mul_one, hvol, mul_one]
  · have hint0 := integrableOn_Iic_pi_mollifier hint n t t
    have hsum_int : ∀ s : Finset (Fin n),
        IntegrableOn
          (fun x : Fin n → ℝ ↦
            ∑ j ∈ s, δ_ε (t - x j) * ∏ l ∈ Finset.univ.erase j, δ_ε (x j - x l))
          (Set.pi Set.univ (fun _ ↦ Set.Iic t)) ∧
        (∫ x : Fin n → ℝ in Set.pi Set.univ (fun _ ↦ Set.Iic t),
          ∑ j ∈ s, δ_ε (t - x j) * ∏ l ∈ Finset.univ.erase j, δ_ε (x j - x l)) =
          ∑ j ∈ s, ∫ x : Fin n → ℝ in Set.pi Set.univ (fun _ ↦ Set.Iic t),
            δ_ε (t - x j) * ∏ l ∈ Finset.univ.erase j, δ_ε (x j - x l) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simp
      | @insert a s' ha ih =>
          have ha_int := integrableOn_Iic_pi_mollifier_internal hcont hint hpos a t
          simp_rw [Finset.sum_insert ha]
          exact ⟨ha_int.add ih.1, (integral_add ha_int ih.1).trans (by rw [ih.2])⟩
    obtain ⟨hint_sum, hsum_eq⟩ := hsum_int Finset.univ
    rw [integral_add hint0 hint_sum, hsum_eq,
      integral_Iic_pi_mollifier hcont heven hint hnorm n t]
    simp_rw [integral_Iic_pi_mollifier_internal hcont heven hint hnorm hpos _ t]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hpos)
    have hone : (1 / 2 : ℝ) ^ n + (n : ℝ) * ((1 / (n : ℝ)) * (1 - (1 / 2 : ℝ) ^ n)) = 1 := by
      field_simp [hn_ne]
      ring
    rw [hone, mul_one]

/-- Simultaneous causal Furutsu–Novikov coefficient identity: multiplying the `1 / n!` expansion
weight in `\ref{AppB-0}` by the past-cone kernel integral `w / (n + 1)` yields `(n + 1)!^{-1} w`
(`\ref{FN-delta}`, line 1053). -/
theorem causal_furutsu_novikov_coeff (w : ℝ) (n : ℕ) :
    (n.factorial : ℝ)⁻¹ * (w / ((n : ℝ) + 1)) = ((n + 1).factorial : ℝ)⁻¹ * w := by
  rw [Nat.factorial_succ]
  push_cast
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hfac, hn1]

/-- Integrated `n`-th Furutsu–Novikov expansion term for the symmetrized `(n + 1)`-point
regularizing kernel over the past cone `(-\infty, t]^n` (`\ref{FN-delta}`, line 1053). -/
theorem causal_furutsu_novikov_term_integral {δ_ε : ℝ → ℝ} (hcont : Continuous δ_ε)
    (heven : ∀ u : ℝ, δ_ε (-u) = δ_ε u) (hint : Integrable δ_ε)
    (hnorm : ∫ u : ℝ, δ_ε u = 1) (w : ℝ) (n : ℕ) (t : ℝ) :
    (n.factorial : ℝ)⁻¹ *
        (∫ x : Fin n → ℝ in Set.pi Set.univ (fun _ ↦ Set.Iic t),
          symmetrizedDeltaKernel δ_ε w n (Fin.cons t x)) =
      ((n + 1).factorial : ℝ)⁻¹ * w := by
  rw [symmetrized_delta_kernel_integral hcont heven hint hnorm w n t,
    causal_furutsu_novikov_coeff]

/-- Comparison with the naive Gaussian indicator convention `I_{[0,\infty)}(0) = 1 / 2` (lines
1061–1063): at `n = 1` the naive weight `(1!)^{-1} (1 / 2)^1 w` coincides with `(2!)^{-1} w`,
whereas for every `n \ge 2` and `w \ne 0` they differ (`(n!)^{-1} (1 / 2)^n w \ne (n + 1)!^{-1}
w`). -/
theorem naive_half_convention_eq_at_one (w : ℝ) :
    ((1 : ℕ).factorial : ℝ)⁻¹ * ((1 / 2 : ℝ) ^ 1 * w) = (((1 + 1 : ℕ).factorial : ℝ)⁻¹ * w) := by
  norm_num

/-- Failure of the naive Gaussian indicator convention `I_{[0,\infty)}(0) = 1 / 2` for `n \ge 2`
and `w \ne 0` (lines 1061–1063). -/
theorem naive_half_convention_ne_causal_furutsu_novikov_coeff {n : ℕ} (hn : 2 ≤ n)
    {w : ℝ} (hw : w ≠ 0) :
    (n.factorial : ℝ)⁻¹ * ((1 / 2 : ℝ) ^ n * w) ≠ ((n + 1).factorial : ℝ)⁻¹ * w := by
  intro h
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcancel : (n.factorial : ℝ)⁻¹ * (1 / 2 : ℝ) ^ n = ((n + 1).factorial : ℝ)⁻¹ :=
    mul_right_cancel₀ hw (by linear_combination h)
  rw [Nat.factorial_succ] at hcancel
  push_cast at hcancel
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2pow_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hpow : (2 : ℝ) ^ n = (n : ℝ) + 1 := by
    rw [one_div_pow] at hcancel
    field_simp [hfac, hn1, h2pow_ne] at hcancel
    linarith
  have hnat : 2 ^ n = n + 1 := by exact_mod_cast hpow
  have hlt : ∀ m ≥ 2, m + 1 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
        calc
          k + 1 + 1 < 2 ^ k + 1 := Nat.add_lt_add_right ih 1
          _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left (by omega) _
          _ = 2 ^ (k + 1) := by ring
  have hlt_n := hlt n hn
  omega

end CausalFurutsuNovikov

end Papers.arxiv_2203_00478
