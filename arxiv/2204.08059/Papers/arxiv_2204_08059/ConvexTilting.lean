module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_2204_08059.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Data.EReal.Operations

/-!
# Convex Legendre Toolkit and Exponentially Tilted Upper LDP Engine

This module develops two foundational components for `arXiv:2204.08059` under standard Lean axioms:
1. a 1D Rockafellar convex-analysis and restricted Fenchel–Legendre toolkit on open extended-real
   intervals `(a, b)`, including pointwise derivative convergence for sequences of convex
   functions, automatic derivative continuity, endpoint slope and value limits, exposed-point
   evaluation, boundary continuity, and affine stretches beyond steepness breakdown;
2. speed-shift (`N ↔ N + 1` and `N ↔ N + 2`), open-ball, and Borel-set helpers for
   `TauCeti.Probability.HasLDP` together with the general exponentially tilted upper large
   deviation and concentration theorem.

## Main declarations

- `Papers.arxiv_2204_08059.tendsto_deriv_of_eventually_convexOn_tendsto`
- `Papers.arxiv_2204_08059.slopeMinus`, `Papers.arxiv_2204_08059.slopePlus`,
  `Papers.arxiv_2204_08059.cgfMinus`, `Papers.arxiv_2204_08059.cgfPlus`,
  `Papers.arxiv_2204_08059.intervalLegendre`,
  `Papers.arxiv_2204_08059.rateFunction_eq_intervalLegendre`
- `Papers.arxiv_2204_08059.continuousOn_deriv_of_convexOn`,
  `Papers.arxiv_2204_08059.exists_deriv_eq_of_mem_Ioo_slope`,
  `Papers.arxiv_2204_08059.tendsto_intervalLegendre_nhdsLT_slopePlus`,
  `Papers.arxiv_2204_08059.tendsto_intervalLegendre_nhdsGT_slopeMinus`,
  `Papers.arxiv_2204_08059.intervalLegendre_of_slopePlus_lt`,
  `Papers.arxiv_2204_08059.intervalLegendre_of_lt_slopeMinus`
- `Papers.arxiv_2204_08059.hasLDP_inv_nat_iff_succ`,
  `Papers.arxiv_2204_08059.hasLDP_inv_nat_iff_add_two`,
  `Papers.arxiv_2204_08059.lower_bound_open_iff_Ioo`,
  `Papers.arxiv_2204_08059.hasLDP_borel_bounds`,
  `Papers.arxiv_2204_08059.tilted_get_general`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 1 (, lines 135–140, 250–255, 434–454): `hasLDP_borel_bounds`,
    `slopeMinus`, `slopePlus`, `cgfMinus`, `cgfPlus`, `intervalLegendre`,
    `rateFunction_eq_intervalLegendre`, `intervalLegendre_of_slopePlus_lt`,
    `intervalLegendre_of_lt_slopeMinus`.
  - Section 2.2 (, lines 1340–1356):
    `tendsto_deriv_of_eventually_convexOn_tendsto`, `tendsto_deriv_slopeMinus`,
    `tendsto_deriv_slopePlus`, `tendsto_cgfMinus`, `tendsto_cgfPlus`.
  - Section 2.3 (, lines 1408–1535): `hasLDP_inv_nat_iff_succ`,
    `hasLDP_inv_nat_iff_add_two`, `tilted_get_general`.
  - Section 2.4 (, lines 1545–1651): `lower_bound_open_iff_Ioo`,
    `intervalLegendre_eq_of_deriv_eq`, `exists_deriv_eq_of_mem_Ioo_slope`,
    `tendsto_intervalLegendre_nhdsLT_slopePlus`, `tendsto_intervalLegendre_nhdsGT_slopeMinus`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Rockafellar 1D Convex Analysis and Restricted Legendre Transform -/

section ConvexLegendreToolkit

private lemma isOpen_ereal_Ioo (a b : EReal) :
    IsOpen {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} :=
  isOpen_Ioo.preimage continuous_coe_real_ereal

private lemma convex_ereal_Ioo (a b : EReal) :
    Convex ℝ {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} := by
  intro x hx y hy u v hu hv huv
  have hmin : min x y ≤ u * x + v * y :=
    calc min x y = u * min x y + v * min x y := by linear_combination -(min x y) * huv
      _ ≤ u * x + v * y := add_le_add (mul_le_mul_of_nonneg_left (min_le_left x y) hu)
          (mul_le_mul_of_nonneg_left (min_le_right x y) hv)
  have hmax : u * x + v * y ≤ max x y :=
    calc u * x + v * y ≤ u * max x y + v * max x y := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left x y) hu)
          (mul_le_mul_of_nonneg_left (le_max_right x y) hv)
      _ = max x y := by linear_combination (max x y) * huv
  refine ⟨lt_of_lt_of_le ?_ (EReal.coe_le_coe_iff.2 hmin),
    lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hmax) ?_⟩
  · rcases min_choice x y with h | h <;> simp [h, hx.1, hy.1]
  · rcases max_choice x y with h | h <;> simp [h, hx.2, hy.2]

private lemma ereal_neg_sInf (S : Set EReal) : -(sInf S) = sSup (Neg.neg '' S) := by
  refine le_antisymm
    (EReal.neg_le.2 <| le_sInf fun x hx ↦ EReal.neg_le.1 (le_sSup ⟨x, hx, rfl⟩))
    (sSup_le fun _ ⟨x, hx, h⟩ ↦ h ▸ EReal.neg_le_neg_iff.2 (sInf_le hx))

private lemma ereal_toReal_neg (x : EReal) : (-x).toReal = -x.toReal := by
  induction x using EReal.rec <;> simp

/-- Pointwise limits of eventually convex functions on `(a, b)` remain convex, and their
derivatives converge at every point `x₀ ∈ (a, b)` where the limit and eventually the approximants
are differentiable. -/
theorem tendsto_deriv_of_eventually_convexOn_tendsto {a b : EReal}
    {f : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hconv : ∀ᶠ (N : ℕ) in atTop, ConvexOn ℝ {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} (f N))
    (hpt : ∀ x ∈ {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b},
      Tendsto (fun N ↦ f N x) atTop (𝓝 (φ x)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (hdiff_f : ∀ᶠ (N : ℕ) in atTop, DifferentiableAt ℝ (f N) x₀)
    (hdiff_φ : DifferentiableAt ℝ φ x₀) :
    ConvexOn ℝ {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} φ ∧
      Tendsto (fun N ↦ deriv (f N) x₀) atTop (𝓝 (deriv φ x₀)) := by
  set J := {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}
  have hconv_φ : ConvexOn ℝ J φ := by
    refine ⟨convex_ereal_Ioo a b, fun x hx y hy u v hu hv huv ↦ ?_⟩
    refine le_of_tendsto_of_tendsto (hpt _ ((convex_ereal_Ioo a b) hx hy hu hv huv))
      (((hpt x hx).const_mul u).add ((hpt y hy).const_mul v)) ?_
    filter_upwards [hconv] with N hN using hN.2 hx hy hu hv huv
  refine ⟨hconv_φ, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨r₁, hr₁_pos, hr₁_J⟩ := Metric.mem_nhds_iff.1 ((isOpen_ereal_Ioo a b).mem_nhds hx₀)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhdsWithin_iff.1
    ((hasDerivAt_iff_tendsto_slope.1 hdiff_φ.hasDerivAt) (Metric.ball_mem_nhds _ (half_pos hε)))
  set h := min r₁ r₂ / 2
  have hh_pos : 0 < h := half_pos (lt_min hr₁_pos hr₂_pos)
  have h_lt1 : h < r₁ := (half_lt_self (lt_min hr₁_pos hr₂_pos)).trans_le (min_le_left _ _)
  have h_lt2 : h < r₂ := (half_lt_self (lt_min hr₁_pos hr₂_pos)).trans_le (min_le_right _ _)
  have hx_plus_J : x₀ + h ∈ J := hr₁_J (by simp [abs_of_pos hh_pos, h_lt1])
  have hx_minus_J : x₀ - h ∈ J := hr₁_J (by simp [abs_of_pos hh_pos, h_lt1])
  have hsl_plus : |slope φ x₀ (x₀ + h) - deriv φ x₀| < ε / 2 :=
    hr₂ ⟨by simp [abs_of_pos hh_pos, h_lt2], ne_of_gt (lt_add_of_pos_right x₀ hh_pos)⟩
  have hsl_minus : |slope φ (x₀ - h) x₀ - deriv φ x₀| < ε / 2 := by
    rw [slope_comm]
    exact hr₂ ⟨by simp [abs_of_pos hh_pos, h_lt2], ne_of_lt (sub_lt_self x₀ hh_pos)⟩
  have hlim_plus : Tendsto (fun N ↦ slope (f N) x₀ (x₀ + h)) atTop (𝓝 (slope φ x₀ (x₀ + h))) := by
    simp only [slope_def_field, add_sub_cancel_left]
    exact ((hpt _ hx_plus_J).sub (hpt _ hx₀)).div_const h
  have hlim_minus :
      Tendsto (fun N ↦ slope (f N) (x₀ - h) x₀) atTop (𝓝 (slope φ (x₀ - h) x₀)) := by
    simp only [slope_def_field, sub_sub_cancel x₀ h]
    exact ((hpt _ hx₀).sub (hpt _ hx_minus_J)).div_const h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 <| (hconv.and hdiff_f).and
    ((hlim_plus.eventually (Metric.ball_mem_nhds _ (half_pos hε))).and
      (hlim_minus.eventually (Metric.ball_mem_nhds _ (half_pos hε))))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨⟨hcN, hdN⟩, hpN, hmN⟩ := hN₀ N hN
  have hle_up := hcN.deriv_le_slope hx₀ hx_plus_J (lt_add_of_pos_right x₀ hh_pos) hdN
  have hle_lo := hcN.slope_le_deriv hx_minus_J hx₀ (sub_lt_self x₀ hh_pos) hdN
  simp only [Real.dist_eq] at hpN hmN ⊢
  rw [abs_lt] at hpN hmN hsl_plus hsl_minus ⊢
  exact ⟨by linarith, by linarith⟩

/-- Left endpoint derivative infimum `d_- := inf_{λ ∈ (a, b)} φ'(λ)` in `EReal`. -/
def slopeMinus (a b : EReal) (φ : ℝ → ℝ) : EReal :=
  sInf (((↑) : ℝ → EReal) '' (deriv φ '' {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}))

theorem slopeMinus_def (a b : EReal) (φ : ℝ → ℝ) :
    slopeMinus a b φ =
      sInf (((↑) : ℝ → EReal) '' (deriv φ '' {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b})) :=
  by rfl

/-- Right endpoint derivative supremum `d_+ := sup_{λ ∈ (a, b)} φ'(λ)` in `EReal`. -/
def slopePlus (a b : EReal) (φ : ℝ → ℝ) : EReal :=
  sSup (((↑) : ℝ → EReal) '' (deriv φ '' {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}))

theorem slopePlus_def (a b : EReal) (φ : ℝ → ℝ) :
    slopePlus a b φ =
      sSup (((↑) : ℝ → EReal) '' (deriv φ '' {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b})) :=
  by rfl

/-- Left endpoint value `φ_- := lim_{λ ↓ a, λ ∈ (a, b)} φ(λ)` in `EReal`. -/
def cgfMinus (a b : EReal) (φ : ℝ → ℝ) : EReal :=
  limsup (fun lam : ℝ ↦ (φ lam : EReal)) (Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] a))

theorem cgfMinus_def (a b : EReal) (φ : ℝ → ℝ) :
    cgfMinus a b φ = limsup (fun lam : ℝ ↦ (φ lam : EReal))
      (Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] a)) := by rfl

/-- Right endpoint value `φ_+ := lim_{λ ↑ b, λ ∈ (a, b)} φ(λ)` in `EReal`. -/
def cgfPlus (a b : EReal) (φ : ℝ → ℝ) : EReal :=
  limsup (fun lam : ℝ ↦ (φ lam : EReal)) (Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] b))

theorem cgfPlus_def (a b : EReal) (φ : ℝ → ℝ) :
    cgfPlus a b φ = limsup (fun lam : ℝ ↦ (φ lam : EReal))
      (Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] b)) := by rfl

/-- Restricted Fenchel–Legendre transform `I_{(a, b)}(w) := sup_{λ ∈ (a, b)} {w λ - φ(λ)}` valued
in `ℝ≥0∞`. -/
def intervalLegendre (a b : EReal) (φ : ℝ → ℝ) (w : ℝ) : ℝ≥0∞ :=
  sSup ((fun lam : ℝ ↦ ENNReal.ofReal (w * lam - φ lam)) ''
    {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b})

theorem intervalLegendre_def (a b : EReal) (φ : ℝ → ℝ) (w : ℝ) :
    intervalLegendre a b φ w = sSup ((fun lam : ℝ ↦ ENNReal.ofReal (w * lam - φ lam)) ''
      {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}) := by rfl

/-- Identification of `rateFunction` with `intervalLegendre` on `(λ_-, λ_+)`. -/
theorem rateFunction_eq_intervalLegendre {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) :
    rateFunction S S₀ L U R V =
      intervalLegendre (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
        (asymptoticCGF S U V) := by
  ext w; rw [rateFunction_def, intervalLegendre_def]; congr 2; ext lam
  exact mem_openEffectiveDomain_iff S S₀ L U R V lam

private lemma comap_nhdsWithin_Ioo_right_coe {a : EReal} {r : ℝ} (har : a < (r : EReal)) :
    Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a (r : EReal)] (r : EReal)) = 𝓝[<] r := by
  have heq : 𝓝[Set.Ioo a (r : EReal)] (r : EReal) = 𝓝[<] (r : EReal) := by
    rw [show Set.Ioo a (r : EReal) = Set.Iio (r : EReal) ∩ Set.Ioi a by ext x; simp [and_comm]]
    exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds har))
  rw [heq, nhdsWithin, EReal.nhds_coe, Filter.comap_inf,
    Filter.comap_map EReal.coe_injective, Filter.comap_principal,
    show ((↑) : ℝ → EReal) ⁻¹' Set.Iio (r : EReal) = Set.Iio r by ext x; simp, ← nhdsWithin]

private lemma comap_nhdsWithin_Ioo_right_top {a : EReal} (ha : a < ⊤) :
    Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a ⊤] ⊤) = atTop := by
  have heq : 𝓝[Set.Ioo a (⊤ : EReal)] (⊤ : EReal) = 𝓝[≠] (⊤ : EReal) := by
    rw [show Set.Ioo a (⊤ : EReal) = {(⊤ : EReal)}ᶜ ∩ Set.Ioi a by
      ext x; simp [lt_top_iff_ne_top, and_comm]]
    exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ha))
  rw [heq, EReal.nhdsWithin_top, Filter.comap_map EReal.coe_injective]

private lemma comap_nhdsWithin_Ioo_left_coe {b : EReal} {r : ℝ} (hrb : (r : EReal) < b) :
    Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo (r : EReal) b] (r : EReal)) = 𝓝[>] r := by
  have heq : 𝓝[Set.Ioo (r : EReal) b] (r : EReal) = 𝓝[>] (r : EReal) := by
    rw [show Set.Ioo (r : EReal) b = Set.Ioi (r : EReal) ∩ Set.Iio b by ext x; simp]
    exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hrb))
  rw [heq, nhdsWithin, EReal.nhds_coe, Filter.comap_inf,
    Filter.comap_map EReal.coe_injective, Filter.comap_principal,
    show ((↑) : ℝ → EReal) ⁻¹' Set.Ioi (r : EReal) = Set.Ioi r by ext x; simp, ← nhdsWithin]

private lemma comap_nhdsWithin_Ioo_left_bot {b : EReal} (hb : ⊥ < b) :
    Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo ⊥ b] ⊥) = atBot := by
  have heq : 𝓝[Set.Ioo (⊥ : EReal) b] (⊥ : EReal) = 𝓝[≠] (⊥ : EReal) := by
    rw [show Set.Ioo (⊥ : EReal) b = {(⊥ : EReal)}ᶜ ∩ Set.Iio b by ext x; simp [bot_lt_iff_ne_bot]]
    exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hb))
  rw [heq, EReal.nhdsWithin_bot, Filter.comap_map EReal.coe_injective]

private lemma deriv_neg_comp (φ : ℝ → ℝ) (x : ℝ) (h : DifferentiableAt ℝ φ (-x)) :
    deriv (fun t ↦ φ (-t)) x = -deriv φ (-x) := by
  simpa [Function.comp_def] using (h.hasDerivAt.comp x (hasDerivAt_neg x)).deriv

private lemma mem_ereal_Ioo_neg {a b : EReal} {x : ℝ}
    (hx : x ∈ {lam : ℝ | -b < (lam : EReal) ∧ (lam : EReal) < -a}) :
    -x ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} :=
  ⟨by simpa [EReal.coe_neg] using EReal.neg_lt_neg_iff.2 hx.2,
   by simpa [EReal.coe_neg] using EReal.neg_lt_neg_iff.2 hx.1⟩

private lemma convexOn_comp_neg {a b : EReal} {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} φ) :
    ConvexOn ℝ {lam : ℝ | -b < (lam : EReal) ∧ (lam : EReal) < -a} (fun t ↦ φ (-t)) :=
  ⟨convex_ereal_Ioo (-b) (-a), fun _ hx _ hy _ _ hu hv huv ↦ by
    simpa [smul_eq_mul, mul_neg, neg_add_rev, add_comm] using
      hconv.2 (mem_ereal_Ioo_neg hx) (mem_ereal_Ioo_neg hy) hu hv huv⟩

private lemma differentiableAt_comp_neg {a b : EReal} {φ : ℝ → ℝ}
    (hdiff : ∀ x ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}, DifferentiableAt ℝ φ x) :
    ∀ x ∈ {lam : ℝ | -b < (lam : EReal) ∧ (lam : EReal) < -a},
      DifferentiableAt ℝ (fun t ↦ φ (-t)) x := fun x hx ↦
  (hdiff (-x) (mem_ereal_Ioo_neg hx)).comp x differentiableAt_id.neg

private lemma map_neg_comap_nhdsWithin_Ioo_left {a b : EReal} (hab : a < b) :
    Filter.map Neg.neg (Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] a)) =
      Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo (-b) (-a)] (-a)) := by
  induction a using EReal.rec with
  | top => exact absurd hab (not_lt_of_ge le_top)
  | bot =>
    rw [comap_nhdsWithin_Ioo_left_bot hab, show (-⊥ : EReal) = ⊤ by simp,
      comap_nhdsWithin_Ioo_right_top (by simpa using EReal.neg_lt_neg_iff.2 hab),
      Filter.map_neg_atBot]
  | coe r =>
    rw [comap_nhdsWithin_Ioo_left_coe hab,
      show (-(r : EReal)) = ((-r : ℝ) : EReal) from (EReal.coe_neg r).symm,
      comap_nhdsWithin_Ioo_right_coe (by simpa [EReal.coe_neg] using EReal.neg_lt_neg_iff.2 hab)]
    simp

private lemma slopePlus_neg (a b : EReal) (φ : ℝ → ℝ)
    (hdiff : ∀ x ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}, DifferentiableAt ℝ φ x) :
    slopePlus (-b) (-a) (fun t ↦ φ (-t)) = -slopeMinus a b φ := by
  rw [slopePlus_def, slopeMinus_def, ereal_neg_sInf]
  congr 1; ext z; simp only [Set.mem_image]; constructor
  · rintro ⟨w, ⟨lam, hlam, rfl⟩, rfl⟩
    have hmem := mem_ereal_Ioo_neg hlam
    refine ⟨((deriv φ (-lam) : ℝ) : EReal), ⟨deriv φ (-lam), ⟨-lam, hmem, rfl⟩, rfl⟩, ?_⟩
    rw [deriv_neg_comp φ lam (hdiff (-lam) hmem), EReal.coe_neg]
  · rintro ⟨_, ⟨v, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    refine ⟨-deriv φ u, ⟨-u, mem_ereal_Ioo_neg (by simpa using hu), ?_⟩, EReal.coe_neg _⟩
    simpa using deriv_neg_comp φ (-u) (by simpa using hdiff u hu)

private lemma cgfPlus_neg (a b : EReal) (φ : ℝ → ℝ) (hab : a < b) :
    cgfPlus (-b) (-a) (fun t ↦ φ (-t)) = cgfMinus a b φ := by
  rw [cgfPlus_def, cgfMinus_def]
  induction a using EReal.rec with
  | top => exact absurd hab (not_lt_of_ge le_top)
  | bot =>
    rw [show (-⊥ : EReal) = ⊤ by simp,
      comap_nhdsWithin_Ioo_right_top (by simpa using EReal.neg_lt_neg_iff.2 hab),
      comap_nhdsWithin_Ioo_left_bot hab, ← Filter.map_neg_atTop]
    rfl
  | coe r =>
    rw [show (-(r : EReal)) = ((-r : ℝ) : EReal) from (EReal.coe_neg r).symm,
      comap_nhdsWithin_Ioo_right_coe (by simpa [EReal.coe_neg] using EReal.neg_lt_neg_iff.2 hab),
      comap_nhdsWithin_Ioo_left_coe hab,
      ← (show Filter.map Neg.neg (𝓝[<] (-r)) = 𝓝[>] r by simp)]
    rfl

private lemma intervalLegendre_neg (a b : EReal) (φ : ℝ → ℝ) (w : ℝ) :
    intervalLegendre (-b) (-a) (fun t ↦ φ (-t)) (-w) = intervalLegendre a b φ w := by
  rw [intervalLegendre_def, intervalLegendre_def]
  congr 1; ext y; simp only [Set.mem_image]; constructor
  · rintro ⟨lam, hlam, rfl⟩; exact ⟨-lam, mem_ereal_Ioo_neg hlam, by ring_nf⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨-u, mem_ereal_Ioo_neg (by simpa using hu), by simp [mul_neg]⟩

/-- Every 1D differentiable convex function on an open extended-real interval `(a, b)` has
continuous derivative on `(a, b)`. -/
theorem continuousOn_deriv_of_convexOn {a b : EReal} {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} φ)
    (hdiff : ∀ x ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}, DifferentiableAt ℝ φ x) :
    ContinuousOn (deriv φ) {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} := by
  set J := {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds_nhds.2 fun ε hε ↦ ?_)
  obtain ⟨r₁, hr₁_pos, hr₁_J⟩ := Metric.mem_nhds_iff.1 ((isOpen_ereal_Ioo a b).mem_nhds hx₀)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhdsWithin_iff.1
    ((hasDerivAt_iff_tendsto_slope.1 (hdiff x₀ hx₀).hasDerivAt)
      (Metric.ball_mem_nhds _ (half_pos hε)))
  set h := min r₁ r₂ / 2
  have hh_pos : 0 < h := half_pos (lt_min hr₁_pos hr₂_pos)
  have h_lt1 : h < r₁ := (half_lt_self (lt_min hr₁_pos hr₂_pos)).trans_le (min_le_left _ _)
  have h_lt2 : h < r₂ := (half_lt_self (lt_min hr₁_pos hr₂_pos)).trans_le (min_le_right _ _)
  have hx_plus : x₀ + h ∈ J := hr₁_J (by simp [abs_of_pos hh_pos, h_lt1])
  have hx_minus : x₀ - h ∈ J := hr₁_J (by simp [abs_of_pos hh_pos, h_lt1])
  have hsl_plus : slope φ x₀ (x₀ + h) < deriv φ x₀ + ε := by
    have := hr₂ ⟨by simp [abs_of_pos hh_pos, h_lt2], ne_of_gt (lt_add_of_pos_right x₀ hh_pos)⟩
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  have hsl_minus : deriv φ x₀ - ε < slope φ (x₀ - h) x₀ := by
    have := hr₂ ⟨by simp [abs_of_pos hh_pos, h_lt2], ne_of_lt (sub_lt_self x₀ hh_pos)⟩
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, ← slope_comm φ (x₀ - h) x₀] at this
    linarith [(abs_lt.1 this).1]
  have hcont_φ : ContinuousAt φ x₀ := (hdiff x₀ hx₀).continuousAt
  have hcont_up : ContinuousAt (fun y ↦ slope φ y (x₀ + h)) x₀ := by
    simp only [slope_def_field]
    exact (continuousAt_const.sub hcont_φ).div
      (continuousAt_const.sub continuousAt_id) (by linarith)
  have hcont_lo : ContinuousAt (fun y ↦ slope φ (x₀ - h) y) x₀ := by
    simp only [slope_def_field]
    exact (hcont_φ.sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.1 <|
    Filter.inter_mem ((isOpen_ereal_Ioo a b).mem_nhds hx₀) <|
      Filter.inter_mem (isOpen_Ioi.mem_nhds (sub_lt_self x₀ hh_pos)) <|
        Filter.inter_mem (isOpen_Iio.mem_nhds (lt_add_of_pos_right x₀ hh_pos)) <|
          Filter.inter_mem (hcont_up.eventually (isOpen_Iio.mem_nhds hsl_plus))
            (hcont_lo.eventually (isOpen_Ioi.mem_nhds hsl_minus))
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  obtain ⟨hyJ, hylt1, hylt2, hyup, hylo⟩ := hδ hy
  dsimp only [Set.mem_ofPred_eq] at hyup hylo
  have hle1 := hconv.deriv_le_slope hyJ hx_plus hylt2 (hdiff y hyJ)
  have hle2 := hconv.slope_le_deriv hx_minus hyJ hylt1 (hdiff y hyJ)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Right-endpoint monotonicity limit: `(deriv φ · : ℝ → EReal)` converges to `slopePlus a b φ`
along `λ ↑ b` in `(a, b)`. -/
theorem tendsto_deriv_slopePlus {a b : EReal} (hab : a < b) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} φ)
    (hdiff : ∀ x ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}, DifferentiableAt ℝ φ x) :
    Tendsto (fun lam : ℝ ↦ ((deriv φ lam : ℝ) : EReal))
      (Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] b)) (𝓝 (slopePlus a b φ)) := by
  set J := {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}
  have hmono : MonotoneOn (fun lam : ℝ ↦ ((deriv φ lam : ℝ) : EReal)) J := fun x hx y hy hxy ↦
    EReal.coe_le_coe_iff.2 (hconv.monotoneOn_deriv hdiff hx hy hxy)
  induction b using EReal.rec with
  | bot => exact absurd hab (not_lt_of_ge bot_le)
  | coe r =>
    rw [comap_nhdsWithin_Ioo_right_coe hab]
    refine tendsto_order.2 ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [slopePlus_def] at hz
      obtain ⟨_, ⟨v, ⟨x₀, hx₀, rfl⟩, rfl⟩, hzv⟩ := lt_sSup_iff.1 hz
      filter_upwards [Ioo_mem_nhdsLT (EReal.coe_lt_coe_iff.1 hx₀.2)] with x hx
      have hxJ : x ∈ J :=
        ⟨hx₀.1.trans (EReal.coe_lt_coe_iff.2 hx.1), EReal.coe_lt_coe_iff.2 hx.2⟩
      exact hzv.trans_le (hmono hx₀ hxJ hx.1.le)
    · obtain ⟨x₁, hx₁a, hx₁r⟩ := EReal.exists_between_coe_real hab
      filter_upwards [Ioo_mem_nhdsLT (EReal.coe_lt_coe_iff.1 hx₁r)] with x hx
      have hxJ : x ∈ J :=
        ⟨hx₁a.trans (EReal.coe_lt_coe_iff.2 hx.1), EReal.coe_lt_coe_iff.2 hx.2⟩
      have hle : ((deriv φ x : ℝ) : EReal) ≤ slopePlus a (r : EReal) φ := by
        rw [slopePlus_def]; exact le_sSup ⟨deriv φ x, ⟨x, hxJ, rfl⟩, rfl⟩
      exact hle.trans_lt hz
  | top =>
    rw [comap_nhdsWithin_Ioo_right_top hab]
    refine tendsto_order.2 ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [slopePlus_def] at hz
      obtain ⟨_, ⟨v, ⟨x₀, hx₀, rfl⟩, rfl⟩, hzv⟩ := lt_sSup_iff.1 hz
      filter_upwards [eventually_ge_atTop x₀] with x hx
      have hxJ : x ∈ J := ⟨hx₀.1.trans_le (EReal.coe_le_coe_iff.2 hx), EReal.coe_lt_top x⟩
      exact hzv.trans_le (hmono hx₀ hxJ hx)
    · obtain ⟨x₁, hx₁a, _⟩ := EReal.exists_between_coe_real hab
      filter_upwards [eventually_gt_atTop x₁] with x hx
      have hxJ : x ∈ J := ⟨hx₁a.trans (EReal.coe_lt_coe_iff.2 hx), EReal.coe_lt_top x⟩
      have hle : ((deriv φ x : ℝ) : EReal) ≤ slopePlus a ⊤ φ := by
        rw [slopePlus_def]; exact le_sSup ⟨deriv φ x, ⟨x, hxJ, rfl⟩, rfl⟩
      exact hle.trans_lt hz

/-- Left-endpoint monotonicity limit: `(deriv φ · : ℝ → EReal)` converges to `slopeMinus a b φ`
along `λ ↓ a` in `(a, b)`. -/
theorem tendsto_deriv_slopeMinus {a b : EReal} (hab : a < b) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} φ)
    (hdiff : ∀ x ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}, DifferentiableAt ℝ φ x) :
    Tendsto (fun lam : ℝ ↦ ((deriv φ lam : ℝ) : EReal))
      (Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] a)) (𝓝 (slopeMinus a b φ)) := by
  have ht := tendsto_deriv_slopePlus (EReal.neg_lt_neg_iff.2 hab)
    (convexOn_comp_neg hconv) (differentiableAt_comp_neg hdiff)
  rw [slopePlus_neg a b φ hdiff] at ht
  have hneg_tendsto :
      Tendsto (fun lam : ℝ ↦ -((deriv (fun t ↦ φ (-t)) (-lam) : ℝ) : EReal))
        (Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] a)) (𝓝 (slopeMinus a b φ)) := by
    simpa [Function.comp_def, neg_neg] using (continuous_neg.tendsto _).comp
      (ht.comp (map_neg_comap_nhdsWithin_Ioo_left hab).le)
  refine hneg_tendsto.congr' ?_
  filter_upwards [Filter.mem_comap.2 ⟨Set.Ioo a b, self_mem_nhdsWithin, fun _ h ↦ h⟩] with lam hlam
  rw [deriv_neg_comp φ (-lam) (by simpa using hdiff lam hlam), neg_neg, EReal.coe_neg, neg_neg]

private lemma tendsto_ereal_add_coe {α : Type*} {l : Filter α} {f : α → EReal} {g : α → ℝ}
    {S : EReal} {r : ℝ} (hf : Tendsto f l (𝓝 S)) (hg : Tendsto g l (𝓝 r)) :
    Tendsto (fun x ↦ f x + (g x : EReal)) l (𝓝 (S + (r : EReal))) := by
  induction S using EReal.rec with
  | bot =>
    rw [EReal.bot_add]
    refine EReal.tendsto_nhds_bot_iff_real.2 fun M ↦ ?_
    filter_upwards [EReal.tendsto_nhds_bot_iff_real.1 hf (M - 1 - (r + 1)),
      hg.eventually (isOpen_Iio.mem_nhds (lt_add_one r))] with x hx1 hx2
    calc f x + (g x : EReal)
        ≤ ((M - 1 - (r + 1) : ℝ) : EReal) + ((r + 1 : ℝ) : EReal) :=
          add_le_add hx1.le (EReal.coe_le_coe_iff.2 hx2.le)
      _ = ((M - 1 - (r + 1) + (r + 1) : ℝ) : EReal) := (EReal.coe_add _ _).symm
      _ < (M : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
  | top =>
    rw [EReal.top_add_coe]
    refine EReal.tendsto_nhds_top_iff_real.2 fun M ↦ ?_
    filter_upwards [EReal.tendsto_nhds_top_iff_real.1 hf (M + 1 - (r - 1)),
      hg.eventually (isOpen_Ioi.mem_nhds (sub_one_lt r))] with x hx1 hx2
    calc (M : EReal) < ((M + 1 - (r - 1) + (r - 1) : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.2 (by linarith)
      _ = ((M + 1 - (r - 1) : ℝ) : EReal) + ((r - 1 : ℝ) : EReal) := EReal.coe_add _ _
      _ ≤ f x + (g x : EReal) := add_le_add hx1.le (EReal.coe_le_coe_iff.2 hx2.le)
  | coe s =>
    rw [← EReal.coe_add]
    refine tendsto_order.2 ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨t, hzt, htsr⟩ := EReal.exists_between_coe_real hz
      have htsr' : t < s + r := EReal.coe_lt_coe_iff.1 htsr
      set δ := (s + r - t) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      filter_upwards [(tendsto_order.1 hf).1 ((s - δ : ℝ) : EReal)
          (EReal.coe_lt_coe_iff.2 (by linarith)),
        hg.eventually (isOpen_Ioi.mem_nhds (by linarith : r - δ < r))] with x hx1 hx2
      refine hzt.trans_le (le_trans ?_ (add_le_add hx1.le (EReal.coe_le_coe_iff.2 hx2.le)))
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp only [δ] at hx2 ⊢; linarith
    · obtain ⟨t, hsr, htz⟩ := EReal.exists_between_coe_real hz
      have hsr' : s + r < t := EReal.coe_lt_coe_iff.1 hsr
      set δ := (t - (s + r)) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      filter_upwards [(tendsto_order.1 hf).2 ((s + δ : ℝ) : EReal)
          (EReal.coe_lt_coe_iff.2 (by linarith)),
        hg.eventually (isOpen_Iio.mem_nhds (by linarith : r < r + δ))] with x hx1 hx2
      refine (add_le_add hx1.le (EReal.coe_le_coe_iff.2 hx2.le)).trans_lt ?_
      rw [← EReal.coe_add]
      exact (EReal.coe_le_coe_iff.2 (by dsimp only [δ] at hx2 ⊢; linarith)).trans_lt htz

/-- Right-endpoint value limit: `(φ · : ℝ → EReal)` converges to `cgfPlus a b φ` along `λ ↑ b`
whenever `a < 0 < b` and `φ` is convex on `(a, b)`. -/
theorem tendsto_cgfPlus {a b : EReal} (ha : a < 0) (hb : 0 < b) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} φ) :
    Tendsto (fun lam : ℝ ↦ (φ lam : EReal))
      (Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] b)) (𝓝 (cgfPlus a b φ)) := by
  set J := {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}
  have hab : a < b := ha.trans hb
  have h0J : (0 : ℝ) ∈ J :=
    show a < ((0 : ℝ) : EReal) ∧ ((0 : ℝ) : EReal) < b from ⟨by simpa using ha, by simpa using hb⟩
  suffices hEx : ∃ L : EReal, Tendsto (fun lam : ℝ ↦ (φ lam : EReal))
      (Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] b)) (𝓝 L) by
    obtain ⟨L, hL⟩ := hEx
    have : (Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] b)).NeBot := by
      induction b using EReal.rec with
      | bot => exact absurd hb (not_lt_of_ge bot_le)
      | coe r => rw [comap_nhdsWithin_Ioo_right_coe hab]; infer_instance
      | top => rw [comap_nhdsWithin_Ioo_right_top hab]; infer_instance
    rw [cgfPlus_def]; rwa [hL.limsup_eq]
  induction b using EReal.rec with
  | bot => exact absurd hb (not_lt_of_ge bot_le)
  | coe r =>
    have hr_pos : 0 < r := by simpa using hb
    rw [comap_nhdsWithin_Ioo_right_coe hab]
    obtain ⟨x_neg, hx_neg_a, hx_neg_0⟩ := EReal.exists_between_coe_real ha
    have hx_neg_lt : x_neg < 0 := by simpa using hx_neg_0
    have hx_neg_J : x_neg ∈ J := ⟨hx_neg_a, hx_neg_0.trans hb⟩
    set c := slope φ x_neg 0
    set ψ : ℝ → ℝ := fun x ↦ φ x - c * x
    have hψ_mono : MonotoneOn (fun x ↦ (ψ x : EReal)) (Set.Ioo 0 r) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      have hxJ : x ∈ J := ⟨ha.trans (EReal.coe_pos.2 hx.1), EReal.coe_lt_coe_iff.2 hx.2⟩
      have hyJ : y ∈ J := ⟨ha.trans (EReal.coe_pos.2 hy.1), EReal.coe_lt_coe_iff.2 hy.2⟩
      have hs1 : c ≤ slope φ 0 x := by
        dsimp [c]; rw [slope_comm φ x_neg 0]
        exact hconv.slope_mono h0J ⟨hx_neg_J, hx_neg_lt.ne⟩ ⟨hxJ, hx.1.ne'⟩
          (hx_neg_lt.trans hx.1).le
      have hs2 : slope φ 0 x ≤ slope φ x y := by
        rw [slope_comm φ 0 x]
        exact hconv.slope_mono hxJ ⟨h0J, hx.1.ne⟩ ⟨hyJ, hlt.ne'⟩ (hx.1.trans hlt).le
      have hsl : c ≤ (φ y - φ x) / (y - x) := by simpa [slope_def_field] using hs1.trans hs2
      have hmul := (le_div_iff₀ (sub_pos.2 hlt)).1 hsl
      exact EReal.coe_le_coe_iff.2 (by dsimp [ψ]; linarith)
    set S : EReal := ⨆ x ∈ Set.Ioo 0 r, (ψ x : EReal)
    have hψ_tend : Tendsto (fun x : ℝ ↦ (ψ x : EReal)) (𝓝[<] r) (𝓝 S) := by
      refine tendsto_order.2 ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · obtain ⟨x₀, hx₀_lt⟩ := lt_iSup_iff.1 hz
        obtain ⟨hx₀_mem, hx₀_z⟩ := lt_iSup_iff.1 hx₀_lt
        filter_upwards [Ioo_mem_nhdsLT hx₀_mem.2] with x hx
        exact hx₀_z.trans_le (hψ_mono hx₀_mem ⟨hx₀_mem.1.trans hx.1, hx.2⟩ hx.1.le)
      · filter_upwards [Ioo_mem_nhdsLT hr_pos] with x hx
        exact (le_iSup₂ (f := fun y (_ : y ∈ Set.Ioo 0 r) ↦ (ψ y : EReal)) x hx).trans_lt hz
    have hlin_tend : Tendsto (fun x : ℝ ↦ c * x) (𝓝[<] r) (𝓝 (c * r)) :=
      ((continuous_const.mul continuous_id).tendsto r).mono_left nhdsWithin_le_nhds
    refine ⟨S + ((c * r : ℝ) : EReal),
      (tendsto_ereal_add_coe hψ_tend hlin_tend).congr fun x ↦ ?_⟩
    rw [← EReal.coe_add]; simp [ψ]
  | top =>
    rw [comap_nhdsWithin_Ioo_right_top hab]
    by_cases hanti : AntitoneOn φ (Set.Ioi 0)
    · refine ⟨⨅ x ∈ Set.Ioi (0 : ℝ), (φ x : EReal),
        tendsto_order.2 ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact hz.trans_le (iInf₂_le (f := fun y (_ : y ∈ Set.Ioi (0 : ℝ)) ↦ (φ y : EReal)) x hx)
      · obtain ⟨x₀, hx₀_lt⟩ := iInf_lt_iff.1 hz
        obtain ⟨hx₀_pos, hx₀_z⟩ := iInf_lt_iff.1 hx₀_lt
        filter_upwards [eventually_ge_atTop x₀] with x hx
        exact (EReal.coe_le_coe_iff.2 (hanti hx₀_pos (hx₀_pos.trans_le hx) hx)).trans_lt hx₀_z
    · refine ⟨⊤, EReal.tendsto_nhds_top_iff_real.2 fun M ↦ ?_⟩
      simp only [AntitoneOn, not_forall, not_le] at hanti
      obtain ⟨x₁, hx₁, x₂, hx₂, hx12, hφ12⟩ := hanti
      have hlt12 : x₁ < x₂ :=
        lt_of_le_of_ne hx12 (fun h ↦ by subst h; exact lt_irrefl _ hφ12)
      set s := slope φ x₁ x₂
      have hs_pos : 0 < s := by
        dsimp [s]; rw [slope_def_field]; exact div_pos (sub_pos.2 hφ12) (sub_pos.2 hlt12)
      have hx₁J : x₁ ∈ J := ⟨ha.trans (EReal.coe_pos.2 hx₁), EReal.coe_lt_top x₁⟩
      have hx₂J : x₂ ∈ J := ⟨ha.trans (EReal.coe_pos.2 hx₂), EReal.coe_lt_top x₂⟩
      filter_upwards [eventually_gt_atTop (max x₂ (x₂ + (M - φ x₂ + 1) / s))] with x hx
      have hx_gt2 : x₂ < x := (le_max_left _ _).trans_lt hx
      have hx_bound : x₂ + (M - φ x₂ + 1) / s < x := (le_max_right _ _).trans_lt hx
      have hxJ : x ∈ J := ⟨ha.trans (EReal.coe_pos.2 (hx₂.trans hx_gt2)), EReal.coe_lt_top x⟩
      have hsl : s ≤ slope φ x₂ x := by
        dsimp [s]; rw [slope_comm φ x₁ x₂]
        exact hconv.slope_mono hx₂J ⟨hx₁J, hlt12.ne⟩ ⟨hxJ, hx_gt2.ne'⟩ (hlt12.trans hx_gt2).le
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hx_gt2)] at hsl
      have := (div_lt_iff₀ hs_pos).1 (by linarith : (M - φ x₂ + 1) / s < x - x₂)
      exact EReal.coe_lt_coe_iff.2 (by linarith)

/-- Left-endpoint value limit: `(φ · : ℝ → EReal)` converges to `cgfMinus a b φ` along `λ ↓ a`
whenever `a < 0 < b` and `φ` is convex on `(a, b)`. -/
theorem tendsto_cgfMinus {a b : EReal} (ha : a < 0) (hb : 0 < b) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} φ) :
    Tendsto (fun lam : ℝ ↦ (φ lam : EReal))
      (Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] a)) (𝓝 (cgfMinus a b φ)) := by
  have hab : a < b := ha.trans hb
  have ht := tendsto_cgfPlus (by simpa using EReal.neg_lt_neg_iff.2 hb)
    (by simpa using EReal.neg_lt_neg_iff.2 ha) (convexOn_comp_neg hconv)
  rw [cgfPlus_neg a b φ hab] at ht
  simpa [Function.comp_def] using ht.comp (map_neg_comap_nhdsWithin_Ioo_left hab).le

/-- Lower semicontinuity of the restricted Fenchel–Legendre transform `intervalLegendre a b φ`. -/
theorem lowerSemicontinuous_intervalLegendre (a b : EReal) (φ : ℝ → ℝ) :
    LowerSemicontinuous (intervalLegendre a b φ) := by
  have heq : intervalLegendre a b φ =
      fun w ↦ ⨆ lam : {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b},
        ENNReal.ofReal (w * lam.1 - φ lam.1) := by
    ext w; rw [intervalLegendre_def, sSup_image, iSup_subtype']
  rw [heq]
  exact lowerSemicontinuous_iSup fun lam ↦
    (ENNReal.continuous_ofReal.comp
      ((continuous_id.mul continuous_const).sub continuous_const)).lowerSemicontinuous

/-- Convexity of the restricted Fenchel–Legendre transform `intervalLegendre a b φ`. -/
theorem convexOn_intervalLegendre (a b : EReal) (φ : ℝ → ℝ) :
    ConvexOn ℝ≥0 Set.univ (intervalLegendre a b φ) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ p q _ _ hpq ↦ ?_⟩
  rw [intervalLegendre_def]
  refine sSup_le fun _ ⟨lam, hlam, h⟩ ↦ ?_
  subst h; dsimp only
  have hpq_real : (p : ℝ) + (q : ℝ) = 1 := by exact_mod_cast hpq
  have hlin : (p • w₁ + q • w₂) * lam - φ lam =
      (p : ℝ) * (w₁ * lam - φ lam) + (q : ℝ) * (w₂ * lam - φ lam) := by
    change ((p : ℝ) * w₁ + (q : ℝ) * w₂) * lam - φ lam = _
    linear_combination φ lam * hpq_real
  rw [hlin]
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_mul p.coe_nonneg, ENNReal.ofReal_mul q.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, intervalLegendre_def,
    intervalLegendre_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_sSup ⟨lam, hlam, rfl⟩) zero_le)
    (mul_le_mul_of_nonneg_left (le_sSup ⟨lam, hlam, rfl⟩) zero_le)

/-- When `0 ∈ (a, b)`, the restricted Fenchel–Legendre transform `intervalLegendre a b φ` is a good
rate function (lower semicontinuous with compact sublevel sets). -/
theorem isGoodRateFunction_intervalLegendre {a b : EReal} (ha : a < 0) (hb : 0 < b) (φ : ℝ → ℝ) :
    IsGoodRateFunction (intervalLegendre a b φ) where
  lowerSemicontinuous := lowerSemicontinuous_intervalLegendre a b φ
  isCompact_sublevel α hα := by
    have h0 : (0 : ℝ) ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} :=
      show a < ((0 : ℝ) : EReal) ∧ ((0 : ℝ) : EReal) < b from ⟨by simpa using ha, by simpa using hb⟩
    obtain ⟨r, hr_pos, hr_J⟩ := Metric.mem_nhds_iff.1 ((isOpen_ereal_Ioo a b).mem_nhds h0)
    set δ := r / 2
    have hδ_pos : 0 < δ := half_pos hr_pos
    have hδ_lt : δ < r := half_lt_self hr_pos
    have hδ_J : δ ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} :=
      hr_J (by simp [abs_of_pos hδ_pos, hδ_lt])
    have hmδ_J : -δ ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} :=
      hr_J (by simp [abs_of_pos hδ_pos, hδ_lt])
    refine isCompact_Icc (a := -(α.toReal + φ (-δ)) / δ) (b := (α.toReal + φ δ) / δ)
      |>.of_isClosed_subset
        ((lowerSemicontinuous_intervalLegendre a b φ).isClosed_preimage α) fun w hw ↦ ?_
    have hw' : intervalLegendre a b φ w ≤ α := hw
    have h1_le : ENNReal.ofReal (w * δ - φ δ) ≤ intervalLegendre a b φ w := by
      rw [intervalLegendre_def]; exact le_sSup ⟨δ, hδ_J, rfl⟩
    have h2_le : ENNReal.ofReal (w * (-δ) - φ (-δ)) ≤ intervalLegendre a b φ w := by
      rw [intervalLegendre_def]; exact le_sSup ⟨-δ, hmδ_J, rfl⟩
    have h1r := (ENNReal.ofReal_le_iff_le_toReal hα).1 (h1_le.trans hw')
    have h2r := (ENNReal.ofReal_le_iff_le_toReal hα).1 (h2_le.trans hw')
    exact Set.mem_Icc.2 ⟨(div_le_iff₀ hδ_pos).2 (by linarith), (le_div_iff₀ hδ_pos).2 (by linarith)⟩

/-- Exposed-point identity: if `η ∈ (a, b)` satisfies `w = deriv φ η`, then
`intervalLegendre a b φ w = ENNReal.ofReal (w * η - φ η)`. -/
theorem intervalLegendre_eq_of_deriv_eq {a b : EReal} {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} φ)
    {η w : ℝ} (hη : η ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b})
    (hdiff_η : DifferentiableAt ℝ φ η) (hw : w = deriv φ η) :
    intervalLegendre a b φ w = ENNReal.ofReal (w * η - φ η) := by
  rw [intervalLegendre_def]
  refine le_antisymm (sSup_le fun _ ⟨lam, hlam, h⟩ ↦ ?_) (le_sSup ⟨η, hη, rfl⟩)
  subst h; subst hw; refine ENNReal.ofReal_le_ofReal ?_
  rcases lt_trichotomy lam η with hlt | rfl | hgt
  · have hsl := hconv.slope_le_deriv hlam hη hlt hdiff_η
    rw [slope_def_field φ lam η, div_le_iff₀ (sub_pos.2 hlt)] at hsl; linarith
  · exact le_rfl
  · have hsl := hconv.deriv_le_slope hη hlam hgt hdiff_η
    rw [slope_def_field φ η lam, le_div_iff₀ (sub_pos.2 hgt)] at hsl; linarith

/-- Intermediate value property on `(d_-, d_+)`: for every `w` strictly between `slopeMinus a b φ`
and `slopePlus a b φ`, there exists `η ∈ (a, b)` with `deriv φ η = w`. -/
theorem exists_deriv_eq_of_mem_Ioo_slope {a b : EReal} {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} φ)
    (hdiff : ∀ x ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}, DifferentiableAt ℝ φ x)
    {w : ℝ} (hlo : slopeMinus a b φ < (w : EReal)) (hhi : (w : EReal) < slopePlus a b φ) :
    ∃ η ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}, deriv φ η = w := by
  set J := {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}
  rw [slopeMinus_def] at hlo; rw [slopePlus_def] at hhi
  obtain ⟨_, ⟨v₁, ⟨η₁, hη₁, rfl⟩, rfl⟩, hv₁⟩ := sInf_lt_iff.1 hlo
  obtain ⟨_, ⟨v₂, ⟨η₂, hη₂, rfl⟩, rfl⟩, hv₂⟩ := lt_sSup_iff.1 hhi
  have hv₁' : deriv φ η₁ < w := EReal.coe_lt_coe_iff.1 hv₁
  have hv₂' : w < deriv φ η₂ := EReal.coe_lt_coe_iff.1 hv₂
  have hle : η₁ ≤ η₂ := by
    by_contra h
    exact not_lt_of_ge (hconv.monotoneOn_deriv hdiff hη₂ hη₁ (le_of_not_ge h)) (hv₁'.trans hv₂')
  have hsub : Set.Icc η₁ η₂ ⊆ J := (convex_ereal_Ioo a b).ordConnected.out hη₁ hη₂
  obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Icc hle
    ((continuousOn_deriv_of_convexOn hconv hdiff).mono hsub) ⟨hv₁'.le, hv₂'.le⟩
  exact ⟨η, hsub hη_mem, hη_eq⟩

/-- Right boundary continuity of `intervalLegendre` at `w_+ := (slopePlus a b φ).toReal`:
`lim_{v ↑ w_+} I_J(v) = I_J(w_+)`. -/
theorem tendsto_intervalLegendre_nhdsLT_slopePlus {a b : EReal} (ha : a < 0) (hb : 0 < b)
    {φ : ℝ → ℝ} (hconv : ConvexOn ℝ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} φ)
    (hdiff : ∀ x ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}, DifferentiableAt ℝ φ x)
    (hlt : slopeMinus a b φ < slopePlus a b φ) (htop : slopePlus a b φ < ⊤) :
    Tendsto (intervalLegendre a b φ) (𝓝[<] (slopePlus a b φ).toReal)
      (𝓝 (intervalLegendre a b φ (slopePlus a b φ).toReal)) := by
  set I_J := intervalLegendre a b φ
  set w_plus := (slopePlus a b φ).toReal
  have h0J : (0 : ℝ) ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} :=
    show a < ((0 : ℝ) : EReal) ∧ ((0 : ℝ) : EReal) < b from ⟨by simpa using ha, by simpa using hb⟩
  have hbot : ⊥ < slopePlus a b φ := by
    rw [slopePlus_def]
    exact (EReal.bot_lt_coe (deriv φ 0)).trans_le (le_sSup ⟨deriv φ 0, ⟨0, h0J, rfl⟩, rfl⟩)
  have hw_coe : (w_plus : EReal) = slopePlus a b φ := EReal.coe_toReal htop.ne hbot.ne'
  have hlsc := (lowerSemicontinuous_intervalLegendre a b φ) w_plus
  refine tendsto_order.2 ⟨fun y hy ↦ nhdsWithin_le_nhds (hlsc y hy), fun y hy ↦ ?_⟩
  have hI_lt_top : I_J w_plus ≠ ⊤ := (hy.trans_le le_top).ne
  obtain ⟨v₀, hv₀_lo, hv₀_hi⟩ := EReal.exists_between_coe_real hlt
  have hv₀_lt : v₀ < w_plus := EReal.coe_lt_coe_iff.1 (hv₀_hi.trans_eq hw_coe.symm)
  obtain ⟨η₀, hη₀, hderiv₀⟩ := exists_deriv_eq_of_mem_Ioo_slope hconv hdiff hv₀_lo hv₀_hi
  have hI_v₀ : I_J v₀ ≠ ⊤ := by
    dsimp only [I_J]; rw [intervalLegendre_eq_of_deriv_eq hconv hη₀ (hdiff η₀ hη₀) hderiv₀.symm]
    exact ENNReal.ofReal_ne_top
  let g : ℝ → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal ((w_plus - v) / (w_plus - v₀)) * I_J v₀ +
      ENNReal.ofReal ((v - v₀) / (w_plus - v₀)) * I_J w_plus
  have hg_cont : ContinuousAt g w_plus := by
    have hc1 : ContinuousAt (fun v : ℝ ↦ ENNReal.ofReal ((w_plus - v) / (w_plus - v₀))) w_plus :=
      ENNReal.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.sub continuousAt_id).div_const _)
    have hc2 : ContinuousAt (fun v : ℝ ↦ ENNReal.ofReal ((v - v₀) / (w_plus - v₀))) w_plus :=
      ENNReal.continuous_ofReal.continuousAt.comp
        ((continuousAt_id.sub continuousAt_const).div_const _)
    exact (ENNReal.Tendsto.mul_const hc1 (.inr hI_v₀)).add
      (ENNReal.Tendsto.mul_const hc2 (.inr hI_lt_top))
  have hg_val : g w_plus = I_J w_plus := by
    dsimp [g]
    rw [sub_self, zero_div, ENNReal.ofReal_zero, zero_mul, zero_add,
      div_self (sub_ne_zero.2 hv₀_lt.ne'), ENNReal.ofReal_one, one_mul]
  filter_upwards [Ioo_mem_nhdsLT hv₀_lt,
    nhdsWithin_le_nhds (hg_cont.eventually (isOpen_Iio.mem_nhds (hg_val.symm ▸ hy)))]
    with v hv hv_lt
  set p : ℝ≥0 := ⟨(w_plus - v) / (w_plus - v₀),
    div_nonneg (sub_nonneg.2 hv.2.le) (sub_nonneg.2 hv₀_lt.le)⟩
  set q : ℝ≥0 := ⟨(v - v₀) / (w_plus - v₀),
    div_nonneg (sub_nonneg.2 hv.1.le) (sub_nonneg.2 hv₀_lt.le)⟩
  have hne : w_plus - v₀ ≠ 0 := sub_ne_zero.2 hv₀_lt.ne'
  have hpq : p + q = 1 := by
    ext; change (w_plus - v) / (w_plus - v₀) + (v - v₀) / (w_plus - v₀) = 1; field_simp; ring
  have hv_eq : p • v₀ + q • w_plus = v := by
    change (w_plus - v) / (w_plus - v₀) * v₀ + (v - v₀) / (w_plus - v₀) * w_plus = v
    field_simp; ring
  have hle_conv : I_J (p • v₀ + q • w_plus) ≤ p • I_J v₀ + q • I_J w_plus :=
    (convexOn_intervalLegendre a b φ).2 trivial trivial p.coe_nonneg q.coe_nonneg hpq
  rw [hv_eq, ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal] at hle_conv
  exact hle_conv.trans_lt hv_lt

/-- Left boundary continuity of `intervalLegendre` at `w_- := (slopeMinus a b φ).toReal`:
`lim_{v ↓ w_-} I_J(v) = I_J(w_-)`. -/
theorem tendsto_intervalLegendre_nhdsGT_slopeMinus {a b : EReal} (ha : a < 0) (hb : 0 < b)
    {φ : ℝ → ℝ} (hconv : ConvexOn ℝ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} φ)
    (hdiff : ∀ x ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}, DifferentiableAt ℝ φ x)
    (hbot : ⊥ < slopeMinus a b φ) (hlt : slopeMinus a b φ < slopePlus a b φ) :
    Tendsto (intervalLegendre a b φ) (𝓝[>] (slopeMinus a b φ).toReal)
      (𝓝 (intervalLegendre a b φ (slopeMinus a b φ).toReal)) := by
  have hconv_neg := convexOn_comp_neg hconv
  have hdiff_neg := differentiableAt_comp_neg hdiff
  have hsp := slopePlus_neg a b φ hdiff
  have hlt' : slopeMinus (-b) (-a) (fun t ↦ φ (-t)) <
      slopePlus (-b) (-a) (fun t ↦ φ (-t)) := by
    have h1 := slopePlus_neg (-b) (-a) (fun t ↦ φ (-t)) hdiff_neg
    rw [neg_neg, neg_neg, show (fun t ↦ φ (- -t)) = φ from funext fun _ ↦ by simp] at h1
    rw [neg_eq_iff_eq_neg.1 h1.symm, hsp]; exact EReal.neg_lt_neg_iff.2 hlt
  have ht := tendsto_intervalLegendre_nhdsLT_slopePlus
    (by simpa using EReal.neg_lt_neg_iff.2 hb) (by simpa using EReal.neg_lt_neg_iff.2 ha)
    hconv_neg hdiff_neg hlt' (by rw [hsp]; simpa using EReal.neg_lt_neg_iff.2 hbot)
  rw [hsp, ereal_toReal_neg, intervalLegendre_neg] at ht
  refine (ht.comp (show Filter.map Neg.neg (𝓝[>] (slopeMinus a b φ).toReal) =
      𝓝[<] (-(slopeMinus a b φ).toReal) by simp).le).congr' ?_
  filter_upwards with x using intervalLegendre_neg a b φ x

/-- Right affine stretch of `intervalLegendre` when `slopePlus a b φ < w`:
if `b = ⊤` then `intervalLegendre a b φ w = ⊤`, whereas if `b < ⊤` then `cgfPlus a b φ` is finite
(`⊥ < cgfPlus a b φ` and `cgfPlus a b φ < ⊤`) and
`intervalLegendre a b φ w = ENNReal.ofReal (w * b.toReal - (cgfPlus a b φ).toReal)`. -/
theorem intervalLegendre_of_slopePlus_lt {a b : EReal} (ha : a < 0) (hb : 0 < b) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} φ)
    (hdiff : ∀ x ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}, DifferentiableAt ℝ φ x)
    (hφ0 : φ 0 = 0) {w : ℝ} (hw : slopePlus a b φ < (w : EReal)) :
    (b = ⊤ → intervalLegendre a b φ w = ⊤) ∧
      (b < ⊤ → ⊥ < cgfPlus a b φ ∧ cgfPlus a b φ < ⊤ ∧
        intervalLegendre a b φ w =
          ENNReal.ofReal (w * b.toReal - (cgfPlus a b φ).toReal)) := by
  set J := {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}
  have hab : a < b := ha.trans hb
  have h0J : (0 : ℝ) ∈ J :=
    show a < ((0 : ℝ) : EReal) ∧ ((0 : ℝ) : EReal) < b from ⟨by simpa using ha, by simpa using hb⟩
  have hbot_d : ⊥ < slopePlus a b φ := by
    rw [slopePlus_def]
    exact (EReal.bot_lt_coe (deriv φ 0)).trans_le (le_sSup ⟨deriv φ 0, ⟨0, h0J, rfl⟩, rfl⟩)
  have htop_d : slopePlus a b φ < ⊤ := hw.trans (EReal.coe_lt_top w)
  set d_plus := (slopePlus a b φ).toReal
  have hd_coe : (d_plus : EReal) = slopePlus a b φ := EReal.coe_toReal htop_d.ne hbot_d.ne'
  have hd_lt_w : d_plus < w := EReal.coe_lt_coe_iff.1 (hd_coe.trans_lt hw)
  have hderiv_le : ∀ lam ∈ J, deriv φ lam ≤ d_plus := fun lam hlam ↦ by
    have hmem : ((deriv φ lam : ℝ) : EReal) ≤ slopePlus a b φ := by
      rw [slopePlus_def]; exact le_sSup ⟨deriv φ lam, ⟨lam, hlam, rfl⟩, rfl⟩
    exact EReal.coe_le_coe_iff.1 (hmem.trans_eq hd_coe.symm)
  have hg_mono : MonotoneOn (fun lam ↦ w * lam - φ lam) J := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    have hsl0 := (hconv.slope_le_deriv hx hy hlt (hdiff y hy)).trans (hderiv_le y hy)
    rw [slope_def_field φ x y, div_le_iff₀ (sub_pos.2 hlt)] at hsl0
    linarith [mul_le_mul_of_nonneg_right hd_lt_w.le (sub_pos.2 hlt).le]
  refine ⟨fun hb_top ↦ ?_, fun hb_lt ↦ ?_⟩
  · rw [intervalLegendre_def]
    refine eq_top_iff.2 (le_of_forall_lt fun y hy ↦ ?_)
    lift y to ℝ≥0 using hy.ne
    set lam : ℝ := max 1 (((y : ℝ) + 1) / (w - d_plus))
    have hlam_pos : 0 < lam := zero_lt_one.trans_le (le_max_left _ _)
    have hlam_J : lam ∈ J := ⟨ha.trans (EReal.coe_pos.2 hlam_pos), hb_top ▸ EReal.coe_lt_top lam⟩
    have hφ_ub : φ lam ≤ lam * d_plus := by
      have hsl0 := (hconv.slope_le_deriv h0J hlam_J hlam_pos (hdiff lam hlam_J)).trans
        (hderiv_le lam hlam_J)
      rw [slope_def_field φ 0 lam, div_le_iff₀ (sub_pos.2 hlam_pos)] at hsl0; linarith [hφ0]
    have hval : (y : ℝ) + 1 ≤ w * lam - φ lam := by
      have h1 : (y : ℝ) + 1 ≤ (w - d_plus) * lam := by
        rw [mul_comm, ← div_le_iff₀ (sub_pos.2 hd_lt_w)]; exact le_max_right _ _
      linarith
    have hlt_y : (y : ℝ≥0∞) < ENNReal.ofReal (w * lam - φ lam) :=
      calc (y : ℝ≥0∞) = ENNReal.ofReal (y : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        _ < ENNReal.ofReal ((y : ℝ) + 1) :=
          ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 (by linarith)
        _ ≤ ENNReal.ofReal (w * lam - φ lam) := ENNReal.ofReal_le_ofReal hval
    exact hlt_y.trans_le (le_sSup ⟨lam, hlam_J, rfl⟩)
  · set r := b.toReal
    have hr_coe : (r : EReal) = b :=
      EReal.coe_toReal hb_lt.ne (EReal.bot_lt_coe 0 |>.trans hb).ne'
    have hr_pos : 0 < r := EReal.coe_pos.1 (hr_coe.symm ▸ hb)
    have ht_cgf : Tendsto (fun lam : ℝ ↦ (φ lam : EReal)) (𝓝[<] r) (𝓝 (cgfPlus a b φ)) := by
      have := tendsto_cgfPlus ha hb hconv
      rwa [← hr_coe, comap_nhdsWithin_Ioo_right_coe (hr_coe.symm ▸ hab), hr_coe] at this
    have h_ub_ev : ∀ᶠ lam in 𝓝[<] r,
        (φ lam : EReal) ≤ ((max 0 (r * d_plus) : ℝ) : EReal) := by
      filter_upwards [Ioo_mem_nhdsLT hr_pos] with lam hlam
      have hlam_J : lam ∈ J :=
        ⟨ha.trans (EReal.coe_pos.2 hlam.1), hr_coe ▸ EReal.coe_lt_coe_iff.2 hlam.2⟩
      have hsl0 := (hconv.slope_le_deriv h0J hlam_J hlam.1 (hdiff lam hlam_J)).trans
        (hderiv_le lam hlam_J)
      rw [slope_def_field φ 0 lam, div_le_iff₀ (sub_pos.2 hlam.1)] at hsl0
      refine EReal.coe_le_coe_iff.2 ((by linarith [hφ0] : φ lam ≤ lam * d_plus).trans ?_)
      rcases le_or_gt 0 d_plus with hd0 | hdn
      · exact (mul_le_mul_of_nonneg_right hlam.2.le hd0).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hlam.1.le hdn.le).trans (le_max_left _ _)
    have h_lb_ev : ∀ᶠ lam in 𝓝[<] r,
        ((min 0 (r * deriv φ 0) : ℝ) : EReal) ≤ (φ lam : EReal) := by
      filter_upwards [Ioo_mem_nhdsLT hr_pos] with lam hlam
      have hlam_J : lam ∈ J :=
        ⟨ha.trans (EReal.coe_pos.2 hlam.1), hr_coe ▸ EReal.coe_lt_coe_iff.2 hlam.2⟩
      have hsl0 := hconv.deriv_le_slope h0J hlam_J hlam.1 (hdiff 0 h0J)
      rw [slope_def_field φ 0 lam, le_div_iff₀ (sub_pos.2 hlam.1)] at hsl0
      refine EReal.coe_le_coe_iff.2 (le_trans ?_ (by linarith [hφ0] : lam * deriv φ 0 ≤ φ lam))
      rcases le_or_gt 0 (deriv φ 0) with hd0 | hdn
      · exact (min_le_left _ _).trans (mul_nonneg hlam.1.le hd0)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hlam.2.le hdn.le)
    have hcgf_bot : ⊥ < cgfPlus a b φ :=
      (EReal.bot_lt_coe _).trans_le (ge_of_tendsto ht_cgf h_lb_ev)
    have hcgf_top : cgfPlus a b φ < ⊤ :=
      (le_of_tendsto ht_cgf h_ub_ev).trans_lt (EReal.coe_lt_top _)
    refine ⟨hcgf_bot, hcgf_top, ?_⟩
    set φ_plus := (cgfPlus a b φ).toReal
    have hφ_coe : (φ_plus : EReal) = cgfPlus a b φ := EReal.coe_toReal hcgf_top.ne hcgf_bot.ne'
    have ht_real : Tendsto φ (𝓝[<] r) (𝓝 φ_plus) := EReal.tendsto_coe.1 (hφ_coe.symm ▸ ht_cgf)
    have ht_g : Tendsto (fun lam ↦ w * lam - φ lam) (𝓝[<] r) (𝓝 (w * r - φ_plus)) :=
      (((continuous_const.mul continuous_id).tendsto r).mono_left nhdsWithin_le_nhds).sub ht_real
    rw [intervalLegendre_def]
    refine le_antisymm (sSup_le fun _ ⟨lam₀, hlam₀, h⟩ ↦ ?_) ?_
    · subst h; refine ENNReal.ofReal_le_ofReal (ge_of_tendsto ht_g ?_)
      filter_upwards [Ioo_mem_nhdsLT (EReal.coe_lt_coe_iff.1 (hr_coe.symm ▸ hlam₀.2))]
        with lam hlam
      exact hg_mono hlam₀
        ⟨hlam₀.1.trans (EReal.coe_lt_coe_iff.2 hlam.1), hr_coe ▸ EReal.coe_lt_coe_iff.2 hlam.2⟩
        hlam.1.le
    · refine le_of_tendsto (ENNReal.continuous_ofReal.tendsto _ |>.comp ht_g) ?_
      filter_upwards [Ioo_mem_nhdsLT hr_pos] with lam hlam
      exact le_sSup ⟨lam,
        ⟨ha.trans (EReal.coe_pos.2 hlam.1), hr_coe ▸ EReal.coe_lt_coe_iff.2 hlam.2⟩, rfl⟩

/-- Left affine stretch of `intervalLegendre` when `w < slopeMinus a b φ`:
if `a = ⊥` then `intervalLegendre a b φ w = ⊤`, whereas if `⊥ < a` then `cgfMinus a b φ` is finite
(`⊥ < cgfMinus a b φ` and `cgfMinus a b φ < ⊤`) and
`intervalLegendre a b φ w = ENNReal.ofReal (w * a.toReal - (cgfMinus a b φ).toReal)`. -/
theorem intervalLegendre_of_lt_slopeMinus {a b : EReal} (ha : a < 0) (hb : 0 < b) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} φ)
    (hdiff : ∀ x ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b}, DifferentiableAt ℝ φ x)
    (hφ0 : φ 0 = 0) {w : ℝ} (hw : (w : EReal) < slopeMinus a b φ) :
    (a = ⊥ → intervalLegendre a b φ w = ⊤) ∧
      (⊥ < a → ⊥ < cgfMinus a b φ ∧ cgfMinus a b φ < ⊤ ∧
        intervalLegendre a b φ w =
          ENNReal.ofReal (w * a.toReal - (cgfMinus a b φ).toReal)) := by
  have hab : a < b := ha.trans hb
  have hw' : slopePlus (-b) (-a) (fun t ↦ φ (-t)) < ((-w : ℝ) : EReal) := by
    rw [slopePlus_neg a b φ hdiff, EReal.coe_neg]; exact EReal.neg_lt_neg_iff.2 hw
  obtain ⟨h1, h2⟩ := intervalLegendre_of_slopePlus_lt
    (by simpa using EReal.neg_lt_neg_iff.2 hb) (by simpa using EReal.neg_lt_neg_iff.2 ha)
    (convexOn_comp_neg hconv) (differentiableAt_comp_neg hdiff) (by simpa using hφ0) hw'
  rw [intervalLegendre_neg] at h1 h2
  refine ⟨fun ha_bot ↦ h1 (by simp [ha_bot]), fun ha_gt ↦ ?_⟩
  obtain ⟨hb1, hb2, heq⟩ := h2 (by simpa using EReal.neg_lt_neg_iff.2 ha_gt)
  rw [cgfPlus_neg a b φ hab] at hb1 hb2 heq
  rw [ereal_toReal_neg, neg_mul_neg] at heq
  exact ⟨hb1, hb2, heq⟩

end ConvexLegendreToolkit

/-! ### 2. Speed-Shift, Open-Ball, Borel, and Tilted Upper LDP Engine -/

section TiltedUpperLDP

private lemma ereal_le_sub_of_add_le_coe {x y : EReal} {u : ℝ} (h : (u : EReal) + x ≤ y) :
    x ≤ y - (u : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot u)] at h
    rw [eq_top_iff.2 h, sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe]
  | coe a =>
    induction y using EReal.rec with
    | bot => rw [← EReal.coe_add] at h; exact absurd h (not_le_of_gt (EReal.bot_lt_coe _))
    | top => exact le_top
    | coe b =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith

private lemma hasLDP_inv_nat_iff_add {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (I : X → ℝ≥0∞) (k : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ I ↔
      HasLDP atTop (fun n : ℕ ↦ ((n + k : ℝ≥0))⁻¹) (fun n ↦ μ (n + k)) I := by
  have hshift_inf (S : Set X) :
      liminf
          (fun n : ℕ ↦ ((((n + k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ (n + k) S))
          atTop =
        liminf (fun N : ℕ ↦ ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ N S)) atTop := by
    simpa only [Nat.cast_add] using Filter.liminf_nat_add
      (fun N : ℕ ↦ ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ N S)) k
  have hshift_sup (S : Set X) :
      limsup
          (fun n : ℕ ↦ ((((n + k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ (n + k) S))
          atTop =
        limsup (fun N : ℕ ↦ ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ N S)) atTop := by
    simpa only [Nat.cast_add] using Filter.limsup_nat_add
      (fun N : ℕ ↦ ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ N S)) k
  exact ⟨fun h ↦ ⟨h.lowerSemicontinuous, fun G hG ↦ by rw [hshift_inf]; exact h.lower_bound G hG,
      fun F hF ↦ by rw [hshift_sup]; exact h.upper_bound F hF⟩,
    fun h ↦ ⟨h.lowerSemicontinuous, fun G hG ↦ by rw [← hshift_inf]; exact h.lower_bound G hG,
      fun F hF ↦ by rw [← hshift_sup]; exact h.upper_bound F hF⟩⟩

/-- Shifting a sequential LDP at speed `1 / N` along `atTop` by `+ 1` preserves `HasLDP`. -/
theorem hasLDP_inv_nat_iff_succ {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (I : X → ℝ≥0∞) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ I ↔
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun n ↦ μ (n + 1)) I := by
  simpa using hasLDP_inv_nat_iff_add μ I 1

/-- Shifting a sequential LDP at speed `1 / N` along `atTop` by `+ 2` preserves `HasLDP`. -/
theorem hasLDP_inv_nat_iff_add_two {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (I : X → ℝ≥0∞) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ I ↔
      HasLDP atTop (fun n : ℕ ↦ ((n + 2 : ℝ≥0))⁻¹) (fun n ↦ μ (n + 2)) I := by
  simpa using hasLDP_inv_nat_iff_add μ I 2

/-- On `ℝ`, the open-set LDP lower bound is equivalent to the open-interval lower bound
`-I(w) ≤ liminf_{N → ∞} (1/N) ln μ_N((w - δ, w + δ))` for all `w ∈ ℝ` and `δ > 0`. -/
theorem lower_bound_open_iff_Ioo (μ : ℕ → Measure ℝ) (I : ℝ → ℝ≥0∞) :
    (∀ G : Set ℝ, IsOpen G →
      -((⨅ w ∈ G, I w : ℝ≥0∞) : EReal) ≤
        liminf (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ N G)) atTop) ↔
    (∀ (w : ℝ) {δ : ℝ}, 0 < δ →
      -(I w : EReal) ≤
        liminf (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (μ N (Set.Ioo (w - δ) (w + δ)))) atTop) := by
  constructor
  · intro h w δ hδ
    have hle : (⨅ u ∈ Set.Ioo (w - δ) (w + δ), I u) ≤ I w :=
      iInf₂_le (f := fun u (_ : u ∈ Set.Ioo (w - δ) (w + δ)) ↦ I u) w ⟨by linarith, by linarith⟩
    exact (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hle)).trans
      (h _ isOpen_Ioo)
  · intro h G hG
    rw [EReal.neg_le]; simp_rw [EReal.coe_ennreal_iInf]
    refine le_iInf₂ fun w hw ↦ EReal.neg_le.1 ?_
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 hG w hw
    have hsub : Set.Ioo (w - δ) (w + δ) ⊆ G := fun x hx ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine (h w hδ_pos).trans (liminf_le_liminf (Eventually.of_forall fun N ↦ ?_))
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
      (EReal.coe_nonneg.2 (inv_nonneg.2 (Nat.cast_nonneg N)))

/-- Any `HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ I` implies the interior/closure sandwich
inequalities for every subset `B ⊆ ℝ`. -/
theorem hasLDP_borel_bounds {μ : ℕ → Measure ℝ} {I : ℝ → ℝ≥0∞}
    (h : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ I) {B : Set ℝ} :
    -((⨅ w ∈ interior B, I w : ℝ≥0∞) : EReal) ≤
      liminf (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ N B)) atTop ∧
    limsup (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ N B)) atTop ≤
      -((⨅ w ∈ closure B, I w : ℝ≥0∞) : EReal) := by
  have hcoe : ∀ N : ℕ, ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) = (((N : ℝ)⁻¹ : ℝ) : EReal) :=
    fun N ↦ by rw [NNReal.coe_inv, NNReal.coe_natCast]
  refine ⟨?_, ?_⟩
  · have hlow := h.lower_bound (interior B) isOpen_interior
    simp_rw [hcoe] at hlow
    refine hlow.trans (liminf_le_liminf (Eventually.of_forall fun N ↦ ?_))
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono interior_subset))
      (EReal.coe_nonneg.2 (inv_nonneg.2 (Nat.cast_nonneg N)))
  · have hup := h.upper_bound (closure B) isClosed_closure
    simp_rw [hcoe] at hup
    refine (limsup_le_limsup (Eventually.of_forall fun N ↦ ?_)).trans hup
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono subset_closure))
      (EReal.coe_nonneg.2 (inv_nonneg.2 (Nat.cast_nonneg N)))

private lemma tiltedLimsupCGF_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} {η : ℝ}
    (hint : ∀ᶠ (N : ℕ) in atTop, Integrable (fun ω ↦ Real.exp (η * W N ω)) P) :
    tiltedLimsupCGF P W η 0 = 0 := by
  rw [tiltedLimsupCGF_def]
  have hev : ∀ᶠ (N : ℕ) in atTop,
      (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (0 * W N ω)) ∂tiltedProb P W η N) = 0 := by
    filter_upwards [hint] with N hN
    have : IsProbabilityMeasure (tiltedProb P W η N) := by
      rw [tiltedProb_def]; exact isProbabilityMeasure_tilted hN
    simp [measure_univ]
  rw [limsup_congr hev, limsup_const]

private lemma lowerSemicontinuous_tiltedRate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : ℕ → Ω → ℝ) (η : ℝ) :
    LowerSemicontinuous (tiltedRate P W η) := by
  rw [show tiltedRate P W η = fun w ↦
      ⨆ lam : ℝ, (((w * lam : ℝ) : EReal) - tiltedLimsupCGF P W η lam).toENNReal from
    funext fun _ ↦ tiltedRate_def _ _ _ _]
  refine lowerSemicontinuous_iSup fun lam ↦ ?_
  induction tiltedLimsupCGF P W η lam using EReal.rec with
  | bot =>
    have hbot : (fun w : ℝ ↦ (((w * lam : ℝ) : EReal) - ⊥).toENNReal) = fun _ ↦ ⊤ := by
      ext w; rw [sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; simp
    rw [hbot]; exact lowerSemicontinuous_const
  | top =>
    have htop : (fun w : ℝ ↦ (((w * lam : ℝ) : EReal) - ⊤).toENNReal) = fun _ ↦ 0 := by
      ext w; rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]; simp
    rw [htop]; exact lowerSemicontinuous_const
  | coe c =>
    rw [show (fun w : ℝ ↦ (((w * lam : ℝ) : EReal) - (c : EReal)).toENNReal) =
        fun w ↦ ENNReal.ofReal (w * lam - c) from funext fun w ↦ by rw [← EReal.coe_sub]; rfl]
    exact (ENNReal.continuous_ofReal.comp
      ((continuous_id.mul continuous_const).sub continuous_const)).lowerSemicontinuous

private lemma tilted_chernoff_limsup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → ℝ} (hW : ∀ N, Measurable (W N)) {η : ℝ}
    (hint : ∀ᶠ (N : ℕ) in atTop, Integrable (fun ω ↦ Real.exp (η * W N ω)) P)
    {A : Set ℝ} (hA : MeasurableSet A) (lam u : ℝ)
    (hu : ∀ w ∈ A, u ≤ w * lam) :
    limsup (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log ((tiltedProb P W η N).map (fun ω ↦ W N ω / (N : ℝ)) A)) atTop ≤
      tiltedLimsupCGF P W η lam - (u : EReal) := by
  have hpoint : ∀ᶠ (N : ℕ) in atTop,
      (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((tiltedProb P W η N).map (fun ω ↦ W N ω / (N : ℝ)) A) ≤
      (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * W N ω)) ∂tiltedProb P W η N) -
        (u : EReal) := by
    filter_upwards [hint, eventually_gt_atTop (0 : ℕ)] with N _ hN_pos
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
    have hN_ne : (N : ℝ) ≠ 0 := hN_real.ne'
    set E := (fun ω ↦ W N ω / (N : ℝ)) ⁻¹' A
    have hE : MeasurableSet E := ((hW N).div_const (N : ℝ)) hA
    rw [Measure.map_apply ((hW N).div_const (N : ℝ)) hA]
    have hmarkov : ENNReal.ofReal (Real.exp ((N : ℝ) * u)) * tiltedProb P W η N E ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * W N ω)) ∂tiltedProb P W η N := by
      calc ENNReal.ofReal (Real.exp ((N : ℝ) * u)) * tiltedProb P W η N E
          = ∫⁻ _ in E, ENNReal.ofReal (Real.exp ((N : ℝ) * u)) ∂tiltedProb P W η N := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ ω in E, ENNReal.ofReal (Real.exp (lam * W N ω)) ∂tiltedProb P W η N := by
            refine setLIntegral_mono' hE fun ω hω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have h1 := mul_le_mul_of_nonneg_left (hu _ hω) hN_real.le
            have h2 : (N : ℝ) * (W N ω / (N : ℝ) * lam) = lam * W N ω := by field_simp
            linarith
        _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * W N ω)) ∂tiltedProb P W η N :=
            setLIntegral_le_lintegral _ _
    have hlog := ENNReal.log_monotone hmarkov
    rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 (inv_nonneg.2 hN_real.le))
    have hdist : (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ((((N : ℝ) * u : ℝ) : EReal) + ENNReal.log (tiltedProb P W η N E)) =
        (u : EReal) + (((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (tiltedProb P W η N E) := by
      rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (inv_nonneg.2 hN_real.le))
        (EReal.coe_ne_top _), ← EReal.coe_mul]
      congr 1; rw [EReal.coe_eq_coe_iff]; field_simp
    rw [hdist] at hmul
    exact ereal_le_sub_of_add_le_coe hmul
  refine (limsup_le_limsup hpoint).trans ?_
  set g : ℕ → EReal := fun N ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
    ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * W N ω)) ∂tiltedProb P W η N)
  set S : Set EReal := {b : EReal | ∀ᶠ (N : ℕ) in atTop, g N ≤ b}
  conv_rhs =>
    rw [tiltedLimsupCGF_def,
      show (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * W N ω)) ∂tiltedProb P W η N)) = g
        from rfl,
      Filter.limsup_eq, sInf_eq_iInf', ← EReal.iInf_sub_coe]
  refine le_iInf fun b : S ↦ limsup_le_of_le (h := ?_)
  filter_upwards [b.2] with N hN using EReal.sub_le_sub hN le_rfl

/-- General exponentially tilted upper large deviation bound and exponential concentration
around `φ'(η)` whenever the tilted cumulant generating function agrees with `φ(λ + η) - φ(η)`
on a neighborhood of `0`. -/
theorem tilted_get_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hW : ∀ N, Measurable (W N))
    {η δ₀ : ℝ} (hδ₀ : 0 < δ₀) {φ : ℝ → ℝ} (hdiff_φ : DifferentiableAt ℝ φ η)
    (hint : ∀ᶠ (N : ℕ) in atTop, Integrable (fun ω ↦ Real.exp (η * W N ω)) P)
    (hcgf : ∀ lam : ℝ, |lam| < δ₀ →
      tiltedLimsupCGF P W η lam = ((φ (lam + η) - φ η : ℝ) : EReal)) :
    IsGoodRateFunction (tiltedRate P W η) ∧
      (∀ F : Set ℝ, IsClosed F →
        limsup (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((tiltedProb P W η N).map (fun ω ↦ W N ω / (N : ℝ)) F)) atTop ≤
          -((⨅ w ∈ F, tiltedRate P W η w : ℝ≥0∞) : EReal)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ (N : ℕ) in atTop,
        tiltedProb P W η N {ω | ε ≤ |W N ω / (N : ℝ) - deriv φ η|} ≤
          ENNReal.ofReal (Real.exp (-κ * (N : ℝ)))) := by
  set δ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀
  have hδ_lt : δ < δ₀ := half_lt_self hδ₀
  set c_pos := φ (δ + η) - φ η
  set c_neg := φ (-δ + η) - φ η
  have hcgf_pos : tiltedLimsupCGF P W η δ = (c_pos : EReal) :=
    hcgf δ (by rw [abs_of_pos hδ_pos]; exact hδ_lt)
  have hcgf_neg : tiltedLimsupCGF P W η (-δ) = (c_neg : EReal) :=
    hcgf (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_lt)
  have hgood : IsGoodRateFunction (tiltedRate P W η) := by
    refine ⟨lowerSemicontinuous_tiltedRate P W η, fun α hα ↦ ?_⟩
    refine isCompact_Icc (a := -(α.toReal + c_neg) / δ) (b := (α.toReal + c_pos) / δ)
      |>.of_isClosed_subset ((lowerSemicontinuous_tiltedRate P W η).isClosed_preimage α)
        fun w hw ↦ ?_
    have hw_sup :
        ⨆ lam : ℝ, (((w * lam : ℝ) : EReal) - tiltedLimsupCGF P W η lam).toENNReal ≤ α := by
      rw [← tiltedRate_def]; exact hw
    have h1 : (((w * δ : ℝ) : EReal) - tiltedLimsupCGF P W η δ).toENNReal ≤ α :=
      (le_iSup
        (fun lam ↦ (((w * lam : ℝ) : EReal) - tiltedLimsupCGF P W η lam).toENNReal) δ).trans hw_sup
    have h2 : (((w * (-δ) : ℝ) : EReal) - tiltedLimsupCGF P W η (-δ)).toENNReal ≤ α :=
      (le_iSup
        (fun lam ↦ (((w * lam : ℝ) : EReal) - tiltedLimsupCGF P W η lam).toENNReal) (-δ)).trans
        hw_sup
    rw [hcgf_pos, ← EReal.coe_sub] at h1; rw [hcgf_neg, ← EReal.coe_sub] at h2
    have h1r := (ENNReal.ofReal_le_iff_le_toReal hα).1
      (show ENNReal.ofReal (w * δ - c_pos) ≤ α from h1)
    have h2r := (ENNReal.ofReal_le_iff_le_toReal hα).1
      (show ENNReal.ofReal (w * (-δ) - c_neg) ≤ α from h2)
    exact Set.mem_Icc.2 ⟨(div_le_iff₀ hδ_pos).2 (by linarith), (le_div_iff₀ hδ_pos).2 (by linarith)⟩
  set μ : ℕ → Measure ℝ := fun N ↦ (tiltedProb P W η N).map (fun ω ↦ W N ω / (N : ℝ))
  have hε_tend : Tendsto (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    NNReal.tendsto_coe.1 (by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have htight : IsExponentiallyTight atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ := by
    rw [isExponentiallyTight_def]; intro M
    set R := max 1 ((max c_pos c_neg + (M : ℝ) + 1) / δ)
    refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
    have hcompl : (Set.Icc (-R) R)ᶜ = Set.Ioi R ∪ Set.Iio (-R) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Ioi, Set.mem_Iio,
        not_and_or, not_le]
      exact Or.comm
    rw [hcompl, TauCeti.Probability.limsup_mul_log_measure_union hε_tend μ]
    have hup_R : limsup
        (fun N : ℕ ↦ ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ N (Set.Ioi R))) atTop ≤
        ((c_pos - R * δ : ℝ) : EReal) := by
      have h := tilted_chernoff_limsup hW hint isOpen_Ioi.measurableSet δ (R * δ)
        fun w hw ↦ mul_le_mul_of_nonneg_right (le_of_lt hw) hδ_pos.le
      rw [hcgf_pos, ← EReal.coe_sub] at h; simpa using h
    have hup_mR : limsup
        (fun N : ℕ ↦ ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ N (Set.Iio (-R))))
          atTop ≤ ((c_neg - R * δ : ℝ) : EReal) := by
      have h := tilted_chernoff_limsup hW hint isOpen_Iio.measurableSet (-δ) (R * δ)
        fun w hw ↦ by nlinarith [show w < -R from hw]
      rw [hcgf_neg, ← EReal.coe_sub] at h; simpa using h
    have hRδ : max c_pos c_neg + (M : ℝ) + 1 ≤ R * δ := (div_le_iff₀ hδ_pos).1 (le_max_right _ _)
    have hlt1 : ((c_pos - R * δ : ℝ) : EReal) < -((M : ℝ) : EReal) := by
      rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith [le_max_left c_pos c_neg]
    have hlt2 : ((c_neg - R * δ : ℝ) : EReal) < -((M : ℝ) : EReal) := by
      rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith [le_max_right c_pos c_neg]
    exact max_lt (hup_R.trans_lt hlt1) (hup_mR.trans_lt hlt2)
  have hcompact_up : ∀ K : Set ℝ, IsCompact K →
      limsup (fun N : ℕ ↦ ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ N K)) atTop ≤
        -((⨅ w ∈ K, tiltedRate P W η w : ℝ≥0∞) : EReal) := by
    intro K hK
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rcases le_or_gt 0 z with hz0 | hzn
    · refine (limsup_le_of_le (h := ?_)).trans (EReal.coe_nonneg.2 hz0)
      filter_upwards [hint] with N hN
      have : IsProbabilityMeasure (tiltedProb P W η N) := by
        rw [tiltedProb_def]; exact isProbabilityMeasure_tilted hN
      have hμ_le_one : μ N K ≤ 1 := by
        dsimp [μ]; rw [Measure.map_apply ((hW N).div_const (N : ℝ)) hK.isClosed.measurableSet]
        exact prob_le_one
      exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (NNReal.coe_nonneg _))
        (ENNReal.log_le_zero_iff.2 hμ_le_one)
    · set q := -z
      have hq_pos : 0 < q := neg_pos.2 hzn
      have hcover : ∀ w ∈ K, ∃ (r : ℝ), 0 < r ∧
          limsup (fun N : ℕ ↦ ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
            ENNReal.log (μ N (Set.Ioo (w - r) (w + r)))) atTop < (z : EReal) := by
        intro w hwK
        have hw_gt : ENNReal.ofReal q < tiltedRate P W η w := by
          have hz' : -((⨅ u ∈ K, tiltedRate P W η u : ℝ≥0∞) : EReal) < -(q : EReal) := by
            simpa [q, EReal.coe_neg] using hz
          have h2 : (q : EReal) < ((tiltedRate P W η w : ℝ≥0∞) : EReal) :=
            (EReal.neg_lt_neg_iff.1 hz').trans_le (EReal.coe_ennreal_le_coe_ennreal_iff.2
              (iInf₂_le (f := fun u (_ : u ∈ K) ↦ tiltedRate P W η u) w hwK))
          rwa [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
            max_eq_left hq_pos.le]
        rw [tiltedRate_def] at hw_gt
        obtain ⟨lam, hlam_gt⟩ := lt_iSup_iff.1 hw_gt
        have hlam_ne_zero : lam ≠ 0 := by
          rintro rfl; rw [tiltedLimsupCGF_zero hint] at hlam_gt; simp at hlam_gt
        have hex : ∃ c : ℝ, (q : EReal) < ((w * lam : ℝ) : EReal) - (c : EReal) ∧
            tiltedLimsupCGF P W η lam < (c : EReal) := by
          cases hval : tiltedLimsupCGF P W η lam with
          | bot =>
            refine ⟨w * lam - (q + 1), ?_, EReal.bot_lt_coe _⟩
            rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith
          | top =>
            rw [hval, sub_eq_add_neg, EReal.neg_top, EReal.add_bot] at hlam_gt; simp at hlam_gt
          | coe a =>
            rw [hval, ← EReal.coe_sub] at hlam_gt
            have hq_lt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq_pos.le).1
              (show ENNReal.ofReal q < ENNReal.ofReal (w * lam - a) from hlam_gt)
            refine ⟨a + (w * lam - a - q) / 2, ?_, ?_⟩
            · rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith
            · rw [EReal.coe_lt_coe_iff]; linarith
        obtain ⟨c, hqc, hcgf_c⟩ := hex
        rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hqc
        set r' := (w * lam - c - q) / (2 * |lam|)
        refine ⟨r', div_pos (by linarith) (mul_pos two_pos (abs_pos.2 hlam_ne_zero)), ?_⟩
        have hu : ∀ v ∈ Set.Ioo (w - r') (w + r'), w * lam - r' * |lam| ≤ v * lam := fun v hv ↦ by
          have habs : |v - w| ≤ r' := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
          have := neg_abs_le ((v - w) * lam); rw [abs_mul] at this; nlinarith [abs_nonneg lam]
        have hch :=
          tilted_chernoff_limsup hW hint isOpen_Ioo.measurableSet lam (w * lam - r' * |lam|) hu
        have hlt_z :
            tiltedLimsupCGF P W η lam - ((w * lam - r' * |lam| : ℝ) : EReal) < (z : EReal) := by
          refine (EReal.sub_le_sub hcgf_c.le le_rfl).trans_lt ?_
          rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]
          have h2 : r' * |lam| = (w * lam - c - q) / 2 := by
            dsimp [r']; have hne : |lam| ≠ 0 := abs_ne_zero.2 hlam_ne_zero; field_simp
          dsimp [q] at h2 ⊢; linarith
        simpa using hch.trans_lt hlt_z
      choose r hr_pos hball_lt using hcover
      obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover
        (fun w : K ↦ Set.Ioo (w.1 - r w.1 w.2) (w.1 + r w.1 w.2)) (fun _ ↦ isOpen_Ioo)
        (fun w hw ↦
          Set.mem_iUnion.2 ⟨⟨w, hw⟩, ⟨by linarith [hr_pos w hw], by linarith [hr_pos w hw]⟩⟩)
      have hev_pos : ∀ᶠ (N : ℕ) in atTop, (0 : ℝ≥0) < (N : ℝ≥0)⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN using inv_pos.2 (Nat.cast_pos.2 hN)
      refine ((limsup_le_limsup (Eventually.of_forall fun N : ℕ ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono (μ := μ N) ht_sub))
          (EReal.coe_nonneg.2 (NNReal.coe_nonneg (N : ℝ≥0)⁻¹)))).trans_eq
        (TauCeti.Probability.limsup_mul_log_measure_biUnion_finset hε_tend hev_pos μ _ _)).trans ?_
      exact Finset.sup_le fun (w : K) _ ↦ (hball_lt w.1 w.2).le
  have hclosed_up : ∀ F : Set ℝ, IsClosed F →
      limsup (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ N F)) atTop ≤
        -((⨅ w ∈ F, tiltedRate P W η w : ℝ≥0∞) : EReal) := fun F hF ↦ by
    have hM : ∀ M : ℝ≥0, limsup
        (fun N : ℕ ↦ ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ N F)) atTop ≤
          max (-((⨅ x ∈ F, tiltedRate P W η x : ℝ≥0∞) : EReal)) (-((M : ℝ) : EReal)) := fun M ↦ by
      obtain ⟨K, hK, hKc⟩ := (isExponentiallyTight_def _ _ _).1 htight M
      have hsub : F ⊆ (F ∩ K) ∪ Kᶜ := fun x hx ↦ (em (x ∈ K)).imp (fun hxK ↦ ⟨hx, hxK⟩) id
      refine ((limsup_le_limsup (Eventually.of_forall fun N ↦ mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono (μ := μ N) hsub))
        (by exact_mod_cast (N : ℝ≥0)⁻¹.2))).trans_eq
        (TauCeti.Probability.limsup_mul_log_measure_union hε_tend μ _ _)).trans ?_
      exact (max_le_max (hcompact_up _ (hK.inter_left hF)) hKc.le).trans (max_le_max
        (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
          (biInf_mono Set.inter_subset_left))) le_rfl)
    have hres : limsup
        (fun N : ℕ ↦ ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ N F)) atTop ≤
        -((⨅ x ∈ F, tiltedRate P W η x : ℝ≥0∞) : EReal) := by
      refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
      rcases le_or_gt 0 z with hz0 | hzn
      · exact (hM 0).trans ((max_le (by simp [EReal.coe_ennreal_nonneg]) (by simp)).trans
          (EReal.coe_nonneg.2 hz0))
      · let M : ℝ≥0 := ⟨-z, by linarith⟩
        exact (hM M).trans (max_le hz.le
          (by rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; change -(-z) ≤ z; linarith))
    simpa [NNReal.coe_inv] using hres
  refine ⟨hgood, hclosed_up, fun ε hε ↦ ?_⟩
  set w₀ := deriv φ η
  have hpos_of_ne : ∀ v : ℝ, v ≠ w₀ → 0 < tiltedRate P W η v := fun v hv ↦ by
    by_contra h0
    have hrate0 : tiltedRate P W η v = 0 := le_antisymm (not_lt.1 h0) zero_le
    have hbound : ∀ lam : ℝ, |lam| < δ₀ → v * lam ≤ φ (lam + η) - φ η := fun lam hlam ↦ by
      have hsup : ⨆ t : ℝ, (((v * t : ℝ) : EReal) - tiltedLimsupCGF P W η t).toENNReal ≤ 0 := by
        rw [← tiltedRate_def]; exact hrate0.le
      have hle : (((v * lam : ℝ) : EReal) - tiltedLimsupCGF P W η lam).toENNReal ≤ 0 :=
        (le_iSup (fun t ↦ (((v * t : ℝ) : EReal) - tiltedLimsupCGF P W η t).toENNReal) lam).trans
          hsup
      rw [hcgf lam hlam, ← EReal.coe_sub] at hle
      linarith [ENNReal.ofReal_eq_zero.1
        (le_antisymm (show ENNReal.ofReal (v * lam - (φ (lam + η) - φ η)) ≤ 0 from hle) zero_le)]
    have hsl := hasDerivAt_iff_tendsto_slope.1 hdiff_φ.hasDerivAt
    have h_add_η : Tendsto (fun t : ℝ ↦ t + η) (𝓝 0) (𝓝 η) :=
      Continuous.tendsto' (by fun_prop) 0 η (zero_add η)
    have hv_le : v ≤ w₀ := by
      have h1 : Tendsto (fun t : ℝ ↦ t + η) (𝓝[>] 0) (𝓝[≠] η) :=
        tendsto_nhdsWithin_iff.2 ⟨h_add_η.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with t ht using
            ne_of_gt (lt_add_of_pos_left η ht)⟩
      refine ge_of_tendsto (by simpa [Function.comp_def, slope_def_field] using hsl.comp h1) ?_
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
      rw [le_div_iff₀ ht.1]; exact hbound t (by rw [abs_of_pos ht.1]; exact ht.2)
    have hw₀_le : w₀ ≤ v := by
      have h1 : Tendsto (fun t : ℝ ↦ t + η) (𝓝[<] 0) (𝓝[≠] η) :=
        tendsto_nhdsWithin_iff.2 ⟨h_add_η.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with t ht using
            ne_of_lt (add_lt_of_neg_left η ht)⟩
      refine le_of_tendsto (by simpa [Function.comp_def, slope_def_field] using hsl.comp h1) ?_
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hδ₀)] with t ht
      rw [div_le_iff_of_neg ht.2]
      linarith [hbound t (by rw [abs_of_neg ht.2]; linarith [ht.1])]
    exact hv (le_antisymm hv_le hw₀_le)
  set F : Set ℝ := {v : ℝ | ε ≤ |v - w₀|}
  have hF_closed : IsClosed F :=
    isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  set A : Set ℝ := {v : ℝ | tiltedRate P W η v ≤ 1}
  have hFA_cpt : IsCompact (F ∩ A) :=
    (hgood.isCompact_sublevel 1 ENNReal.one_ne_top).inter_left hF_closed
  have hinf_pos : 0 < ⨅ v ∈ F, tiltedRate P W η v := by
    rcases (F ∩ A).eq_empty_or_nonempty with hemp | hne
    · refine lt_of_lt_of_le zero_lt_one (le_iInf₂ fun v hv ↦ ?_)
      by_contra hlt1
      have hmem : v ∈ F ∩ A := ⟨hv, le_of_not_ge hlt1⟩
      rw [hemp] at hmem; exact hmem
    · obtain ⟨v_star, hv_star, hmin⟩ :=
        (hgood.lowerSemicontinuous.lowerSemicontinuousOn (F ∩ A)).exists_isMinOn hne hFA_cpt
      have hv_ne : v_star ≠ w₀ := fun h ↦ by
        have : ε ≤ |v_star - w₀| := hv_star.1; rw [h, sub_self, abs_zero] at this; linarith
      refine (hpos_of_ne v_star hv_ne).trans_le (le_iInf₂ fun v hv ↦ ?_)
      by_cases hvA : v ∈ A
      · exact hmin ⟨hv, hvA⟩
      · exact hv_star.2.trans (le_of_not_ge hvA)
  set m : ℝ≥0∞ := min 1 (⨅ v ∈ F, tiltedRate P W η v)
  have hm_ne_top : m ≠ ⊤ := ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  set κ := m.toReal / 2
  have hκ_pos : 0 < κ := half_pos (ENNReal.toReal_pos (lt_min zero_lt_one hinf_pos).ne' hm_ne_top)
  refine ⟨κ, hκ_pos, ?_⟩
  have hup_F : limsup (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ N F)) atTop <
      ((-κ : ℝ) : EReal) := by
    refine (hclosed_up F hF_closed).trans_lt ?_
    have h2κ : ENNReal.ofReal (2 * κ) = m := by
      dsimp [κ]; rw [mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal hm_ne_top]
    have hm_le : ((2 * κ : ℝ) : EReal) ≤ ((⨅ v ∈ F, tiltedRate P W η v : ℝ≥0∞) : EReal) := by
      calc ((2 * κ : ℝ) : EReal) = ((ENNReal.ofReal (2 * κ) : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
        _ = (m : EReal) := by rw [h2κ]
        _ ≤ ((⨅ v ∈ F, tiltedRate P W η v : ℝ≥0∞) : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.2 (min_le_right _ _)
    refine (EReal.neg_le_neg_iff.2 hm_le).trans_lt ?_
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith
  filter_upwards [eventually_lt_of_limsup_lt hup_F, eventually_gt_atTop (0 : ℕ)] with N hN hN_pos
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
  have hmap : μ N F = tiltedProb P W η N {ω | ε ≤ |W N ω / (N : ℝ) - deriv φ η|} :=
    Measure.map_apply ((hW N).div_const (N : ℝ)) hF_closed.measurableSet
  rw [← hmap]
  cases hlog : ENNReal.log (μ N F) with
  | bot => simp [ENNReal.log_eq_bot_iff.1 hlog]
  | top =>
    rw [hlog, EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 hN_real))] at hN
    exact absurd hN (not_lt_of_ge le_top)
  | coe y =>
    rw [hlog, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hN
    have hy_lt : y < -κ * (N : ℝ) := by have := (inv_mul_lt_iff₀ hN_real).1 hN; linarith
    have hlog_lt :
        ENNReal.log (μ N F) < ENNReal.log (ENNReal.ofReal (Real.exp (-κ * (N : ℝ)))) := by
      rw [hlog, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, EReal.coe_lt_coe_iff]
      exact hy_lt
    exact (ENNReal.log_lt_log_iff.1 hlog_lt).le

end TiltedUpperLDP

end Papers.arxiv_2204_08059
