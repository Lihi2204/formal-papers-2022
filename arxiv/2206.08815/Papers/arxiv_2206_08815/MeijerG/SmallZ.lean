module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2206_08815.MeijerG.LoopSummable

import PaperLib.Analysis.Contour.HigherOrderPole
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables

/-!
# Complex Small-$z$ Asymptotics and $m = 0$ Exact Evaluation of Product Meijer $G$-Functions

This module defines the lower-parameter family `productLowerParams` and proves the complex
small-argument asymptotic expansion of Proposition A.2 for $m = 1$, $m \ge 2$ on closed sectors
$|\arg z| \le \theta < m\pi/2$, and $m \ge 3$ on the full punctured neighborhood $z \to 0$
($z \ne 0$), together with the exact $m = 0$ loop-contour evaluation `meijerG_zero_one_one_one_eq`
and residue profile `residue_meijerGIntegrand_zero_one_one_one` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_08815.productLowerParams`,
  `Papers.arxiv_2206_08815.productLowerParams_def`: parameter vector $(\mathbf{j}, 0)$ of length
  $m + 1$.
* `Papers.arxiv_2206_08815.meijerG_productLower_sub_leading_isBigO_one`: complex small-$z$
  asymptotic $G^{1,1}_{1,2}(1; j, 0 \mid z) - z^j / j = O(\|z\|^{j + 1})$ on sectors
  $|\arg z| \le \theta < \pi / 2$.
* `Papers.arxiv_2206_08815.meijerG_productLower_sub_leading_isBigO_ge_two`: complex small-$z$
  asymptotic $G^{m,1}_{1,m+1}(1; \mathbf{j}, 0 \mid z) - \frac{(-1)^{m-1}}{j(m-1)!}
  (\log z)^{m-1} z^j = O((\log z)^{m-2} z^j)$ ($m \ge 2$) on sectors
  $|\arg z| \le \theta < m\pi / 2$.
* `Papers.arxiv_2206_08815.meijerG_productLower_sub_leading_isBigO_ge_three`: full punctured
  neighborhood $z \to 0$ ($z \ne 0$) asymptotic for $m \ge 3$.
* `Papers.arxiv_2206_08815.residue_meijerGIntegrand_zero_one_one_one`,
  `Papers.arxiv_2206_08815.meijerG_zero_one_one_one_eq`: exact residue profile and loop-contour
  evaluation of $G^{0,1}_{1,1}(1; 0 \mid z)$ for $\|z\| < 1$ and $1 < \|z\|$.

## Source correspondence

In `ABEv2.tex` (`arXiv:2206.08815v2`):
* Proposition A.2:
  `meijerG_productLower_sub_leading_isBigO_one`,
  `meijerG_productLower_sub_leading_isBigO_ge_two`,
  `meijerG_productLower_sub_leading_isBigO_ge_three`, `meijerG_zero_one_one_one_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Asymptotics Interval Real ComplexConjugate

namespace Papers.arxiv_2206_08815

/-! ### Lower-parameter family and Mellin--Barnes integrand simplification -/

/-- Parameter vector for $G^{m,1}_{1,m+1}(1; \mathbf{j}, 0 \mid z)$ with $j$ repeated $m$ times
followed by $0$. -/
def productLowerParams (m j : ℕ) : Fin (m + 1) → ℂ :=
  fun i ↦ if i.1 < m then (j : ℂ) else 0

/-- Unfolding lemma for `productLowerParams`. -/
theorem productLowerParams_def (m j : ℕ) (i : Fin (m + 1)) :
    productLowerParams m j i = if i.1 < m then (j : ℂ) else 0 := by rfl

/-- Exact simplification of `meijerGIntegrand m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j)`
away from $s \in -\mathbb{N}$: equals $z^s \Gamma(j - s)^m / s$. -/
theorem meijerGIntegrand_productLower_eq (m j : ℕ) (z : ℂ) {s : ℂ}
    (hs : ∀ r : ℕ, s ≠ -(r : ℂ)) :
    meijerGIntegrand m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z s =
      z ^ s * (Complex.Gamma ((j : ℂ) - s)) ^ m / s := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hGs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  rw [meijerGIntegrand_apply, meijerGKernel_of_le le_rfl (Nat.le_succ m)]
  have hp1 : (∏ l : Fin m, Complex.Gamma (productLowerParams m j ⟨l.1, by omega⟩ - s)) =
      (Complex.Gamma ((j : ℂ) - s)) ^ m := by
    calc (∏ l : Fin m, Complex.Gamma (productLowerParams m j ⟨l.1, by omega⟩ - s))
        = ∏ _ : Fin m, Complex.Gamma ((j : ℂ) - s) :=
          Finset.prod_congr rfl fun l _ ↦ by simp [productLowerParams, l.isLt]
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hp2 : (∏ l : Fin 1, Complex.Gamma (1 - (fun _ : Fin 1 ↦ (1 : ℂ))
        ⟨l.1, by omega⟩ + s)) = Complex.Gamma s := by simp
  have hp3 : (∏ l : Fin (m + 1 - m),
        (Complex.Gamma (1 - productLowerParams m j ⟨m + l.1, by omega⟩ + s))⁻¹) =
      (Complex.Gamma (s + 1))⁻¹ := by
    let e : Fin (m + 1 - m) ≃ Fin 1 := finCongr (by omega)
    rw [← Equiv.prod_comp e.symm, Fin.prod_univ_one]
    simp [productLowerParams, add_comm]
  have hp4 : (∏ l : Fin (1 - 1),
        (Complex.Gamma ((fun _ : Fin 1 ↦ (1 : ℂ)) ⟨1 + l.1, by omega⟩ - s))⁻¹) = 1 := by simp
  rw [hp1, hp2, hp3, hp4, mul_one, Complex.Gamma_add_one s hs0]
  field_simp [hs0, hGs]

/-! ### Sectorial vertical-line Stirling bounds with exponential weight -/

private lemma integrable_exp_mul_norm_Gamma_pow {m : ℕ} {α : ℝ}
    (hα : ∀ r : ℕ, α ≠ -(r : ℝ)) {θ : ℝ} (hθ : θ < (m : ℝ) * Real.pi / 2) :
    Integrable (fun t : ℝ ↦
      Real.exp (θ * |t|) * ‖Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I)‖ ^ m) := by
  let g : ℝ → ℝ := fun t ↦
    Real.exp (θ * |t|) * ‖Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I)‖ ^ m
  have hg_cont : Continuous g := by
    have hgam : Continuous fun t : ℝ ↦ Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I) := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have han : AnalyticAt ℂ Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I) :=
        analyticAt_Gamma_of_ne_neg_nat fun r hr ↦ by
          have hre := congrArg Complex.re hr
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.I_im, mul_one, Complex.ofReal_im, sub_self, Complex.neg_re,
            Complex.natCast_re] at hre
          exact hα r (by linarith)
      have hlin : Continuous (fun u : ℝ ↦ (α : ℂ) - (u : ℂ) * Complex.I) := by fun_prop
      exact ContinuousAt.comp (g := Complex.Gamma)
        (f := fun u : ℝ ↦ (α : ℂ) - (u : ℂ) * Complex.I) han.continuousAt hlin.continuousAt
    exact (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (θ * |t|)).mul (hgam.norm.pow m)
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := Complex.exists_vertical_Gamma_bounds α
  let δ : ℝ := ((m : ℝ) * Real.pi / 2 - θ) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let β : ℝ := (m : ℝ) * (α - 1 / 2)
  obtain ⟨T_tail, hT_tail⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero β δ hδ).eventually (gt_mem_nhds zero_lt_one))
  let T₀ : ℝ := max T_tail 1
  have hT₀1 : 1 ≤ T₀ := le_max_right _ _
  have hbd_tail : ∀ t : ℝ, T₀ ≤ |t| → g t ≤ c₂ ^ m * Real.exp (-δ * |t|) := fun t ht ↦ by
    have ht1 : 1 ≤ |t| := hT₀1.trans ht
    have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
    have hgam1 := hbd t ht1
    rw [← Complex.norm_Gamma_sub_mul_I α t] at hgam1
    have hpow : ‖Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I)‖ ^ m ≤
        c₂ ^ m * |t| ^ β * Real.exp (-(m : ℝ) * Real.pi * |t| / 2) := by
      calc ‖Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I)‖ ^ m
          ≤ (c₂ * |t| ^ (α - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) ^ m :=
            pow_le_pow_left₀ (norm_nonneg _) hgam1.2 m
        _ = c₂ ^ m * (|t| ^ (α - 1 / 2)) ^ m * (Real.exp (-Real.pi * |t| / 2)) ^ m := by ring
        _ = c₂ ^ m * |t| ^ β * Real.exp (-(m : ℝ) * Real.pi * |t| / 2) := by
            rw [← Real.rpow_natCast (|t| ^ (α - 1 / 2)) m, ← Real.rpow_mul ht_pos.le,
              ← Real.exp_nat_mul]
            congr 2
            · congr 1; dsimp [β]; ring
            · ring
    have htail_1 : |t| ^ β * Real.exp (-δ * |t|) ≤ 1 :=
      (hT_tail |t| ((le_max_left _ _).trans ht)).le
    have hexp_eq : Real.exp (θ * |t|) * Real.exp (-(m : ℝ) * Real.pi * |t| / 2) =
        Real.exp (-δ * |t|) * Real.exp (-δ * |t|) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp [δ]; ring
    calc g t
        = Real.exp (θ * |t|) * ‖Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I)‖ ^ m := rfl
      _ ≤ Real.exp (θ * |t|) *
            (c₂ ^ m * |t| ^ β * Real.exp (-(m : ℝ) * Real.pi * |t| / 2)) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = c₂ ^ m * (|t| ^ β * Real.exp (-δ * |t|)) * Real.exp (-δ * |t|) := by
          calc Real.exp (θ * |t|) * (c₂ ^ m * |t| ^ β * Real.exp (-(m : ℝ) * Real.pi * |t| / 2))
              = c₂ ^ m * |t| ^ β *
                  (Real.exp (θ * |t|) * Real.exp (-(m : ℝ) * Real.pi * |t| / 2)) := by ring
            _ = c₂ ^ m * |t| ^ β * (Real.exp (-δ * |t|) * Real.exp (-δ * |t|)) := by
                  rw [hexp_eq]
            _ = c₂ ^ m * (|t| ^ β * Real.exp (-δ * |t|)) * Real.exp (-δ * |t|) := by ring
      _ ≤ c₂ ^ m * 1 * Real.exp (-δ * |t|) := by
          gcongr
      _ = c₂ ^ m * Real.exp (-δ * |t|) := by ring
  have hexp_on : IntegrableOn (fun t : ℝ ↦ c₂ ^ m * Real.exp (-δ * t)) (Ioi T₀) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ c₂ ^ m * (x ^ ((1 : ℝ) - 1) * Real.exp (-(δ * x))))
        (Ioi T₀) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 1) hδ
        (lt_of_lt_of_le zero_lt_one hT₀1)).const_mul (c₂ ^ m)
    exact IntegrableOn.congr_fun h0 (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
  have htail_pos : IntegrableOn g (Ioi T₀) := by
    refine hexp_on.mono' (hg_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T₀ < t)
    have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hT₀1) ht.le
    have hg_nn : 0 ≤ g t := by positivity
    rw [Real.norm_of_nonneg hg_nn]
    simpa [abs_of_pos ht0] using hbd_tail t (by rw [abs_of_pos ht0]; exact ht.le)
  have htail_neg : IntegrableOn g (Iio (-T₀)) := by
    have hcomp : IntegrableOn (fun t : ℝ ↦ g (-t)) (Ioi T₀) := by
      refine hexp_on.mono'
        ((hg_cont.comp continuous_neg).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T₀ < t)
      have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hT₀1) ht.le
      have hg_nn : 0 ≤ g (-t) := by positivity
      rw [Real.norm_of_nonneg hg_nn]
      simpa [abs_neg, abs_of_pos ht0] using
        hbd_tail (-t) (by rw [abs_neg, abs_of_pos ht0]; exact ht.le)
    rw [← integrable_indicator_iff measurableSet_Ioi] at hcomp
    have hind : (Iio (-T₀)).indicator g =
        fun t : ℝ ↦ (Ioi T₀).indicator (fun u ↦ g (-u)) (-t) := by
      ext t
      by_cases ht : t < -T₀
      · have hnt : T₀ < -t := by linarith
        rw [indicator_of_mem ht, indicator_of_mem hnt, neg_neg]
      · have hnt : ¬ T₀ < -t := by linarith
        rw [indicator_of_notMem ht, indicator_of_notMem hnt]
    rw [← integrable_indicator_iff measurableSet_Iio, hind]
    exact hcomp.comp_neg
  have hmid : IntegrableOn g (Icc (-T₀) T₀) := hg_cont.continuousOn.integrableOn_Icc
  have hunion : (Iio (-T₀) ∪ Icc (-T₀) T₀) ∪ Ioi T₀ = univ := by
    ext t
    simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge t (-T₀) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt t T₀ with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← hunion]
  exact (htail_neg.union hmid).union htail_pos

private lemma norm_shiftedVertical_productLower_le {m j : ℕ} {σ α θ : ℝ}
    (hσ_half : 1 / 2 ≤ σ) (hσα : (j : ℝ) - σ = α) (hα : ∀ r : ℕ, α ≠ -(r : ℝ))
    (hθ : θ < (m : ℝ) * Real.pi / 2) {z : ℂ} (hz : z ≠ 0) (hz_arg : |z.arg| ≤ θ) :
    ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t : ℝ, meijerGIntegrand m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z
          ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (Real.pi⁻¹ * ∫ t : ℝ,
        Real.exp (θ * |t|) * ‖Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I)‖ ^ m) *
          ‖z‖ ^ σ := by
  let g : ℝ → ℝ := fun t ↦
    Real.exp (θ * |t|) * ‖Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I)‖ ^ m
  have hg_int : Integrable g volume := integrable_exp_mul_norm_Gamma_pow hα hθ
  have hsec : |z.arg| < (((m : ℝ) + ((1 : ℕ) : ℝ)) -
      (((1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) / 2) * Real.pi := by
    refine hz_arg.trans_lt (hθ.trans_eq ?_)
    push_cast; ring
  have hσa : ∀ k : Fin 1, (((fun _ : Fin 1 ↦ (1 : ℂ)) ⟨k.1, lt_of_lt_of_le k.2 le_rfl⟩) - 1).re <
      σ := fun _ ↦ by simp; linarith
  have hσb_ne : ∀ (l : Fin m) (r : ℕ),
      σ ≠ (productLowerParams m j ⟨l.1, lt_of_lt_of_le l.2 (Nat.le_succ m)⟩ + (r : ℂ)).re :=
    fun l r heq ↦ by
      simp only [productLowerParams, l.isLt, ↓reduceIte, Complex.add_re, Complex.natCast_re] at heq
      exact hα r (by linarith)
  have hF_int : Integrable (fun t : ℝ ↦
      meijerGIntegrand m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z
        ((σ : ℂ) + (t : ℂ) * Complex.I)) volume :=
    integrable_meijerGIntegrand_vertical le_rfl (Nat.le_succ m) (fun _ ↦ 1)
      (productLowerParams m j) hz hsec hσa hσb_ne
  have hF_le : ∀ t : ℝ,
      ‖meijerGIntegrand m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z
        ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (2 * ‖z‖ ^ σ) * g t := fun t ↦ by
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = σ := by simp [s]
    have hs_not_neg : ∀ r : ℕ, s ≠ -(r : ℂ) := fun r hr ↦ by
      have hre := congrArg Complex.re hr
      simp only [hs_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) r]
    have hs_norm : (1 / 2 : ℝ) ≤ ‖s‖ :=
      hσ_half.trans (hs_re.symm.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s)))
    have hinv_le : ‖s‖⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hs_norm
      norm_num at h; exact h
    have hz_pow_le : ‖z ^ s‖ ≤ ‖z‖ ^ σ * Real.exp (θ * |t|) := by
      rw [Complex.norm_cpow_of_ne_zero hz, hs_re]
      have hs_im : s.im = t := by simp [s]
      rw [hs_im, div_eq_mul_inv, ← Real.exp_neg]
      have hexp_le : Real.exp (-(z.arg * t)) ≤ Real.exp (θ * |t|) := by
        refine Real.exp_le_exp.mpr ?_
        calc -(z.arg * t) ≤ |-(z.arg * t)| := le_abs_self _
          _ = |z.arg| * |t| := by rw [abs_neg, abs_mul]
          _ ≤ θ * |t| := mul_le_mul_of_nonneg_right hz_arg (abs_nonneg t)
      exact mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (norm_nonneg z) _)
    have hjs : (j : ℂ) - s = (α : ℂ) - (t : ℂ) * Complex.I := by
      have hσαC : (j : ℂ) - (σ : ℂ) = (α : ℂ) := by exact_mod_cast hσα
      dsimp [s]; linear_combination hσαC
    rw [meijerGIntegrand_productLower_eq m j z hs_not_neg, hjs, div_eq_mul_inv, norm_mul, norm_mul,
      norm_pow, norm_inv]
    calc ‖z ^ s‖ * ‖Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I)‖ ^ m * ‖s‖⁻¹
        ≤ (‖z‖ ^ σ * Real.exp (θ * |t|)) *
            ‖Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I)‖ ^ m * 2 := by
          gcongr
      _ = (2 * ‖z‖ ^ σ) * g t := by dsimp [g]; ring
  rw [norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ,
          meijerGIntegrand m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z
            ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ,
          ‖meijerGIntegrand m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z
            ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, (2 * ‖z‖ ^ σ) * g t :=
        mul_le_mul_of_nonneg_left (integral_mono hF_int.norm (hg_int.const_mul _) hF_le)
          (by positivity)
    _ = (Real.pi⁻¹ * ∫ t : ℝ, g t) * ‖z‖ ^ σ := by
        rw [integral_const_mul]; field_simp [Real.pi_ne_zero]

/-! ### Complex small-$z$ Proposition A.2 ($m = 1$, $m \ge 2$, $m \ge 3$) -/

private lemma iteratedDeriv_const_mul_cexp_sub (A L z₀ : ℂ) :
    ∀ (r : ℕ) (s : ℂ),
      iteratedDeriv r (fun w : ℂ ↦ A * Complex.exp (L * (w - z₀))) s =
        A * L ^ r * Complex.exp (L * (s - z₀))
  | 0, s => by simp
  | r + 1, s => by
      rw [iteratedDeriv_succ]
      have hcongr : deriv (iteratedDeriv r (fun w : ℂ ↦ A * Complex.exp (L * (w - z₀)))) s =
          deriv (fun w : ℂ ↦ A * L ^ r * Complex.exp (L * (w - z₀))) s := by
        congr 1; ext w; exact iteratedDeriv_const_mul_cexp_sub A L z₀ r w
      rw [hcongr]
      have hd : HasDerivAt (fun w : ℂ ↦ A * L ^ r * Complex.exp (L * (w - z₀)))
          (A * L ^ r * (Complex.exp (L * (s - z₀)) * (L * 1))) s :=
        (((hasDerivAt_id s).sub_const z₀).const_mul L).cexp.const_mul (A * L ^ r)
      rw [hd.deriv, pow_succ]; ring

/-- Complex small-$z$ asymptotic of `meijerG 1 1 1 2 (fun _ ↦ 1) (productLowerParams 1 j)`
on any closed sector $|\arg z| \le \theta < \pi / 2$ ($j \ge 1$):
$$G^{1,1}_{1,2}(1; j, 0 \mid z) - \frac{z^j}{j} = O(\|z\|^{j + 1})
  \qquad (z \to 0,\ |\arg z| \le \theta).$$ -/
theorem meijerG_productLower_sub_leading_isBigO_one (j : ℕ) (hj : 1 ≤ j) {θ : ℝ}
    (hθ : θ < Real.pi / 2) :
    (fun z : ℂ ↦ meijerG 1 1 1 2 (fun _ ↦ 1) (productLowerParams 1 j) z - z ^ j / (j : ℂ))
      =O[nhdsWithin 0 {z : ℂ | z ≠ 0 ∧ |z.arg| ≤ θ}] (fun z : ℂ ↦ ‖z‖ ^ (j + 1)) := by
  set σ : ℝ := (j : ℝ) + 3 / 2
  set α : ℝ := -(3 / 2 : ℝ)
  have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hσ_half : 1 / 2 ≤ σ := by dsimp [σ]; linarith
  have hσα : (j : ℝ) - σ = α := by dsimp [σ, α]; ring
  have hα : ∀ r : ℕ, α ≠ -(r : ℝ) := fun r hr ↦ by
    have hnat : 2 * r = 3 := by exact_mod_cast (show (2 * (r : ℝ)) = 3 by dsimp [α] at hr; linarith)
    omega
  have hθ' : θ < ((1 : ℕ) : ℝ) * Real.pi / 2 := by simpa using hθ
  have hpoles_eq : meijerGRightPolesBelow 1 2 (productLowerParams 1 j) σ =
      {(j : ℂ), (j : ℂ) + 1} := by
    ext w
    rw [mem_meijerGRightPolesBelow_iff (by omega : 1 ≤ 2), Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨l, r, rfl⟩, hre⟩
      simp only [productLowerParams, l.isLt, ↓reduceIte, Complex.add_re,
        Complex.natCast_re, σ] at hre ⊢
      have hr2 : 2 * r < 3 := by exact_mod_cast (show (2 * (r : ℝ)) < 3 by linarith)
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
    · rintro (rfl | rfl)
      · refine ⟨⟨⟨0, Nat.zero_lt_one⟩, 0, by simp [productLowerParams]⟩, ?_⟩
        simp only [Complex.natCast_re, σ]; linarith
      · refine ⟨⟨⟨0, Nat.zero_lt_one⟩, 1, by simp [productLowerParams]⟩, ?_⟩
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, σ]; linarith
  let C_vert : ℝ := Real.pi⁻¹ * ∫ t : ℝ,
    Real.exp (θ * |t|) * ‖Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I)‖ ^ 1
  have hC_vert_nn : 0 ≤ C_vert :=
    mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg fun _ ↦ by positivity)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_vert + 1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
    self_mem_nhdsWithin] with z hz_ball ⟨hz_ne, hz_arg⟩
  rw [Metric.mem_ball, dist_zero_right] at hz_ball
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hsec_idx : 1 + 2 < 2 * (1 + 1) := by omega
  have hsec : |z.arg| < (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) -
      (((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) / 2) * Real.pi := by
    refine hz_arg.trans_lt (hθ.trans_eq ?_)
    push_cast; ring
  have hσa : ∀ k : Fin 1, (((fun _ : Fin 1 ↦ (1 : ℂ)) k) - 1).re < σ := fun _ ↦ by
    simp [σ]; linarith
  have hσb_ne : ∀ (l : Fin 1) (r : ℕ),
      σ ≠ (productLowerParams 1 j ⟨l.1, by omega⟩ + (r : ℂ)).re := fun l r heq ↦ by
    simp only [productLowerParams, l.isLt, ↓reduceIte, Complex.add_re,
      Complex.natCast_re, σ] at heq
    exact hα r (by dsimp [α]; linarith)
  have hshift := meijerG_eq_shiftedVertical (m := 1) (n := 1) (p := 1) (q := 2)
    le_rfl (by omega) hsec_idx (fun _ ↦ 1) (productLowerParams 1 j) hz_ne hsec hσa hσb_ne
  have hj_ne_pair : (j : ℂ) ≠ (j : ℂ) + 1 := by simp
  rw [hpoles_eq, Finset.sum_pair hj_ne_pair] at hshift
  have hres0 : TauCeti.Contour.residue
      (meijerGIntegrand 1 1 1 2 (fun _ ↦ 1) (productLowerParams 1 j) z) (j : ℂ) =
      -(z ^ j / (j : ℂ)) := by
    let H₀ : ℂ → ℂ := fun s ↦ -(z ^ s * Complex.Gamma (1 + (j : ℂ) - s) / s)
    have hH₀_an : AnalyticAt ℂ H₀ (j : ℂ) := by
      have hzpow : AnalyticAt ℂ (fun s : ℂ ↦ z ^ s) (j : ℂ) := by
        have heq : (fun s : ℂ ↦ z ^ s) = fun s : ℂ ↦ Complex.exp (Complex.log z * s) := by
          ext s; rw [Complex.cpow_def_of_ne_zero hz_ne]
        rw [heq]; exact (analyticAt_const.mul analyticAt_id).cexp
      have hgam : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gamma (1 + (j : ℂ) - s)) (j : ℂ) :=
        AnalyticAt.comp (analyticAt_Gamma_of_ne_neg_nat fun r hr ↦ by
          have hre := congrArg Complex.re hr
          rw [add_sub_cancel_right] at hre
          simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) r]) (analyticAt_const.sub analyticAt_id)
      exact ((hzpow.mul hgam).div analyticAt_id (Nat.cast_ne_zero.mpr (by omega))).neg
    have hfeq : (fun s : ℂ ↦ (s - (j : ℂ)) ^ 1 •
          meijerGIntegrand 1 1 1 2 (fun _ ↦ 1) (productLowerParams 1 j) z s) =ᶠ[𝓝[≠] (j : ℂ)]
        H₀ := by
      filter_upwards [nhdsWithin_le_nhds
          (Metric.ball_mem_nhds (j : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with s hs_ball hs_ne
      rw [Metric.mem_ball, dist_eq_norm] at hs_ball
      have hs_re_gt : (1 / 2 : ℝ) < s.re := by
        have h1 := (Complex.abs_re_le_norm (s - (j : ℂ))).trans_lt hs_ball
        rw [Complex.sub_re, Complex.natCast_re, abs_lt] at h1
        linarith
      have hs_not_neg : ∀ r : ℕ, s ≠ -(r : ℂ) := fun r hr ↦ by
        have hre := congrArg Complex.re hr
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) r]
      have hjs_ne : (j : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs_ne)
      have hgam_rel : (s - (j : ℂ)) * Complex.Gamma ((j : ℂ) - s) =
          -Complex.Gamma (1 + (j : ℂ) - s) := by
        have hg := Complex.Gamma_add_one ((j : ℂ) - s) hjs_ne
        rw [show (j : ℂ) - s + 1 = 1 + (j : ℂ) - s by ring] at hg
        rw [hg]; ring
      change (s - (j : ℂ)) ^ 1 *
          meijerGIntegrand 1 1 1 2 (fun _ ↦ 1) (productLowerParams 1 j) z s = H₀ s
      rw [meijerGIntegrand_productLower_eq 1 j z hs_not_neg, pow_one, pow_one]
      dsimp only [H₀]
      calc (s - (j : ℂ)) * (z ^ s * Complex.Gamma ((j : ℂ) - s) / s)
          = z ^ s * ((s - (j : ℂ)) * Complex.Gamma ((j : ℂ) - s)) / s := by ring
        _ = -(z ^ s * Complex.Gamma (1 + (j : ℂ) - s) / s) := by rw [hgam_rel]; ring
    have hres := TauCeti.Contour.residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul (m := 1) le_rfl
      hH₀_an hfeq
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero,
      one_smul] at hres
    rw [hres]
    dsimp only [H₀]
    rw [add_sub_cancel_right, Complex.Gamma_one, mul_one, Complex.cpow_natCast]
  have hres1 : TauCeti.Contour.residue
      (meijerGIntegrand 1 1 1 2 (fun _ ↦ 1) (productLowerParams 1 j) z) ((j : ℂ) + 1) =
      z ^ (j + 1) / ((j + 1 : ℕ) : ℂ) := by
    let H₁ : ℂ → ℂ := fun s ↦ -(z ^ s * Complex.Gamma (2 + (j : ℂ) - s) / (((j : ℂ) - s) * s))
    have hH₁_an : AnalyticAt ℂ H₁ ((j : ℂ) + 1) := by
      have hzpow : AnalyticAt ℂ (fun s : ℂ ↦ z ^ s) ((j : ℂ) + 1) := by
        have heq : (fun s : ℂ ↦ z ^ s) = fun s : ℂ ↦ Complex.exp (Complex.log z * s) := by
          ext s; rw [Complex.cpow_def_of_ne_zero hz_ne]
        rw [heq]; exact (analyticAt_const.mul analyticAt_id).cexp
      have hgam : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gamma (2 + (j : ℂ) - s)) ((j : ℂ) + 1) :=
        AnalyticAt.comp (analyticAt_Gamma_of_ne_neg_nat fun r hr ↦ by
          rw [show (2 : ℂ) + (j : ℂ) - ((j : ℂ) + 1) = 1 by ring] at hr
          have hre := congrArg Complex.re hr
          simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) r]) (analyticAt_const.sub analyticAt_id)
      have hden_ne : ((j : ℂ) - ((j : ℂ) + 1)) * ((j : ℂ) + 1) ≠ 0 := by
        refine mul_ne_zero (by norm_num) ?_
        have hre : (((j : ℂ) + 1).re) = (j : ℝ) + 1 := by simp
        intro heq; rw [heq] at hre; norm_num at hre; linarith
      exact ((hzpow.mul hgam).div ((analyticAt_const.sub analyticAt_id).mul analyticAt_id)
        hden_ne).neg
    have hfeq : (fun s : ℂ ↦ (s - ((j : ℂ) + 1)) ^ 1 •
          meijerGIntegrand 1 1 1 2 (fun _ ↦ 1) (productLowerParams 1 j) z s) =ᶠ[𝓝[≠] ((j : ℂ) + 1)]
        H₁ := by
      filter_upwards [nhdsWithin_le_nhds
          (Metric.ball_mem_nhds ((j : ℂ) + 1) (by norm_num : (0 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with s hs_ball hs_ne
      rw [Metric.mem_ball, dist_eq_norm] at hs_ball
      have hs_re_gt : (3 / 2 : ℝ) < s.re := by
        have h1 := (Complex.abs_re_le_norm (s - ((j : ℂ) + 1))).trans_lt hs_ball
        rw [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re, abs_lt] at h1
        linarith
      have hs_not_neg : ∀ r : ℕ, s ≠ -(r : ℂ) := fun r hr ↦ by
        have hre := congrArg Complex.re hr
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) r]
      have hs_ne0 : s ≠ 0 := by simpa using hs_not_neg 0
      have hjs_ne : (j : ℂ) - s ≠ 0 := by
        intro heq
        have hre := congrArg Complex.re heq
        have h1 := (Complex.abs_re_le_norm (s - ((j : ℂ) + 1))).trans_lt hs_ball
        rw [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re, abs_lt] at h1
        simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hre
        linarith
      have h1js_ne : 1 + (j : ℂ) - s ≠ 0 := by
        have hs_ne' : s ≠ (j : ℂ) + 1 := hs_ne
        intro heq; apply hs_ne'; linear_combination -heq
      have hgam_rel : (s - ((j : ℂ) + 1)) * Complex.Gamma ((j : ℂ) - s) =
          -Complex.Gamma (2 + (j : ℂ) - s) / ((j : ℂ) - s) := by
        have hg1 := Complex.Gamma_add_one ((j : ℂ) - s) hjs_ne
        have hg2 := Complex.Gamma_add_one (1 + (j : ℂ) - s) h1js_ne
        rw [show (j : ℂ) - s + 1 = 1 + (j : ℂ) - s by ring] at hg1
        rw [show 1 + (j : ℂ) - s + 1 = 2 + (j : ℂ) - s by ring] at hg2
        rw [hg2, hg1]
        have hlin : s - ((j : ℂ) + 1) = -(1 + (j : ℂ) - s) := by ring
        rw [hlin]
        field_simp [hjs_ne]
      change (s - ((j : ℂ) + 1)) ^ 1 *
          meijerGIntegrand 1 1 1 2 (fun _ ↦ 1) (productLowerParams 1 j) z s = H₁ s
      rw [meijerGIntegrand_productLower_eq 1 j z hs_not_neg, pow_one, pow_one]
      dsimp only [H₁]
      have hlhs : (s - ((j : ℂ) + 1)) * (z ^ s * Complex.Gamma ((j : ℂ) - s) / s) =
          z ^ s * ((s - ((j : ℂ) + 1)) * Complex.Gamma ((j : ℂ) - s)) / s := by ring
      rw [hlhs, hgam_rel]
      field_simp [hjs_ne, hs_ne0]
    have hres := TauCeti.Contour.residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul (m := 1) le_rfl
      hH₁_an hfeq
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero,
      one_smul] at hres
    rw [hres]
    dsimp only [H₁]
    have hsub1 : (2 : ℂ) + (j : ℂ) - ((j : ℂ) + 1) = 1 := by ring
    have hsub2 : (j : ℂ) - ((j : ℂ) + 1) = -1 := by ring
    have hj1 : ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [hsub1, hsub2, Complex.Gamma_one, mul_one, hj1, Complex.cpow_natCast]
    ring
  rw [hres0, hres1] at hshift
  have hdiff : meijerG 1 1 1 2 (fun _ ↦ 1) (productLowerParams 1 j) z - z ^ j / (j : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          (∫ t : ℝ, meijerGIntegrand 1 1 1 2 (fun _ ↦ 1) (productLowerParams 1 j) z
            ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        z ^ (j + 1) / ((j + 1 : ℕ) : ℂ) := by
    rw [hshift]; ring
  have hvert := norm_shiftedVertical_productLower_le (m := 1) (j := j) hσ_half hσα hα hθ'
    hz_ne hz_arg
  have hrem_norm : ‖z ^ (j + 1) / ((j + 1 : ℕ) : ℂ)‖ ≤ ‖z‖ ^ (j + 1) := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_self (pow_nonneg (norm_nonneg z) _) (by exact_mod_cast (by omega : 1 ≤ j + 1))
  have hz_sigma_le : ‖z‖ ^ σ ≤ ‖z‖ ^ (j + 1) := by
    have hsplit : σ = (j + 1 : ℕ) + (1 / 2 : ℝ) := by dsimp [σ]; push_cast; ring
    rw [hsplit, Real.rpow_add hz_norm_pos, Real.rpow_natCast]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) _)
      (Real.rpow_le_one (norm_nonneg z) hz_ball.le (by norm_num))
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) (j + 1))]
  calc ‖meijerG 1 1 1 2 (fun _ ↦ 1) (productLowerParams 1 j) z - z ^ j / (j : ℂ)‖
      ≤ ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) *
            ∫ t : ℝ, meijerGIntegrand 1 1 1 2 (fun _ ↦ 1) (productLowerParams 1 j) z
              ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
          ‖z ^ (j + 1) / ((j + 1 : ℕ) : ℂ)‖ := by
        rw [hdiff]; exact norm_sub_le _ _
    _ ≤ C_vert * ‖z‖ ^ σ + ‖z‖ ^ (j + 1) := add_le_add hvert hrem_norm
    _ ≤ C_vert * ‖z‖ ^ (j + 1) + ‖z‖ ^ (j + 1) := by
        linarith [mul_le_mul_of_nonneg_left hz_sigma_le hC_vert_nn]
    _ = (C_vert + 1) * ‖z‖ ^ (j + 1) := by ring

/-- Complex small-$z$ asymptotic of `meijerG m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j)`
for $m \ge 2$ and $j \ge 1$ on any closed sector $|\arg z| \le \theta < m\pi / 2$:
$$G^{m,1}_{1,m+1}(1; \mathbf{j}, 0 \mid z)
  - \frac{(-1)^{m - 1}}{j (m - 1)!} (\log z)^{m - 1} z^j
  = O\bigl((\log z)^{m - 2} z^j\bigr) \qquad (z \to 0,\ |\arg z| \le \theta).$$ -/
theorem meijerG_productLower_sub_leading_isBigO_ge_two (m j : ℕ) (hm : 2 ≤ m) (hj : 1 ≤ j)
    {θ : ℝ} (hθ : θ < (m : ℝ) * Real.pi / 2) :
    (fun z : ℂ ↦ meijerG m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z -
        (-1 : ℂ) ^ (m - 1) / ((j : ℂ) * ((m - 1).factorial : ℂ)) *
          (Complex.log z) ^ (m - 1) * z ^ j)
      =O[nhdsWithin 0 {z : ℂ | z ≠ 0 ∧ |z.arg| ≤ θ}]
        (fun z : ℂ ↦ (Complex.log z) ^ (m - 2) * z ^ j) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  set σ : ℝ := (j : ℝ) + 1 / 2
  set α : ℝ := -(1 / 2 : ℝ)
  have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hσ_half : 1 / 2 ≤ σ := by dsimp [σ]; linarith
  have hσα : (j : ℝ) - σ = α := by dsimp [σ, α]; ring
  have hα : ∀ r : ℕ, α ≠ -(r : ℝ) := fun r hr ↦ by
    have hnat : 2 * r = 1 := by exact_mod_cast (show (2 * (r : ℝ)) = 1 by dsimp [α] at hr; linarith)
    omega
  have hpoles_eq : meijerGRightPolesBelow m (m + 1) (productLowerParams m j) σ = {(j : ℂ)} := by
    ext w
    rw [mem_meijerGRightPolesBelow_iff (Nat.le_succ m), Finset.mem_singleton]
    constructor
    · rintro ⟨⟨l, r, rfl⟩, hre⟩
      simp only [productLowerParams, l.isLt, ↓reduceIte, Complex.add_re,
        Complex.natCast_re, σ] at hre ⊢
      have hr0 : r < 1 := by exact_mod_cast (show (r : ℝ) < 1 by linarith)
      simp [show r = 0 by omega]
    · rintro rfl
      exact ⟨⟨⟨0, hm_pos⟩, 0, by simp [productLowerParams, hm_pos]⟩,
        by simp only [Complex.natCast_re, σ]; linarith⟩
  let C_vert : ℝ := Real.pi⁻¹ * ∫ t : ℝ,
    Real.exp (θ * |t|) * ‖Complex.Gamma ((α : ℂ) - (t : ℂ) * Complex.I)‖ ^ m
  have hC_vert_nn : 0 ≤ C_vert :=
    mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg fun _ ↦ by positivity)
  let G : ℂ → ℂ := fun s ↦ (-1 : ℂ) ^ m * (Complex.Gamma (1 + (j : ℂ) - s)) ^ m * s⁻¹
  have hj_ne_zeroC : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG_an : AnalyticAt ℂ G (j : ℂ) := by
    have hGam : AnalyticAt ℂ (fun s : ℂ ↦ (Complex.Gamma (1 + (j : ℂ) - s)) ^ m) (j : ℂ) :=
      (AnalyticAt.comp (analyticAt_Gamma_of_ne_neg_nat fun r hr ↦ by
        dsimp only [Pi.sub_apply, id_eq] at hr
        rw [add_sub_cancel_right] at hr
        have hre := congrArg Complex.re hr
        simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) r])
        (analyticAt_const.sub analyticAt_id)).pow m
    exact (analyticAt_const.mul hGam).mul (analyticAt_id.inv hj_ne_zeroC)
  let c_coeff : ℕ → ℝ := fun r ↦
    ‖(((m - 1).factorial : ℂ))⁻¹ * ((m - 1).choose r : ℂ) *
      iteratedDeriv (m - 1 - r) G (j : ℂ)‖
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_vert + ∑ r ∈ Finset.range (m - 1), c_coeff r, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-1))),
    self_mem_nhdsWithin] with z hz_ball ⟨hz_ne, hz_arg⟩
  rw [Metric.mem_ball, dist_zero_right] at hz_ball
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hz_lt_one : ‖z‖ < 1 := hz_ball.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlog_lt : Real.log ‖z‖ < -1 := by
    have := (Real.log_lt_log_iff hz_norm_pos (Real.exp_pos (-1))).mpr hz_ball
    rwa [Real.log_exp] at this
  have hlog_norm_ge_one : 1 ≤ ‖Complex.log z‖ := by
    have hre : 1 ≤ |(Complex.log z).re| := by
      rw [Complex.log_re, abs_of_neg (by linarith)]
      linarith
    exact hre.trans (Complex.abs_re_le_norm (Complex.log z))
  have hsec_idx : 1 + (m + 1) < 2 * (m + 1) := by omega
  have hsec : |z.arg| < (((m : ℝ) + ((1 : ℕ) : ℝ)) -
      (((1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) / 2) * Real.pi := by
    refine hz_arg.trans_lt (hθ.trans_eq ?_)
    push_cast; ring
  have hσa : ∀ k : Fin 1, (((fun _ : Fin 1 ↦ (1 : ℂ)) k) - 1).re < σ := fun _ ↦ by
    simp [σ]; linarith
  have hσb_ne : ∀ (l : Fin m) (r : ℕ),
      σ ≠ (productLowerParams m j ⟨l.1, by omega⟩ + (r : ℂ)).re := fun l r heq ↦ by
    simp only [productLowerParams, l.isLt, ↓reduceIte, Complex.add_re,
      Complex.natCast_re, σ] at heq
    exact hα r (by dsimp [α]; linarith)
  have hshift := meijerG_eq_shiftedVertical (m := m) (n := 1) (p := 1) (q := m + 1)
    le_rfl (Nat.le_succ m) hsec_idx (fun _ ↦ 1) (productLowerParams m j) hz_ne hsec hσa hσb_ne
  rw [hpoles_eq, Finset.sum_singleton] at hshift
  let E_z : ℂ → ℂ := fun s ↦ z ^ j * Complex.exp (Complex.log z * (s - (j : ℂ)))
  have hE_an : AnalyticAt ℂ E_z (j : ℂ) :=
    analyticAt_const.mul ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).cexp)
  have hcof_eq : (fun s : ℂ ↦ (s - (j : ℂ)) ^ m •
        meijerGIntegrand m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z s)
      =ᶠ[𝓝[≠] (j : ℂ)] (E_z * G) := by
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (j : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hs_ball hs_ne
    rw [Metric.mem_ball, dist_eq_norm] at hs_ball
    have hs_re_gt : (1 / 2 : ℝ) < s.re := by
      have h1 := (Complex.abs_re_le_norm (s - (j : ℂ))).trans_lt hs_ball
      rw [Complex.sub_re, Complex.natCast_re, abs_lt] at h1
      linarith
    have hs_not_neg : ∀ r : ℕ, s ≠ -(r : ℂ) := fun r hr ↦ by
      have hre := congrArg Complex.re hr
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) r]
    have hjs_ne : (j : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs_ne)
    have hgam_rel : (s - (j : ℂ)) * Complex.Gamma ((j : ℂ) - s) =
        (-1 : ℂ) * Complex.Gamma (1 + (j : ℂ) - s) := by
      have hg := Complex.Gamma_add_one ((j : ℂ) - s) hjs_ne
      rw [show (j : ℂ) - s + 1 = 1 + (j : ℂ) - s by ring] at hg
      rw [hg]; ring
    have hgam_pow : (s - (j : ℂ)) ^ m * (Complex.Gamma ((j : ℂ) - s)) ^ m =
        (-1 : ℂ) ^ m * (Complex.Gamma (1 + (j : ℂ) - s)) ^ m := by
      rw [← mul_pow, hgam_rel, mul_pow]
    have hz_pow : z ^ s = E_z s := by
      dsimp only [E_z]
      rw [← Complex.cpow_natCast z j, Complex.cpow_def_of_ne_zero hz_ne,
        Complex.cpow_def_of_ne_zero hz_ne, ← Complex.exp_add]
      congr 1; ring
    change (s - (j : ℂ)) ^ m *
      meijerGIntegrand m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z s = E_z s * G s
    rw [meijerGIntegrand_productLower_eq m j z hs_not_neg, hz_pow, div_eq_mul_inv]
    calc (s - (j : ℂ)) ^ m * (E_z s * (Complex.Gamma ((j : ℂ) - s)) ^ m * s⁻¹)
        = E_z s * ((s - (j : ℂ)) ^ m * (Complex.Gamma ((j : ℂ) - s)) ^ m) * s⁻¹ := by ring
      _ = E_z s * ((-1 : ℂ) ^ m * (Complex.Gamma (1 + (j : ℂ) - s)) ^ m) * s⁻¹ := by rw [hgam_pow]
      _ = E_z s * G s := by dsimp only [G]; ring
  have hres := TauCeti.Contour.residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul hm1
    (hE_an.mul hG_an) hcof_eq
  have hleib := iteratedDerivWithin_smul (Set.mem_univ (j : ℂ)) uniqueDiffOn_univ (n := m - 1)
    hE_an.contDiffAt.contDiffWithinAt hG_an.contDiffAt.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hleib
  have hm_succ : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  have hderiv_Ez : ∀ r : ℕ,
      iteratedDeriv r E_z (j : ℂ) = z ^ j * (Complex.log z) ^ r := fun r ↦ by
    simpa [E_z] using
      iteratedDeriv_const_mul_cexp_sub (z ^ j) (Complex.log z) (j : ℂ) r (j : ℂ)
  rw [show E_z * G = E_z • G from rfl, hleib] at hres
  have hres_split : TauCeti.Contour.residue
      (meijerGIntegrand m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z) (j : ℂ) =
      (∑ r ∈ Finset.range (m - 1),
        (((m - 1).factorial : ℂ))⁻¹ * ((m - 1).choose r : ℂ) *
          iteratedDeriv (m - 1 - r) G (j : ℂ) * ((Complex.log z) ^ r * z ^ j)) +
      (-((-1 : ℂ) ^ (m - 1) / ((j : ℂ) * ((m - 1).factorial : ℂ)) *
        (Complex.log z) ^ (m - 1) * z ^ j)) := by
    rw [hres, Finset.sum_range_succ, smul_add, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hderiv_Ez r]; simp only [smul_eq_mul, nsmul_eq_mul]; ring
    · rw [Nat.choose_self, one_smul, Nat.sub_self, iteratedDeriv_zero, hderiv_Ez (m - 1)]
      dsimp only [G]
      have hG_eval : (-1 : ℂ) ^ m * (Complex.Gamma (1 + (j : ℂ) - (j : ℂ))) ^ m * (j : ℂ)⁻¹ =
          -((-1 : ℂ) ^ (m - 1)) * (j : ℂ)⁻¹ := by
        rw [add_sub_cancel_right, Complex.Gamma_one, one_pow, mul_one]
        conv_lhs => rw [← hm_succ, pow_succ]
        ring
      rw [smul_eq_mul, hG_eval]; ring
  set lead : ℂ := (-1 : ℂ) ^ (m - 1) / ((j : ℂ) * ((m - 1).factorial : ℂ)) *
    (Complex.log z) ^ (m - 1) * z ^ j
  have hdiff_C : meijerG m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z - lead =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        (∫ t : ℝ, meijerGIntegrand m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z
          ((σ : ℂ) + (t : ℂ) * Complex.I)) -
      ∑ r ∈ Finset.range (m - 1),
        (((m - 1).factorial : ℂ))⁻¹ * ((m - 1).choose r : ℂ) *
          iteratedDeriv (m - 1 - r) G (j : ℂ) * ((Complex.log z) ^ r * z ^ j) := by
    rw [hshift, hres_split]; dsimp [lead]; ring
  have hvert := norm_shiftedVertical_productLower_le hσ_half hσα hα hθ hz_ne hz_arg
  have hrhs_norm : ‖(Complex.log z) ^ (m - 2) * z ^ j‖ =
      ‖Complex.log z‖ ^ (m - 2) * ‖z‖ ^ j := by
    rw [norm_mul, norm_pow, norm_pow]
  have hz_sigma_le : ‖z‖ ^ σ ≤ ‖Complex.log z‖ ^ (m - 2) * ‖z‖ ^ j := by
    have hsplit_pow : ‖z‖ ^ σ = ‖z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ j := by
      dsimp only [σ]; rw [Real.rpow_add hz_norm_pos, Real.rpow_natCast, mul_comm]
    rw [hsplit_pow]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_one (norm_nonneg z) hz_lt_one.le (by norm_num)).trans
        (one_le_pow₀ hlog_norm_ge_one))
      (pow_nonneg (norm_nonneg z) j)
  have hsum_le : ‖∑ r ∈ Finset.range (m - 1),
      (((m - 1).factorial : ℂ))⁻¹ * ((m - 1).choose r : ℂ) *
        iteratedDeriv (m - 1 - r) G (j : ℂ) * ((Complex.log z) ^ r * z ^ j)‖ ≤
      (∑ r ∈ Finset.range (m - 1), c_coeff r) * (‖Complex.log z‖ ^ (m - 2) * ‖z‖ ^ j) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_le : r ≤ m - 2 := by have := Finset.mem_range.mp hr; omega
    rw [norm_mul]
    change c_coeff r * ‖(Complex.log z) ^ r * z ^ j‖ ≤
      c_coeff r * (‖Complex.log z‖ ^ (m - 2) * ‖z‖ ^ j)
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlog_norm_ge_one hr_le)
        (pow_nonneg (norm_nonneg z) j))
      (norm_nonneg _)
  rw [hrhs_norm]
  calc ‖meijerG m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z - lead‖
      ≤ C_vert * ‖z‖ ^ σ +
          (∑ r ∈ Finset.range (m - 1), c_coeff r) * (‖Complex.log z‖ ^ (m - 2) * ‖z‖ ^ j) := by
        rw [hdiff_C]; exact (norm_sub_le _ _).trans (add_le_add hvert hsum_le)
    _ ≤ C_vert * (‖Complex.log z‖ ^ (m - 2) * ‖z‖ ^ j) +
          (∑ r ∈ Finset.range (m - 1), c_coeff r) * (‖Complex.log z‖ ^ (m - 2) * ‖z‖ ^ j) := by
        linarith [mul_le_mul_of_nonneg_left hz_sigma_le hC_vert_nn]
    _ = (C_vert + ∑ r ∈ Finset.range (m - 1), c_coeff r) *
          (‖Complex.log z‖ ^ (m - 2) * ‖z‖ ^ j) := by ring

/-- Full punctured-neighborhood complex small-$z$ asymptotic of
`meijerG m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j)` for $m \ge 3$ and $j \ge 1$ as
$z \to 0$ ($z \ne 0$). -/
theorem meijerG_productLower_sub_leading_isBigO_ge_three (m j : ℕ) (hm : 3 ≤ m) (hj : 1 ≤ j) :
    (fun z : ℂ ↦ meijerG m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) z -
        (-1 : ℂ) ^ (m - 1) / ((j : ℂ) * ((m - 1).factorial : ℂ)) *
          (Complex.log z) ^ (m - 1) * z ^ j)
      =O[𝓝[≠] (0 : ℂ)] (fun z : ℂ ↦ (Complex.log z) ^ (m - 2) * z ^ j) := by
  have hθ : Real.pi < (m : ℝ) * Real.pi / 2 := by
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hbig := meijerG_productLower_sub_leading_isBigO_ge_two m j (by omega) hj hθ
  have hset : {z : ℂ | z ≠ 0 ∧ |z.arg| ≤ Real.pi} = ({0}ᶜ : Set ℂ) := by
    ext z
    simp [Complex.abs_arg_le_pi z]
  rwa [hset] at hbig

/-! ### Exact $m = 0$ residue profile and loop-contour evaluation -/

/-- Exact residue profile of the $m = 0$ Mellin--Barnes integrand
$z^s \Gamma(s) / \Gamma(1 + s) = z^s / s$ across all $w \in \mathbb{C}$ when $z \ne 0$: its sole
nonzero residue is $1$ at $w = 0$, while every point $w \ne 0$ has zero residue. -/
theorem residue_meijerGIntegrand_zero_one_one_one {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    TauCeti.Contour.residue (meijerGIntegrand 0 1 1 1 (fun _ ↦ 1) (fun _ ↦ 0) z) w =
      if w = 0 then 1 else 0 := by
  have hp : (fun _ : Fin 1 ↦ (0 : ℂ)) = productLowerParams 0 1 := by
    ext i; simp [productLowerParams]
  by_cases hneg : ∃ r : ℕ, w = -(r : ℂ)
  · obtain ⟨r, rfl⟩ := hneg
    have hcong : meijerGIntegrand 0 1 1 1 (fun _ ↦ 1) (fun _ ↦ 0) z =ᶠ[𝓝[≠] (-(r : ℂ))]
        fun s ↦ z ^ s / s := by
      filter_upwards [nhdsWithin_le_nhds
          (Metric.ball_mem_nhds (-(r : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with s hs_ball hs_ne
      rw [Metric.mem_ball, dist_eq_norm] at hs_ball
      have hs_avoid : ∀ m' : ℕ, s ≠ -(m' : ℂ) := fun m' hm' ↦ by
        rcases eq_or_ne m' r with rfl | hne_m
        · exact hs_ne hm'
        · have hne_int : (r : ℤ) - (m' : ℤ) ≠ 0 :=
            sub_ne_zero.mpr (Nat.cast_injective.ne hne_m.symm)
          have hdiff : s - -(r : ℂ) = (((r : ℤ) - (m' : ℤ) : ℤ) : ℂ) := by
            rw [hm']; push_cast; ring
          rw [hdiff, Complex.norm_intCast] at hs_ball
          have h1 : (1 : ℝ) ≤ |(((r : ℤ) - (m' : ℤ) : ℤ) : ℝ)| := by
            exact_mod_cast Int.one_le_abs hne_int
          linarith
      rw [hp, meijerGIntegrand_productLower_eq 0 1 z hs_avoid, pow_zero, mul_one]
    rw [TauCeti.Contour.residue_congr_nhdsNE hcong]
    have hzpow : AnalyticAt ℂ (fun s : ℂ ↦ z ^ s) (-(r : ℂ)) := by
      have heq : (fun s : ℂ ↦ z ^ s) = fun s : ℂ ↦ Complex.exp (Complex.log z * s) := by
        ext s; rw [Complex.cpow_def_of_ne_zero hz]
      rw [heq]; exact (analyticAt_const.mul analyticAt_id).cexp
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [Nat.cast_zero, neg_zero, ↓reduceIte] at hzpow ⊢
      have hmul_eq : (fun s : ℂ ↦ (s - 0) ^ 1 • (z ^ s / s)) =ᶠ[𝓝[≠] (0 : ℂ)]
          fun s ↦ z ^ s := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
        simp [smul_eq_mul, mul_div_cancel₀ _ hs]
      simpa using TauCeti.Contour.residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul
        (m := 1) le_rfl hzpow hmul_eq
    · have hw0 : -(r : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hr0)
      rw [ite_eq_right hw0]
      exact TauCeti.Contour.residue_eq_zero_of_analyticAt (hzpow.div analyticAt_id hw0)
  · push Not at hneg
    have hw0 : w ≠ 0 := by simpa using hneg 0
    rw [ite_eq_right hw0]
    exact TauCeti.Contour.residue_eq_zero_of_analyticAt
      (analyticAt_meijerGIntegrand le_rfl (Nat.zero_le 1) (fun _ ↦ 1) (fun _ ↦ 0) hz
        (fun j ↦ j.elim0) (fun _ r ↦ by simpa using hneg r))

/-- Exact loop-contour evaluation of $G^{0,1}_{1,1}(1; 0 \mid z)$ away from the unit circle:
equals $0$ for $\|z\| < 1$ (empty right-hand pole sum) and $1$ for $1 < \|z\|$ (single nonzero
residue at $s = 0$ in the left-hand pole sum). -/
theorem meijerG_zero_one_one_one_eq (j : ℕ) (z : ℂ) :
    meijerG 0 1 1 1 (fun _ ↦ 1) (productLowerParams 0 j) z =
      if ‖z‖ < 1 then 0 else if 1 < ‖z‖ then 1 else 0 := by
  have hp : productLowerParams 0 j = fun _ ↦ 0 := by
    ext i; simp [productLowerParams]
  rw [hp]
  by_cases hz_lt : ‖z‖ < 1
  · rw [ite_eq_left hz_lt, meijerG_of_rightLoop le_rfl (Nat.zero_le 1) (by omega)
      (fun _ ↦ 1) (fun _ ↦ 0) (Or.inr ⟨rfl, hz_lt⟩)]
    have hemp : IsEmpty (meijerGRightPoleSet 0 1 (fun _ : Fin 1 ↦ (0 : ℂ))) := by
      refine ⟨fun w ↦ ?_⟩
      obtain ⟨j', _, _⟩ := (mem_meijerGRightPoleSet_iff (Nat.zero_le 1) _ w.1).mp w.2
      exact Fin.elim0 j'
    simp
  · rw [ite_eq_right hz_lt]
    by_cases hz_gt : 1 < ‖z‖
    · rw [ite_eq_left hz_gt, meijerG_of_leftLoop le_rfl (Nat.zero_le 1) (by omega)
        (fun _ ↦ 1) (fun _ ↦ 0) (Or.inr ⟨rfl, hz_gt⟩)]
      have hz_ne : z ≠ 0 := fun hzero ↦ by
        rw [hzero, norm_zero] at hz_gt; linarith
      have h0_mem : (0 : ℂ) ∈ meijerGLeftPoleSet 1 1 (fun _ : Fin 1 ↦ (1 : ℂ)) := by
        rw [mem_meijerGLeftPoleSet_iff le_rfl]
        exact ⟨⟨0, Nat.zero_lt_one⟩, 0, by simp⟩
      have hcongr : (fun w : meijerGLeftPoleSet 1 1 (fun _ : Fin 1 ↦ (1 : ℂ)) ↦
            TauCeti.Contour.residue
              (meijerGIntegrand 0 1 1 1 (fun _ ↦ 1) (fun _ ↦ 0) z) w.1) =
          fun w : meijerGLeftPoleSet 1 1 (fun _ : Fin 1 ↦ (1 : ℂ)) ↦
            if w = ⟨0, h0_mem⟩ then (1 : ℂ) else 0 := by
        ext w
        rw [residue_meijerGIntegrand_zero_one_one_one hz_ne w.1]
        by_cases hw : w = ⟨0, h0_mem⟩
        · simp [hw]
        · have hw1 : w.1 ≠ 0 := fun h ↦ hw (Subtype.ext h)
          simp [hw, hw1]
      rw [hcongr, tsum_ite_eq]
    · rw [ite_eq_right hz_gt]
      have hz_eq1 : ‖z‖ = 1 := le_antisymm (not_lt.mp hz_gt) (not_lt.mp hz_lt)
      exact meijerG_of_loop_boundary (fun _ ↦ 1) (fun _ ↦ 0) (by omega) rfl hz_eq1

end Papers.arxiv_2206_08815
