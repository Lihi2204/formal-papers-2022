module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Holroyd, Nalini Joshi, "On the
   Perturbed Second Painlev\'{e} Equation", arXiv:2209.01523, https://arxiv.org/abs/2209.01523,
   DOI: https://doi.org/10.1088/1751-8121/acb115. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2209_01523.IntegralEquation
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Perturbed Second Painlevé Equation: Autonomous Blow-Up and Even-Exponent Non-Existence

Autonomous super-cubic energy and blow-up bounds, finite-time singularity for the decaying
family at even exponents $\mu$, and non-existence of Hastings--McLeod-type solutions for
even $\mu \in \mathbb{N}$, for Holroyd and Joshi (`arXiv:2209.01523v1`), under standard Lean
axioms (Theorem 4.2, Remark 4.3, Lemma 4.5, Eq. (4.2), `main.tex:308-313, 336-355`).
-/

public section
open Filter Set
open scoped Topology
namespace Papers.arxiv_2209_01523

/-! ### Autonomous Super-Cubic Blow-Up, Lemma 4.5, Remark 4.3, and Even-`μ` Non-Existence -/

/-- Energy inequality: if $y$ is $C^2$ on $[x, x_0]$, $y' < 0$ on
$(x, x_0)$, and $y'' > y^3$ on $(x, x_0)$, then $y'(x)^2 > \frac{1}{2} y(x)^4 + y'(x_0)^2 -
\frac{1}{2} y(x_0)^4$. -/
theorem supercubic_deriv_sq_gt {y : ℝ → ℝ} {x x₀ : ℝ} (hx : x < x₀)
    (hcd : ContDiffOn ℝ 2 y (Set.Icc x x₀))
    (hcd1 : ContDiffOn ℝ 1 (deriv y) (Set.Icc x x₀))
    (hneg : ∀ t ∈ Set.Ioo x x₀, deriv y t < 0)
    (hineq : ∀ t ∈ Set.Ioo x x₀, y t ^ 3 < deriv (deriv y) t) :
    (1 / 2) * y x ^ 4 + deriv y x₀ ^ 2 - (1 / 2) * y x₀ ^ 4 < deriv y x ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ deriv y t ^ 2 - (1 / 2) * y t ^ 4
  have hg_cont : ContinuousOn g (Set.Icc x x₀) :=
    (hcd1.continuousOn.pow 2).sub (continuousOn_const.mul (hcd.continuousOn.pow 4))
  have hg_anti : StrictAntiOn g (Set.Icc x x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x x₀) hg_cont fun t ht ↦ ?_
    have ht_oo : t ∈ Set.Ioo x x₀ := by rwa [interior_Icc] at ht
    have hnb : Set.Icc x x₀ ∈ 𝓝 t := Icc_mem_nhds ht_oo.1 ht_oo.2
    have hdy := (hcd.contDiffWithinAt (Set.Ioo_subset_Icc_self ht_oo)).differentiableWithinAt
      (by decide) |>.differentiableAt hnb |>.hasDerivAt
    have hddy := (hcd1.contDiffWithinAt (Set.Ioo_subset_Icc_self ht_oo)).differentiableWithinAt
      (by decide) |>.differentiableAt hnb |>.hasDerivAt
    have hg_at : HasDerivAt g (2 * deriv y t * (deriv (deriv y) t - y t ^ 3)) t := by
      refine ((hddy.pow 2).sub ((hdy.pow 4).const_mul (1 / 2))).congr_deriv ?_
      ring
    rw [hg_at.deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two (hneg t ht_oo))
      (sub_pos.mpr (hineq t ht_oo))
  have hlt := hg_anti ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
  dsimp [g] at hlt
  linarith

/-- Half-line blow-up lemma (`main.tex`, lines 343–354): no $C^2$ function $y$ on $(-\infty, x_0]$
can satisfy $y > 0$, $y'(x_0) < 0$, and $y'' > y^3$ on $(-\infty, x_0]$. -/
theorem not_exists_pos_supercubic_Iic (x₀ : ℝ) :
    ¬ ∃ y : ℝ → ℝ, ContDiffOn ℝ 2 y (Set.Iic x₀) ∧ ContDiffOn ℝ 1 (deriv y) (Set.Iic x₀) ∧
      (∀ x ≤ x₀, 0 < y x) ∧ deriv y x₀ < 0 ∧
      (∀ x ≤ x₀, y x ^ 3 < deriv (deriv y) x) := by
  rintro ⟨y, hcd, hcd1, hpos, hdx₀, hineq⟩
  have hneg : ∀ x ≤ x₀, deriv y x < 0 := fun x hx ↦ by
    by_contra! hnn
    let Z : Set ℝ := {t ∈ Set.Icc x x₀ | 0 ≤ deriv y t}
    have hZ_ne : Z.Nonempty := ⟨x, ⟨le_rfl, hx⟩, hnn⟩
    have hZ_bdd : BddAbove Z := ⟨x₀, fun _ ht ↦ ht.1.2⟩
    have hZ_closed : IsClosed Z :=
      (hcd1.continuousOn.mono Set.Icc_subset_Iic_self).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    set t₁ := sSup Z
    have ht₁_mem : t₁ ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
    have ht₁_lt : t₁ < x₀ := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by
      have := ht₁_mem.2; rw [heq] at this; linarith
    have hneg_oo : ∀ t ∈ Set.Ioo t₁ x₀, deriv y t < 0 := fun t ht ↦ by
      by_contra! hnot
      exact absurd (le_csSup hZ_bdd ⟨⟨ht₁_mem.1.1.trans ht.1.le, ht.2.le⟩, hnot⟩)
        (not_le.mpr ht.1)
    have hanti : StrictAntiOn y (Set.Icc t₁ x₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc t₁ x₀)
        (hcd.continuousOn.mono (Set.Icc_subset_Iic_self)) fun t ht ↦ ?_
      rw [interior_Icc] at ht; exact hneg_oo t ht
    have hyt₁ : y x₀ < y t₁ := hanti ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt
    have hsq := supercubic_deriv_sq_gt ht₁_lt (hcd.mono Set.Icc_subset_Iic_self)
      (hcd1.mono Set.Icc_subset_Iic_self) hneg_oo
      fun t ht ↦ hineq t (ht.2.le)
    have hderiv_mono : StrictMonoOn (deriv y) (Set.Iic x₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic x₀) hcd1.continuousOn fun t ht ↦ ?_
      have ht' : t < x₀ := by rwa [interior_Iic] at ht
      exact lt_trans (pow_pos (hpos t ht'.le) 3) (hineq t ht'.le)
    have hd_lt : deriv y t₁ < deriv y x₀ := hderiv_mono ht₁_lt.le le_rfl ht₁_lt
    linarith [ht₁_mem.2]
  have hanti : StrictAntiOn y (Set.Iic x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic x₀) hcd.continuousOn fun t ht ↦ ?_
    rw [interior_Iic] at ht; exact hneg t (le_of_lt ht)
  obtain ⟨x₁, hx₁_lt, hx₁_big⟩ : ∃ x₁ < x₀, (2 * y x₀ ^ 4) ^ (1 / 4 : ℝ) < y x₁ := by
    by_contra! hbd
    set B : ℝ := max ((2 * y x₀ ^ 4) ^ (1 / 4 : ℝ)) (y x₀) + 1
    have hx₁_exist : ∃ x₁ < x₀, deriv y x₁ < -1 := by
      set d₀ := deriv y x₀
      have hdd_ge : ∀ t ≤ x₀, y x₀ ^ 3 < deriv (deriv y) t := fun t ht ↦
        lt_of_le_of_lt (pow_le_pow_left₀ (hpos x₀ le_rfl).le (hanti.antitoneOn ht le_rfl ht) 3)
          (hineq t ht)
      set c := y x₀ ^ 3
      have hc_pos : 0 < c := pow_pos (hpos x₀ le_rfl) 3
      set x₁ := x₀ - (|d₀| + 2) / c
      have hx₁_lt : x₁ < x₀ := by
        dsimp [x₁]; linarith [div_pos (by positivity : 0 < |d₀| + 2) hc_pos]
      have hcd1' : ContinuousOn (deriv y) (Set.Icc x₁ x₀) :=
        hcd1.continuousOn.mono Set.Icc_subset_Iic_self
      obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (deriv y) hx₁_lt hcd1' fun t ht ↦
        (hcd1.contDiffWithinAt ht.2.le).differentiableWithinAt (by decide)
          |>.differentiableAt (Iic_mem_nhds (by linarith [ht.2])) |>.hasDerivAt.differentiableAt
          |>.differentiableWithinAt
      have hξ_gt : c < deriv (deriv y) ξ := hdd_ge ξ hξ.2.le
      have hslope : c < (deriv y x₀ - deriv y x₁) / (x₀ - x₁) := hmvt ▸ hξ_gt
      have hden : 0 < x₀ - x₁ := sub_pos.mpr hx₁_lt
      have hnum : c * (x₀ - x₁) < deriv y x₀ - deriv y x₁ := (lt_div_iff₀ hden).mp hslope
      have hcx : c * (x₀ - x₁) = |d₀| + 2 := by
        dsimp [x₁]; field_simp [hc_pos.ne']; ring
      exact ⟨x₁, hx₁_lt, by dsimp [d₀] at hcx; linarith [le_abs_self d₀]⟩
    obtain ⟨x₁, hx₁_lt, hdx₁⟩ := hx₁_exist
    set x₂ := x₁ - (B + 1)
    have hx₂_lt : x₂ < x₁ := by dsimp [x₂]; linarith [show 0 < B by dsimp [B]; positivity]
    have hderiv_mono : MonotoneOn (deriv y) (Set.Iic x₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic x₀) hcd1.continuousOn
        ((hcd1.differentiableOn (by decide)).mono interior_subset) fun t ht ↦ ?_
      have ht' : t < x₀ := by rwa [interior_Iic] at ht
      exact (lt_trans (pow_pos (hpos t ht'.le) 3) (hineq t ht'.le)).le
    obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope y hx₂_lt
      (hcd.continuousOn.mono fun t ht ↦ ht.2.trans hx₁_lt.le) fun t ht ↦
      (hcd.contDiffWithinAt (ht.2.le.trans hx₁_lt.le)).differentiableWithinAt (by decide)
        |>.differentiableAt (Iic_mem_nhds (lt_trans ht.2 hx₁_lt)) |>.differentiableWithinAt
    have hdξ : deriv y ξ ≤ deriv y x₁ := hderiv_mono (hξ.2.le.trans hx₁_lt.le) hx₁_lt.le hξ.2.le
    have hnum : y x₁ - y x₂ ≤ (-1) * (x₁ - x₂) := by
      have : (y x₁ - y x₂) / (x₁ - x₂) ≤ -1 := by linarith
      exact (div_le_iff₀ (sub_pos.mpr hx₂_lt)).mp this
    have hx₂_lt0 : x₂ < x₀ := lt_trans hx₂_lt hx₁_lt
    have hleB : y x₂ ≤ B := by
      have := hbd x₂ hx₂_lt0
      dsimp [B]; linarith [le_max_left ((2 * y x₀ ^ 4) ^ (1 / 4 : ℝ)) (y x₀)]
    have hyx1_pos : 0 < y x₁ := hpos x₁ hx₁_lt.le
    dsimp [x₂] at hnum; linarith [show y x₁ - y x₂ ≤ -(B + 1) by linarith]
  have hsq_x₁ : (1 / 2) * y x₁ ^ 4 + deriv y x₀ ^ 2 - (1 / 2) * y x₀ ^ 4 < deriv y x₁ ^ 2 :=
    supercubic_deriv_sq_gt hx₁_lt (hcd.mono Set.Icc_subset_Iic_self)
      (hcd1.mono Set.Icc_subset_Iic_self) (fun t ht ↦ hneg t (ht.2.le))
      fun t ht ↦ hineq t (ht.2.le)
  have hquarter : ∀ t ≤ x₁, (1 / 4) * y t ^ 4 < deriv y t ^ 2 := fun t ht ↦ by
    have hsq_t : (1 / 2) * y t ^ 4 + deriv y x₀ ^ 2 - (1 / 2) * y x₀ ^ 4 < deriv y t ^ 2 := by
      rcases eq_or_lt_of_le ht with rfl | htx₁
      · exact hsq_x₁
      · exact supercubic_deriv_sq_gt (lt_trans htx₁ hx₁_lt) (hcd.mono Set.Icc_subset_Iic_self)
          (hcd1.mono Set.Icc_subset_Iic_self) (fun s hs ↦ hneg s hs.2.le)
          fun s hs ↦ hineq s hs.2.le
    have hyt_ge : y x₁ ≤ y t := hanti.antitoneOn (ht.trans hx₁_lt.le) hx₁_lt.le ht
    have h4_ge : y x₁ ^ 4 ≤ y t ^ 4 := pow_le_pow_left₀ (hpos x₁ hx₁_lt.le).le hyt_ge 4
    have hx1_4 : 2 * y x₀ ^ 4 < y x₁ ^ 4 := by
      have hpos_r : 0 ≤ 2 * y x₀ ^ 4 := by positivity
      calc 2 * y x₀ ^ 4 = ((2 * y x₀ ^ 4) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
            rw [← Real.rpow_mul hpos_r]; norm_num
        _ = ((2 * y x₀ ^ 4) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ < y x₁ ^ 4 := pow_lt_pow_left₀ hx₁_big (Real.rpow_nonneg hpos_r _) (by norm_num)
    nlinarith [sq_nonneg (deriv y x₀)]
  have hneg_sq : ∀ t ≤ x₁, deriv y t < -(1 / 2) * y t ^ 2 := fun t ht ↦ by
    have hlt : ((1 / 2) * y t ^ 2) ^ 2 < (-deriv y t) ^ 2 := by
      linarith [hquarter t ht]
    have hpos_rhs : 0 ≤ -deriv y t := neg_nonneg.mpr (hneg t (ht.trans hx₁_lt.le)).le
    have := abs_lt_of_sq_lt_sq' hlt hpos_rhs
    linarith [this.2]
  set x := x₁ - 2 / y x₁
  have hx_lt : x < x₁ := by dsimp [x]; linarith [div_pos zero_lt_two (hpos x₁ hx₁_lt.le)]
  have hinv_cont : ContinuousOn (fun t ↦ (y t)⁻¹) (Set.Icc x x₁) :=
    (hcd.continuousOn.mono fun t (ht : t ∈ Set.Icc x x₁) ↦ ht.2.trans hx₁_lt.le).inv₀
      (fun t (ht : t ∈ Set.Icc x x₁) ↦ (hpos t (ht.2.trans hx₁_lt.le)).ne')
  have hinv_deriv : ∀ t ∈ Set.Ioo x x₁,
      HasDerivAt (fun s ↦ (y s)⁻¹) (-deriv y t / y t ^ 2) t := fun t ht ↦ by
    have ht0 : t ≤ x₀ := ht.2.le.trans hx₁_lt.le
    have hdy := (hcd.contDiffWithinAt ht0).differentiableWithinAt (by decide)
      |>.differentiableAt (Iic_mem_nhds (lt_trans ht.2 hx₁_lt)) |>.hasDerivAt
    exact (hdy.inv (hpos t ht0).ne').congr_deriv (by ring)
  obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (fun t ↦ (y t)⁻¹) hx_lt hinv_cont
    fun t ht ↦ (hinv_deriv t ht).differentiableAt.differentiableWithinAt
  have hslope_gt : 1 / 2 < ((y x₁)⁻¹ - (y x)⁻¹) / (x₁ - x) := by
    rw [← hmvt, (hinv_deriv ξ hξ).deriv]
    have hξ_lt : deriv y ξ < -(1 / 2) * y ξ ^ 2 := hneg_sq ξ hξ.2.le
    have hyξ : 0 < y ξ ^ 2 := pow_pos (hpos ξ (hξ.2.le.trans hx₁_lt.le)) 2
    rw [lt_div_iff₀ hyξ]; linarith
  have hden : 0 < x₁ - x := sub_pos.mpr hx_lt
  have hnum : (1 / 2) * (x₁ - x) < (y x₁)⁻¹ - (y x)⁻¹ := (lt_div_iff₀ hden).mp hslope_gt
  have hinv_pos : 0 < (y x)⁻¹ := inv_pos.mpr (hpos x (hx_lt.le.trans hx₁_lt.le))
  have hhalf : (1 / 2) * (x₁ - x) = (y x₁)⁻¹ := by
    dsimp [x]; field_simp [(hpos x₁ hx₁_lt.le).ne']; ring
  linarith

/-- **Unit-interval blow-up lemma** (Lemma 4.6 proof, `main.tex:359-378`):
if `decayingSol μ k x₁ > max ((|x₁| + 1) ^ ((μ : ℝ) / 2)) 8` and `deriv (decayingSol μ k) x₁ ≤ 0`,
then `decayingSingPoint μ k` lies strictly above `x₁ - 1`, and `decayingSol μ k` stays
positive and strictly decreasing to the left of `x₁`. -/
theorem blowup_in_unit_interval_of_large {μ : ℕ} {k x₁ : ℝ}
    (hx₁ : x₁ ∈ decayingDomain μ k)
    (hbig : max ((|x₁| + 1) ^ ((μ : ℝ) / 2)) 8 < decayingSol μ k x₁)
    (hder : deriv (decayingSol μ k) x₁ ≤ 0) :
    ((x₁ - 1 : ℝ) : EReal) < decayingSingPoint μ k ∧
      ∀ x ∈ decayingDomain μ k, x ≤ x₁ →
        decayingSol μ k x₁ ≤ decayingSol μ k x ∧
          (x < x₁ → deriv (decayingSol μ k) x < 0) ∧ deriv (decayingSol μ k) x ≤ 0 := by
  have hy_sol := isRealPainleveIIMuOn_decayingSol μ k
  rw [isRealPainleveIIMuOn_iff] at hy_sol
  have hcd_dy := hy_sol.2.1.deriv_of_isOpen hy_sol.1 (m := 1) (by norm_num)
  set M := decayingSol μ k x₁
  have hM_gt8 : 8 < M := lt_of_le_of_lt (le_max_right _ _) hbig
  have hM_pow : (|x₁| + 1) ^ ((μ : ℝ) / 2) < M := lt_of_le_of_lt (le_max_left _ _) hbig
  have hM_sq : (|x₁| + 1) ^ μ < M ^ 2 := by
    have hnn : 0 ≤ (|x₁| + 1) ^ ((μ : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    calc (|x₁| + 1) ^ μ = ((|x₁| + 1) ^ ((μ : ℝ) / 2)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
      _ < M ^ 2 := pow_lt_pow_left₀ hM_pow hnn (by norm_num)
  have hsuper_of_ge : ∀ x ∈ decayingDomain μ k, x₁ - 1 < x → x ≤ x₁ →
      M ≤ decayingSol μ k x → decayingSol μ k x ^ 3 < deriv (deriv (decayingSol μ k)) x :=
    fun x hxd hx_gt hx_le hy_ge ↦ by
      rw [hy_sol.2.2 x hxd]
      have hx_pos_val : 0 < decayingSol μ k x := lt_of_lt_of_le (by linarith) hy_ge
      have habs : |x| < |x₁| + 1 := abs_lt.mpr
        ⟨by linarith [neg_abs_le x₁], by linarith [le_abs_self x₁]⟩
      have hpow_lt : |x ^ μ| < decayingSol μ k x ^ 2 := by
        rw [abs_pow]
        calc |x| ^ μ ≤ (|x₁| + 1) ^ μ := pow_le_pow_left₀ (abs_nonneg x) habs.le μ
          _ < M ^ 2 := hM_sq
          _ ≤ decayingSol μ k x ^ 2 := pow_le_pow_left₀ (by linarith) hy_ge 2
      have hneg_pow : -(decayingSol μ k x ^ 2) < x ^ μ := by linarith [(abs_lt.mp hpow_lt).1]
      have h3 : -(decayingSol μ k x ^ 3) < x ^ μ * decayingSol μ k x := by
        calc -(decayingSol μ k x ^ 3) = -(decayingSol μ k x ^ 2) * decayingSol μ k x := by ring
          _ < x ^ μ * decayingSol μ k x := mul_lt_mul_of_pos_right hneg_pow hx_pos_val
      linarith
  have hstep : ∀ x ∈ decayingDomain μ k, x₁ - 1 < x → x < x₁ →
      M < decayingSol μ k x ∧ deriv (decayingSol μ k) x < 0 := by
    intro x hxd hx_gt hxt_lt
    have hsubd : Set.Icc x x₁ ⊆ decayingDomain μ k :=
      fun t ht ↦ mem_decayingDomain_of_ge hxd ht.1
    have hcy : ContinuousOn (decayingSol μ k) (Set.Icc x x₁) :=
      hy_sol.2.1.continuousOn.mono hsubd
    have hcdy : ContinuousOn (deriv (decayingSol μ k)) (Set.Icc x x₁) :=
      hcd_dy.continuousOn.mono hsubd
    have hdd_x1 : M ^ 3 < deriv (deriv (decayingSol μ k)) x₁ :=
      hsuper_of_ge x₁ hx₁ (by linarith) le_rfl le_rfl
    have hnear_x1 : ∃ c ∈ Set.Ioo x x₁,
        ∀ t ∈ Set.Icc c x₁, M ≤ decayingSol μ k t ∧ (t < x₁ → deriv (decayingSol μ k) t < 0) := by
      have hpos_dd : 0 < deriv (deriv (decayingSol μ k)) x₁ :=
        lt_trans (pow_pos (by linarith) 3) hdd_x1
      have hc_cont : ContinuousAt (deriv (deriv (decayingSol μ k))) x₁ := by
        have hce : (fun t ↦ deriv (deriv (decayingSol μ k)) t) =ᶠ[𝓝 x₁]
            fun t ↦ 2 * decayingSol μ k t ^ 3 + t ^ μ * decayingSol μ k t := by
          filter_upwards [hy_sol.1.mem_nhds hx₁] with t ht using hy_sol.2.2 t ht
        refine ((continuousAt_const.mul ((hy_sol.2.1.continuousOn.continuousAt
          (hy_sol.1.mem_nhds hx₁)).pow 3)).add ((continuous_id.pow μ).continuousAt.mul
          (hy_sol.2.1.continuousOn.continuousAt (hy_sol.1.mem_nhds hx₁)))).congr hce.symm
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hc_cont
        (deriv (deriv (decayingSol μ k)) x₁) hpos_dd
      set c := max ((x + x₁) / 2) (x₁ - δ / 2)
      have hcx : x < c := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hcx₁ : c < x₁ := max_lt (by linarith) (by linarith)
      have hdd_pos_c : ∀ t ∈ Set.Icc c x₁, 0 < deriv (deriv (decayingSol μ k)) t := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | htx₁
        · exact hpos_dd
        · have hdist : dist t x₁ < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htx₁)]
            linarith [ht.1, le_max_right ((x + x₁) / 2) (x₁ - δ / 2)]
          have hd := hδ hdist
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).1]
      have hd_mono : StrictMonoOn (deriv (decayingSol μ k)) (Set.Icc c x₁) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc c x₁)
          (hcdy.mono (Set.Icc_subset_Icc hcx.le le_rfl)) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        exact hdd_pos_c t (Set.Ioo_subset_Icc_self ht)
      have hdy_neg_c : ∀ t ∈ Set.Icc c x₁, t < x₁ → deriv (decayingSol μ k) t < 0 :=
        fun t ht htx₁ ↦
          lt_of_lt_of_le (hd_mono ht ⟨hcx₁.le, le_rfl⟩ htx₁) hder
      have hy_anti_c : AntitoneOn (decayingSol μ k) (Set.Icc c x₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc c x₁)
          (hcy.mono (Set.Icc_subset_Icc hcx.le le_rfl)) ?_ fun t ht ↦ ?_
        · exact (hy_sol.2.1.differentiableOn (by decide)).mono
            (interior_subset.trans ((Set.Icc_subset_Icc hcx.le le_rfl).trans hsubd))
        · rw [interior_Icc] at ht
          exact (hdy_neg_c t (Set.Ioo_subset_Icc_self ht) ht.2).le
      refine ⟨c, ⟨hcx, hcx₁⟩, fun t ht ↦ ⟨hy_anti_c ht ⟨hcx₁.le, le_rfl⟩ ht.2, hdy_neg_c t ht⟩⟩
    obtain ⟨c, hc, hc_good⟩ := hnear_x1
    let bad : Set ℝ := {t ∈ Set.Icc x c | decayingSol μ k t ≤ M ∨ 0 ≤ deriv (decayingSol μ k) t}
    by_cases hne : bad.Nonempty
    · have hbdd : BddAbove bad := ⟨c, fun _ ht ↦ ht.1.2⟩
      have hclosed : IsClosed bad := by
        have h1 : IsClosed (Set.Icc x c ∩ decayingSol μ k ⁻¹' Set.Iic M) :=
          (hcy.mono (Set.Icc_subset_Icc le_rfl hc.2.le)).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_Iic
        have h2 : IsClosed (Set.Icc x c ∩ deriv (decayingSol μ k) ⁻¹' Set.Ici 0) :=
          (hcdy.mono (Set.Icc_subset_Icc le_rfl hc.2.le)).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_Ici
        have heq : bad = (Set.Icc x c ∩ decayingSol μ k ⁻¹' Set.Iic M) ∪
            (Set.Icc x c ∩ deriv (decayingSol μ k) ⁻¹' Set.Ici 0) := by
          ext t; simp [bad]
        rw [heq]; exact h1.union h2
      set t₀ := sSup bad
      have ht₀_mem : t₀ ∈ bad := hclosed.csSup_mem hne hbdd
      have ht₀_lt : t₀ < x₁ := lt_of_le_of_lt ht₀_mem.1.2 hc.2
      have hgood_t₀ : ∀ t ∈ Set.Ioc t₀ x₁, t < x₁ →
          M < decayingSol μ k t ∧ deriv (decayingSol μ k) t < 0 := fun t ht htx₁ ↦ by
        rcases lt_or_ge t c with htc | hct
        · have hnot : t ∉ bad := fun h ↦ absurd (le_csSup hbdd h) (not_le.mpr ht.1)
          have htin : t ∈ Set.Icc x c := ⟨ht₀_mem.1.1.trans ht.1.le, htc.le⟩
          dsimp [bad] at hnot
          push Not at hnot
          exact hnot htin
        · have htc_good := hc_good t ⟨hct, ht.2⟩
          refine ⟨?_, htc_good.2 htx₁⟩
          have hcy_anti : StrictAntiOn (decayingSol μ k) (Set.Icc c x₁) := by
            refine strictAntiOn_of_deriv_neg (convex_Icc c x₁)
              (hcy.mono (Set.Icc_subset_Icc hc.1.le le_rfl)) fun s hs ↦ ?_
            rw [interior_Icc] at hs
            exact (hc_good s (Set.Ioo_subset_Icc_self hs)).2 hs.2
          exact hcy_anti ⟨hct, ht.2⟩ ⟨hc.2.le, le_rfl⟩ htx₁
      exfalso
      have hcy_t₀ : StrictAntiOn (decayingSol μ k) (Set.Icc t₀ x₁) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc t₀ x₁)
          (hcy.mono (Set.Icc_subset_Icc ht₀_mem.1.1 le_rfl)) fun s hs ↦ ?_
        rw [interior_Icc] at hs
        exact (hgood_t₀ s ⟨hs.1, hs.2.le⟩ hs.2).2
      have ht₀_gt_M : M < decayingSol μ k t₀ :=
        hcy_t₀ ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt
      have ht₀_dd : ∀ s ∈ Set.Ioo t₀ x₁,
          decayingSol μ k s ^ 3 < deriv (deriv (decayingSol μ k)) s := fun s hs ↦
        hsuper_of_ge s (hsubd ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩)
          (lt_of_lt_of_le hx_gt (ht₀_mem.1.1.trans hs.1.le)) hs.2.le
          (hgood_t₀ s ⟨hs.1, hs.2.le⟩ hs.2).1.le
      have hcdy_t₀ : StrictMonoOn (deriv (decayingSol μ k)) (Set.Icc t₀ x₁) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc t₀ x₁)
          (hcdy.mono (Set.Icc_subset_Icc ht₀_mem.1.1 le_rfl)) fun s hs ↦ ?_
        rw [interior_Icc] at hs
        have hy_s := (hgood_t₀ s ⟨hs.1, hs.2.le⟩ hs.2).1
        exact lt_trans (pow_pos (by linarith) 3) (ht₀_dd s hs)
      have hdt₀_neg : deriv (decayingSol μ k) t₀ < 0 :=
        lt_of_lt_of_le (hcdy_t₀ ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt) hder
      rcases ht₀_mem.2 with h1 | h2 <;> linarith
    · have hx_nbad : x ∉ bad := fun h ↦ hne ⟨x, h⟩
      have hxc : x ≤ c := hc.1.le
      dsimp [bad] at hx_nbad
      push Not at hx_nbad
      exact hx_nbad ⟨le_rfl, hxc⟩
  have hsing_gt : ((x₁ - 1 : ℝ) : EReal) < decayingSingPoint μ k := by
    by_contra! hle
    have hmem_unit : ∀ t ∈ Set.Icc (x₁ - 2 / 3) x₁, t ∈ decayingDomain μ k := fun t ht ↦
      mem_decayingDomain_iff.mpr
        (lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr (by linarith [ht.1])))
    have hm_mem : x₁ - 1 / 3 ∈ decayingDomain μ k :=
      hmem_unit (x₁ - 1 / 3) ⟨by linarith, by linarith⟩
    have hm_gt_M : M < decayingSol μ k (x₁ - 1 / 3) :=
      (hstep (x₁ - 1 / 3) hm_mem (by linarith) (by linarith)).1
    have hdd_ge : ∀ t ∈ Set.Ioo (x₁ - 1 / 3) x₁,
        M ^ 3 < deriv (deriv (decayingSol μ k)) t := fun t ht ↦
      lt_trans (pow_lt_pow_left₀ (hstep t (hmem_unit t ⟨by linarith [ht.1], ht.2.le⟩)
        (by linarith [ht.1]) ht.2).1 (by linarith) (by norm_num))
        (hsuper_of_ge t (hmem_unit t ⟨by linarith [ht.1], ht.2.le⟩)
          (by linarith [ht.1]) ht.2.le
          (hstep t (hmem_unit t ⟨by linarith [ht.1], ht.2.le⟩) (by linarith [ht.1]) ht.2).1.le)
    have hdy_m : deriv (decayingSol μ k) (x₁ - 1 / 3) < -M ^ 3 / 3 := by
      have hcd1' := hcd_dy.continuousOn.mono fun t (ht : t ∈ Set.Icc (x₁ - 1 / 3) x₁) ↦
        hmem_unit t ⟨by linarith [ht.1], ht.2⟩
      obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (deriv (decayingSol μ k))
        (by linarith : x₁ - 1 / 3 < x₁) hcd1' fun t ht ↦
        ((hcd_dy.contDiffAt (hy_sol.1.mem_nhds
          (hmem_unit t ⟨by linarith [ht.1], ht.2.le⟩))).differentiableAt
            (by decide)).differentiableWithinAt
      have hξ_gt : M ^ 3 < deriv (deriv (decayingSol μ k)) ξ := hdd_ge ξ hξ
      rw [hmvt] at hξ_gt
      have hden : 0 < x₁ - (x₁ - 1 / 3) := by norm_num
      have hnum := (lt_div_iff₀ hden).mp hξ_gt
      linarith
    have hmid_mem : x₁ - 1 / 6 ∈ decayingDomain μ k :=
      hmem_unit (x₁ - 1 / 6) ⟨by linarith, by linarith⟩
    have hdy_on : ∀ s ∈ Set.Icc (x₁ - 1 / 3) (x₁ - 1 / 6),
        deriv (decayingSol μ k) s < -M ^ 3 / 6 := fun s hs ↦ by
      have hcd1' := hcd_dy.continuousOn.mono fun t (ht : t ∈ Set.Icc s x₁) ↦
        hmem_unit t ⟨by linarith [hs.1, ht.1], ht.2⟩
      obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (deriv (decayingSol μ k))
        (by linarith [hs.2] : s < x₁) hcd1' fun t ht ↦
        ((hcd_dy.contDiffAt (hy_sol.1.mem_nhds
          (hmem_unit t ⟨by linarith [hs.1, ht.1], ht.2.le⟩))).differentiableAt
            (by decide)).differentiableWithinAt
      have hξ_gt : M ^ 3 < deriv (deriv (decayingSol μ k)) ξ := by
        have hξ_mem := hmem_unit ξ ⟨by linarith [hs.1, hξ.1], hξ.2.le⟩
        have hyξ := (hstep ξ hξ_mem (by linarith [hs.1, hξ.1]) hξ.2).1
        exact lt_trans (pow_lt_pow_left₀ hyξ (by linarith) (by norm_num))
          (hsuper_of_ge ξ hξ_mem (by linarith [hs.1, hξ.1]) hξ.2.le hyξ.le)
      rw [hmvt] at hξ_gt
      have hden : 0 < x₁ - s := by linarith [hs.2]
      have hnum := (lt_div_iff₀ hden).mp hξ_gt
      have h16 : (1 / 6 : ℝ) ≤ x₁ - s := by linarith [hs.2]
      have : (1 / 6 : ℝ) * M ^ 3 ≤ (x₁ - s) * M ^ 3 :=
        mul_le_mul_of_nonneg_right h16 (by positivity)
      linarith
    have hy_m_big : 2 * M < decayingSol μ k (x₁ - 1 / 3) := by
      have hcy' := hy_sol.2.1.continuousOn.mono
        fun t (ht : t ∈ Set.Icc (x₁ - 1 / 3) (x₁ - 1 / 6)) ↦
          hmem_unit t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (decayingSol μ k)
        (by linarith : x₁ - 1 / 3 < x₁ - 1 / 6) hcy' fun t ht ↦
        ((hy_sol.2.1.contDiffAt (hy_sol.1.mem_nhds
          (hmem_unit t ⟨by linarith [ht.1], by linarith [ht.2]⟩))).differentiableAt
            (by decide)).differentiableWithinAt
      have hξ_lt : deriv (decayingSol μ k) ξ < -M ^ 3 / 6 :=
        hdy_on ξ ⟨hξ.1.le, hξ.2.le⟩
      rw [hmvt] at hξ_lt
      have hden : 0 < (x₁ - 1 / 6) - (x₁ - 1 / 3) := by norm_num
      have hnum := (div_lt_iff₀ hden).mp hξ_lt
      have hymid : M < decayingSol μ k (x₁ - 1 / 6) :=
        (hstep (x₁ - 1 / 6) hmid_mem (by linarith) (by linarith)).1
      have hm_cubed : M < M ^ 3 / 36 := by
        have : 64 < M ^ 2 := by nlinarith
        nlinarith
      linarith
    have hinv_le : ∀ t ∈ Set.Ioo (x₁ - 2 / 3) (x₁ - 1 / 3),
        deriv (decayingSol μ k) t < -(1 / 2) * decayingSol μ k t ^ 2 := fun t ht ↦ by
      have hsub_t : Set.Icc t x₁ ⊆ decayingDomain μ k :=
        fun s hs ↦ hmem_unit s ⟨ht.1.le.trans hs.1, hs.2⟩
      have hneg_t : ∀ s ∈ Set.Ioo t x₁, deriv (decayingSol μ k) s < 0 := fun s hs ↦
        (hstep s (hsub_t (Set.Ioo_subset_Icc_self hs)) (by linarith [ht.1, hs.1]) hs.2).2
      have hineq_t : ∀ s ∈ Set.Ioo t x₁,
          decayingSol μ k s ^ 3 < deriv (deriv (decayingSol μ k)) s := fun s hs ↦
        hsuper_of_ge s (hsub_t (Set.Ioo_subset_Icc_self hs)) (by linarith [ht.1, hs.1]) hs.2.le
          (hstep s (hsub_t (Set.Ioo_subset_Icc_self hs)) (by linarith [ht.1, hs.1]) hs.2).1.le
      have hsq := supercubic_deriv_sq_gt (by linarith [ht.2] : t < x₁)
        (hy_sol.2.1.mono hsub_t) (hcd_dy.mono hsub_t) hneg_t hineq_t
      have hy_t_gt_2M : 2 * M < decayingSol μ k t := by
        have hsub_tm : Set.Icc t (x₁ - 1 / 3) ⊆ decayingDomain μ k :=
          fun s hs ↦ hmem_unit s ⟨ht.1.le.trans hs.1, by linarith [hs.2]⟩
        have hanti_tm : AntitoneOn (decayingSol μ k) (Set.Icc t (x₁ - 1 / 3)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc t (x₁ - 1 / 3))
            (hy_sol.2.1.continuousOn.mono hsub_tm) ?_ fun s hs ↦ ?_
          · exact (hy_sol.2.1.differentiableOn (by decide)).mono (interior_subset.trans hsub_tm)
          · rw [interior_Icc] at hs
            exact (hneg_t s ⟨hs.1, by linarith [hs.2]⟩).le
        exact lt_of_lt_of_le hy_m_big (hanti_tm ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2.le)
      have h4 : 2 * M ^ 4 < decayingSol μ k t ^ 4 := by
        have h16 : (2 * M) ^ 4 < decayingSol μ k t ^ 4 :=
          pow_lt_pow_left₀ hy_t_gt_2M (by linarith) (by norm_num)
        nlinarith [pow_pos (by linarith : 0 < M) 4]
      have hquarter : (1 / 4) * decayingSol μ k t ^ 4 < deriv (decayingSol μ k) t ^ 2 := by
        change (1 / 2) * decayingSol μ k t ^ 4 + deriv (decayingSol μ k) x₁ ^ 2 -
          (1 / 2) * M ^ 4 < deriv (decayingSol μ k) t ^ 2 at hsq
        nlinarith [sq_nonneg (deriv (decayingSol μ k) x₁)]
      have hlt_sq : ((1 / 2) * decayingSol μ k t ^ 2) ^ 2 < (-deriv (decayingSol μ k) t) ^ 2 := by
        linarith
      have hdy_t_neg : deriv (decayingSol μ k) t < 0 :=
        (hstep t (hmem_unit t ⟨ht.1.le, by linarith [ht.2]⟩) (by linarith [ht.1])
          (by linarith [ht.2])).2
      have := abs_lt_of_sq_lt_sq' hlt_sq (neg_nonneg.mpr hdy_t_neg.le)
      linarith [this.2]
    have hsub_u : Set.Icc (x₁ - 2 / 3) (x₁ - 1 / 3) ⊆ decayingDomain μ k :=
      fun s hs ↦ hmem_unit s ⟨hs.1, by linarith [hs.2]⟩
    have hy_pos_u : ∀ s ∈ Set.Icc (x₁ - 2 / 3) (x₁ - 1 / 3), 0 < decayingSol μ k s := fun s hs ↦
      by linarith [(hstep s (hsub_u hs) (by linarith [hs.1]) (by linarith [hs.2])).1]
    have hinv_cont : ContinuousOn (fun t ↦ (decayingSol μ k t)⁻¹)
        (Set.Icc (x₁ - 2 / 3) (x₁ - 1 / 3)) :=
      (hy_sol.2.1.continuousOn.mono hsub_u).inv₀ fun s hs ↦ (hy_pos_u s hs).ne'
    have hinv_deriv : ∀ t ∈ Set.Ioo (x₁ - 2 / 3) (x₁ - 1 / 3),
        HasDerivAt (fun s ↦ (decayingSol μ k s)⁻¹)
          (-deriv (decayingSol μ k) t / decayingSol μ k t ^ 2) t := fun t ht ↦ by
      have htd := hsub_u (Set.Ioo_subset_Icc_self ht)
      have hdy := ((hy_sol.2.1.contDiffAt (hy_sol.1.mem_nhds htd)).differentiableAt
        (by decide)).hasDerivAt
      exact (hdy.inv (hy_pos_u t (Set.Ioo_subset_Icc_self ht)).ne').congr_deriv (by ring)
    obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (fun t ↦ (decayingSol μ k t)⁻¹)
      (by linarith : x₁ - 2 / 3 < x₁ - 1 / 3) hinv_cont
      fun t ht ↦ (hinv_deriv t ht).differentiableAt.differentiableWithinAt
    have hslope_gt : 1 / 2 < ((decayingSol μ k (x₁ - 1 / 3))⁻¹ -
        (decayingSol μ k (x₁ - 2 / 3))⁻¹) / ((x₁ - 1 / 3) - (x₁ - 2 / 3)) := by
      rw [← hmvt, (hinv_deriv ξ hξ).deriv]
      have hξ_lt := hinv_le ξ hξ
      have hyξ : 0 < decayingSol μ k ξ ^ 2 :=
        pow_pos (hy_pos_u ξ (Set.Ioo_subset_Icc_self hξ)) 2
      rw [lt_div_iff₀ hyξ]; linarith
    have hden : 0 < (x₁ - 1 / 3) - (x₁ - 2 / 3) := by norm_num
    have hnum := (lt_div_iff₀ hden).mp hslope_gt
    have hinv_m : (decayingSol μ k (x₁ - 1 / 3))⁻¹ < 1 / 16 := by
      have h16 : (16 : ℝ) < decayingSol μ k (x₁ - 1 / 3) := by linarith
      simpa using (inv_lt_inv₀ (by linarith) (by norm_num)).mpr h16
    have hinv_l : 0 < (decayingSol μ k (x₁ - 2 / 3))⁻¹ :=
      inv_pos.mpr (hy_pos_u (x₁ - 2 / 3) ⟨le_rfl, by linarith⟩)
    linarith
  refine ⟨hsing_gt, fun x hxd hxx₁ ↦ ?_⟩
  rcases lt_or_ge (x₁ - 1) x with hgt | hle
  · rcases eq_or_lt_of_le hxx₁ with rfl | hxt_lt
    · exact ⟨le_rfl, fun h ↦ absurd h (lt_irrefl _), hder⟩
    · have hs := hstep x hxd hgt hxt_lt
      exact ⟨hs.1.le, fun _ ↦ hs.2, hs.2.le⟩
  · exfalso
    have hlt : decayingSingPoint μ k < (x : EReal) := mem_decayingDomain_iff.mp hxd
    have hle' : (x : EReal) ≤ ((x₁ - 1 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hle
    exact absurd (lt_trans hsing_gt (lt_of_lt_of_le hlt hle')) (lt_irrefl _)

theorem blowup_in_unit_interval_of_large_of_deriv_neg {μ : ℕ} {k x₁ : ℝ}
    (hx₁ : x₁ ∈ decayingDomain μ k)
    (hbig : max ((|x₁| + 1) ^ ((μ : ℝ) / 2)) 8 < decayingSol μ k x₁)
    (hder : deriv (decayingSol μ k) x₁ < 0) :
    ((x₁ - 1 : ℝ) : EReal) < decayingSingPoint μ k ∧
      ∀ x ∈ decayingDomain μ k, x ≤ x₁ →
        decayingSol μ k x₁ ≤ decayingSol μ k x ∧ deriv (decayingSol μ k) x < 0 := by
  obtain ⟨hsing, hall⟩ := blowup_in_unit_interval_of_large hx₁ hbig hder.le
  refine ⟨hsing, fun x hxd hxx₁ ↦ ?_⟩
  rcases eq_or_lt_of_le hxx₁ with rfl | hlt
  · exact ⟨le_rfl, hder⟩
  · exact ⟨(hall x hxd hxx₁).1, (hall x hxd hxx₁).2.1 hlt⟩

/-- **Lemma 4.5**: for every even $\mu \in \mathbb{N}$ and $k > 0$,
$y_k(x) > 0$, $y_k'(x) < 0$, and $y_k''(x) > 0$ on all of `decayingDomain μ k`, and $y_k$
blows up at some finite real singularity `x_sing`. -/
theorem even_mu_decayingSol_pos_and_singular {μ : ℕ} (hμ : Even μ) {k : ℝ} (hk : 0 < k) :
    (∀ x ∈ decayingDomain μ k, 0 < decayingSol μ k x ∧ deriv (decayingSol μ k) x < 0 ∧
      0 < deriv (deriv (decayingSol μ k)) x) ∧
    ∃ x_sing : ℝ, decayingSingPoint μ k = (x_sing : EReal) := by
  obtain ⟨X₀, hX₀⟩ := exists_Ioi_subset_decayingDomain μ k
  set x₀ := max X₀ 1 + 1
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; positivity
  have hx₀_dom : x₀ ∈ decayingDomain μ k :=
    hX₀ (Set.mem_Ioi.mpr (by dsimp [x₀]; linarith [le_max_left X₀ 1]))
  have hx₀_pos_y : 0 < decayingSol μ k x₀ := decayingSol_pos_of_pos μ hk hx₀_dom hx₀_pos
  have hx₀_neg_dy : deriv (decayingSol μ k) x₀ < 0 :=
    deriv_decayingSol_neg_of_pos μ hk hx₀_dom hx₀_pos
  have hy_sol := isRealPainleveIIMuOn_decayingSol μ k
  rw [isRealPainleveIIMuOn_iff] at hy_sol
  have hcd_dy := hy_sol.2.1.deriv_of_isOpen hy_sol.1 (m := 1) (by norm_num)
  have hpos_neg_all : ∀ x ∈ decayingDomain μ k,
      0 < decayingSol μ k x ∧ deriv (decayingSol μ k) x < 0 := fun x hxd ↦ by
    rcases lt_or_ge x x₀ with hxx₀ | hx₀x
    · let bad : Set ℝ :=
        {t ∈ Set.Icc x x₀ | decayingSol μ k t ≤ 0 ∨ 0 ≤ deriv (decayingSol μ k) t}
      have hsubd : Set.Icc x x₀ ⊆ decayingDomain μ k :=
        fun t ht ↦ mem_decayingDomain_of_ge hxd ht.1
      have hcy : ContinuousOn (decayingSol μ k) (Set.Icc x x₀) :=
        hy_sol.2.1.continuousOn.mono hsubd
      have hcdy : ContinuousOn (deriv (decayingSol μ k)) (Set.Icc x x₀) :=
        hcd_dy.continuousOn.mono hsubd
      by_cases hne : bad.Nonempty
      · have hbdd : BddAbove bad := ⟨x₀, fun _ ht ↦ ht.1.2⟩
        have hclosed : IsClosed bad := by
          have h1 : IsClosed (Set.Icc x x₀ ∩ decayingSol μ k ⁻¹' Set.Iic 0) :=
            hcy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
          have h2 : IsClosed (Set.Icc x x₀ ∩ deriv (decayingSol μ k) ⁻¹' Set.Ici 0) :=
            hcdy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
          have heq : bad = (Set.Icc x x₀ ∩ decayingSol μ k ⁻¹' Set.Iic 0) ∪
              (Set.Icc x x₀ ∩ deriv (decayingSol μ k) ⁻¹' Set.Ici 0) := by
            ext t; simp [bad]
          rw [heq]; exact h1.union h2
        set t₀ := sSup bad
        have ht₀_mem : t₀ ∈ bad := hclosed.csSup_mem hne hbdd
        have ht₀_lt : t₀ < x₀ := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
          rcases ht₀_mem.2 with h1 | h2
          · rw [heq] at h1; linarith
          · rw [heq] at h2; linarith
        have hgood : ∀ t ∈ Set.Ioc t₀ x₀,
            0 < decayingSol μ k t ∧ deriv (decayingSol μ k) t < 0 := fun t ht ↦ by
          by_contra hnot
          have ht_bad : t ∈ bad := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, by
            rcases le_or_gt (decayingSol μ k t) 0 with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (le_of_not_gt fun h2 ↦ hnot ⟨h1, h2⟩)⟩
          exact absurd (le_csSup hbdd ht_bad) (not_le.mpr ht.1)
        have hcy_t₀ : StrictAntiOn (decayingSol μ k) (Set.Icc t₀ x₀) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc t₀ x₀)
            (hcy.mono (Set.Icc_subset_Icc ht₀_mem.1.1 le_rfl)) fun s hs ↦ ?_
          rw [interior_Icc] at hs
          exact (hgood s ⟨hs.1, hs.2.le⟩).2
        have ht₀_pos : 0 < decayingSol μ k t₀ :=
          lt_trans hx₀_pos_y (hcy_t₀ ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt)
        have hcdy_t₀ : StrictMonoOn (deriv (decayingSol μ k)) (Set.Icc t₀ x₀) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc t₀ x₀)
            (hcdy.mono (Set.Icc_subset_Icc ht₀_mem.1.1 le_rfl)) fun s hs ↦ ?_
          rw [interior_Icc] at hs
          have hsd : s ∈ decayingDomain μ k := hsubd ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩
          rw [hy_sol.2.2 s hsd]
          have hy_s := (hgood s ⟨hs.1, hs.2.le⟩).1
          exact add_pos_of_pos_of_nonneg (mul_pos zero_lt_two (pow_pos hy_s 3))
            (mul_nonneg (hμ.pow_nonneg s) hy_s.le)
        have hdt₀_neg : deriv (decayingSol μ k) t₀ < 0 :=
          lt_trans (hcdy_t₀ ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt) hx₀_neg_dy
        exfalso
        rcases ht₀_mem.2 with h1 | h2 <;> linarith
      · have hx_nbad : x ∉ bad := fun h ↦ hne ⟨x, h⟩
        dsimp [bad] at hx_nbad; push Not at hx_nbad
        exact hx_nbad ⟨le_rfl, hxx₀.le⟩
    · have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx₀x
      exact ⟨decayingSol_pos_of_pos μ hk hxd hx_pos,
        deriv_decayingSol_neg_of_pos μ hk hxd hx_pos⟩
  have hconvex_all : ∀ x ∈ decayingDomain μ k, 0 < deriv (deriv (decayingSol μ k)) x := by
    intro x hxd
    have hx_pos := (hpos_neg_all x hxd).1
    rw [hy_sol.2.2 x hxd]
    exact add_pos_of_pos_of_nonneg (mul_pos zero_lt_two (pow_pos hx_pos 3))
      (mul_nonneg (hμ.pow_nonneg x) hx_pos.le)
  refine ⟨fun x hxd ↦ ⟨(hpos_neg_all x hxd).1, (hpos_neg_all x hxd).2, hconvex_all x hxd⟩, ?_⟩
  have hne_bot : decayingSingPoint μ k ≠ ⊥ := by
    intro hbot
    have huniv := decayingDomain_eq_univ_iff.mpr hbot
    refine not_exists_pos_supercubic_Iic x₀ ⟨decayingSol μ k, ?_, ?_, ?_, hx₀_neg_dy, ?_⟩
    · exact hy_sol.2.1.mono (fun x _ ↦ huniv ▸ Set.mem_univ x)
    · exact hcd_dy.mono (fun x _ ↦ huniv ▸ Set.mem_univ x)
    · exact fun x _ ↦ (hpos_neg_all x (huniv ▸ Set.mem_univ x)).1
    · intro x _
      have hxd : x ∈ decayingDomain μ k := huniv ▸ Set.mem_univ x
      have hyx := (hpos_neg_all x hxd).1
      rw [hy_sol.2.2 x hxd]
      have hcube : 0 < decayingSol μ k x ^ 3 := pow_pos hyx 3
      have hterm : 0 ≤ x ^ μ * decayingSol μ k x := mul_nonneg (hμ.pow_nonneg x) hyx.le
      linarith
  have hlt_top := decayingSingPoint_lt_top μ k
  induction h : decayingSingPoint μ k using EReal.rec with
  | bot => exact absurd h hne_bot
  | coe x_sing => exact ⟨x_sing, rfl⟩
  | top => rw [h] at hlt_top; exact absurd hlt_top (lt_irrefl _)

/-- The negative-real-axis formal scale $\psi_{\mu, n}(x) = \sqrt{x^\mu}_- / x^{(\mu + 2) n}$
is a valid asymptotic scale as $x \to -\infty$. -/
theorem isAsymptoticScale_negAxisScale (μ : ℕ) :
    Asymptotics.IsAsymptoticScale Filter.atBot (negAxisScale μ) := by
  rw [Asymptotics.isAsymptoticScale_iff]
  intro k
  have hinv : Tendsto (fun x : ℝ ↦ (x ^ (μ + 2) : ℂ)⁻¹) Filter.atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun x : ℝ ↦ |x| ^ (μ + 2)) Filter.atBot atTop :=
      (tendsto_pow_atTop (by omega : μ + 2 ≠ 0)).comp tendsto_abs_atBot_atTop
    have hpow_inv : Tendsto (fun x : ℝ ↦ (|x| ^ (μ + 2))⁻¹) Filter.atBot (𝓝 0) :=
      hpow.inv_tendsto_atTop
    simpa [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs] using hpow_inv
  have hmul : (fun x : ℝ ↦ (x ^ (μ + 2) : ℂ)⁻¹ * negAxisScale μ k x) =o[Filter.atBot]
      negAxisScale μ k := by
    have h0 : (fun x : ℝ ↦ (x ^ (μ + 2) : ℂ)⁻¹) =o[Filter.atBot] fun _ ↦ (1 : ℂ) :=
      (Asymptotics.isLittleO_one_iff ℂ).mpr hinv
    exact (h0.mul_isBigO (Asymptotics.isBigO_refl (negAxisScale μ k) Filter.atBot)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun x ↦ one_mul _)
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne
  rw [negAxisScale_apply, negAxisScale_apply, mul_add, mul_one]
  field_simp [hx_ne, pow_ne_zero ((μ + 2) * k) hx_ne, pow_ne_zero (μ + 2) hx_ne]
  rw [pow_add]; ring

/-- **Remark 4.3**: when $\mu$ is even, no real-valued function $y : \mathbb{R} \to \mathbb{R}$
can possess the formal series expansion $y_f(x)$ as $x \to -\infty$, because the leading term
$c_0(\mu)\,\psi_{\mu, 0}(x)$ is purely imaginary and nonzero. -/
theorem not_hasAllOrdersPoincareExpansion_ofReal_atBot_of_even {μ : ℕ} (hμ : Even μ)
    (y : ℝ → ℝ) :
    ¬ Asymptotics.HasAllOrdersPoincareExpansion Filter.atBot (negAxisScale μ)
      (fun x ↦ (y x : ℂ)) (painleveFormalCoeff μ) := by
  intro hexp
  have h1 := hexp 1
  have hne : ∀ᶠ x in Filter.atBot, negAxisScale μ 0 x ≠ 0 := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    simpa [negAxisScale_apply] using negAxisSqrtXMu_ne_zero μ hx
  have htend := h1.tendsto_inv_smul_sub_sum (isAsymptoticScale_negAxisScale μ) hne
  have hre : Tendsto (fun x ↦ ((y x : ℂ) / negAxisScale μ 0 x).re) Filter.atBot
      (𝓝 (painleveFormalCoeff μ 0).re) := by
    have h := (Complex.continuous_re.tendsto _).comp htend
    refine h.congr fun x ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have him : Tendsto (fun x ↦ ((y x : ℂ) / negAxisScale μ 0 x).im) Filter.atBot
      (𝓝 (painleveFormalCoeff μ 0).im) := by
    have h := (Complex.continuous_im.tendsto _).comp htend
    refine h.congr fun x ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have him_zero : ∀ᶠ x in Filter.atBot, ((y x : ℂ) / negAxisScale μ 0 x).im = 0 := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    rw [negAxisScale_apply, mul_zero, pow_zero, div_one, negAxisSqrtXMu_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hμ)]
    have hden : (-x) ^ ((μ : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (neg_pos.mpr hx) _).ne'
    change ((y x : ℂ) / (((-x) ^ ((μ : ℝ) / 2) : ℝ) : ℂ)).im = 0
    rw [← Complex.ofReal_div, Complex.ofReal_im]
  have him_lim : (painleveFormalCoeff μ 0).im = 0 :=
    tendsto_nhds_unique (him.congr' him_zero) tendsto_const_nhds
  have hcoeff0 : painleveFormalCoeff μ 0 = Complex.I / Real.sqrt 2 := by
    simp [painleveFormalCoeff_apply, boutrouxCoeff_zero]
  rw [hcoeff0, Complex.div_ofReal_im, Complex.I_im] at him_lim
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  linarith [one_div_pos.mpr hsq2]

/-- **Theorem 4.2 (even-`μ` non-existence)**: for every even $\mu \in
\mathbb{N}$, no Hastings--McLeod-type solution $y : \mathbb{R} \to \mathbb{C}$ of
$\mathrm{P}_{\mathrm{II}}(\mu)$ exists. -/
theorem not_exists_isHastingsMcLeodType_of_even {μ : ℕ} (hμ : Even μ) :
    ¬ ∃ y : ℝ → ℂ, IsHastingsMcLeodType μ y := by
  rintro ⟨y, hy⟩
  rw [isHastingsMcLeodType_iff] at hy
  rcases hy with ⟨hsol, _, k, hk_pos, htk⟩
  have hbot := (eq_ofReal_decayingSol_of_isComplexLinePainleveIIMu hsol htk).1
  obtain ⟨x_sing, hsing⟩ := (even_mu_decayingSol_pos_and_singular hμ hk_pos).2
  rw [hbot] at hsing
  exact EReal.bot_ne_coe x_sing hsing

theorem not_exists_isRealHastingsMcLeodType_of_even {μ : ℕ} (hμ : Even μ) :
    ¬ ∃ y : ℝ → ℝ, IsRealHastingsMcLeodType μ y := by
  rintro ⟨y, hy⟩
  rw [isRealHastingsMcLeodType_iff] at hy
  exact not_exists_isHastingsMcLeodType_of_even hμ ⟨_, hy⟩

end Papers.arxiv_2209_01523
