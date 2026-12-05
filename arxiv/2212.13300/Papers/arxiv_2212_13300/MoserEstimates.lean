module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elves Alves de Barros e Silva, Sergio H.
   Monari Soares, "Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the
   potential and the nonlinear term", arXiv:2212.13300v2, https://arxiv.org/abs/2212.13300.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2212_13300.WeakSolutions

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Potential Sign, Weak Solution Symmetry, and Moser $L^\infty$ Estimates

Formalizes `main.tex` (`arXiv:2212.13300v2`, Sections 2--3):
potential nonnegativity outside $B_R(0)$ under $(g_1)$, sign symmetry of weak solutions, and
uniform Moser $L^\infty$ bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13300
open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology
/-! ### 1. Potential nonnegativity outside `ball 0 R` under `(g_1)` -/
/-- Under `Continuous V` and `(g_1)`, `0 ≤ V x` for all `x` outside `ball 0 R`. -/
theorem pot_nonneg_of_satisfiesG1 {N : ℕ} {V : RN N → ℝ} {g : RN N → ℝ → ℝ} {R k : ℝ} (hVc :
    Continuous V) (hg1 : SatisfiesG1 N V g R k) : ∀ x : RN N, R ≤ ‖x‖ → 0 ≤ V x := by
  rcases hg1 with ⟨hR, hk, hae⟩
  have hk_pos : 0 < 1 / k := div_pos zero_lt_one (zero_lt_one.trans hk)
  have hae_nn : ∀ᵐ x : RN N, R ≤ ‖x‖ → 0 ≤ V x := hae.mono fun x hx hRx ↦ by
    have h1 := (abs_nonneg (g x 1)).trans (hx hRx 1)
    rw [abs_one, mul_one] at h1; exact nonneg_of_mul_nonneg_right h1 hk_pos
  intro x₀ hx₀; by_contra hneg; push Not at hneg; have hx₀_pos : 0 < ‖x₀‖ := hR.trans_le hx₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hVc continuous_const) x₀ hneg
  let t : ℝ := δ / (2 * ‖x₀‖); have ht : 0 < t := div_pos hδ (by positivity)
  let y : RN N := (1 + t) • x₀; have hy_ball : y ∈ ball x₀ δ := by
    rw [mem_ball, dist_eq_norm, show y - x₀ = t • x₀ by dsimp [y]; rw [add_smul, one_smul,
      add_sub_cancel_left], norm_smul, Real.norm_of_nonneg ht.le,
      show t * ‖x₀‖ = δ / 2 by dsimp [t]; field_simp [hx₀_pos.ne']]; linarith
  have hy_norm : R < ‖y‖ := by
    rw [show ‖y‖ = (1 + t) * ‖x₀‖ by dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]]
    nlinarith [mul_pos ht hx₀_pos]
  exact (((isOpen_lt hVc continuous_const).inter (isOpen_lt continuous_const
    continuous_norm)).measure_pos volume ⟨y, hball hy_ball, hy_norm⟩ ).ne' (measure_mono_null (t :=
    {x | ¬ (R ≤ ‖x‖ → 0 ≤ V x)}) (fun _ ⟨hVx, hRx⟩ h ↦ not_lt.mpr (h hRx.le) hVx) (ae_iff.mp
    hae_nn))
/-- Under `Continuous V` and `(g_1)`, `negPotSet V ⊆ ball 0 R`. -/
theorem negPotSet_subset_ball_of_satisfiesG1 {N : ℕ} {V : RN N → ℝ} {g : RN N → ℝ → ℝ} {R k : ℝ}
    (hVc : Continuous V) (hg1 : SatisfiesG1 N V g R k) : negPotSet V ⊆ ball 0 R :=
  fun x hx ↦ mem_ball_zero_iff.mpr (by_contra fun hge ↦
    (mem_negPotSet_iff.mp hx).not_ge (pot_nonneg_of_satisfiesG1 hVc hg1 x (not_lt.mp hge)))
/-- If `u` solves `IsWeakSol V g u`, then `-u` solves `IsWeakSol V (fun x s ↦ -g x (-s)) (-u)`. -/
theorem IsWeakSol.neg {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V} {g : RN N → ℝ → ℝ}
    {u : WeightedD12 N V hV} (hu : IsWeakSol V g u) :
    IsWeakSol V (fun x s ↦ -g x (-s)) (-u) :=
  fun v ↦ by
  obtain ⟨hint, hid⟩ := hu (-v)
  have hae : (fun x ↦ g x (u.val x) * (-v).val x) =ᵐ[volume] fun x ↦ -g x (-((-u).val x)) * v.val x
    := by
    filter_upwards [WeightedD12.val_neg_ae u, WeightedD12.val_neg_ae v] with x hu_n hv_n
    rw [hu_n, hv_n, neg_neg]; ring
  exact
    ⟨hint.congr hae, by rw [inner_neg_left, ← inner_neg_right, hid]; exact integral_congr_ae hae⟩
private lemma IsWeakSol.integral_grad_inner_eq {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {u : WeightedD12 N V hV} (hu : IsWeakSol V g u)
    (w : WeightedD12 N V hV) : Integrable (fun
    x ↦ (g x (u.val x) - V x * u.val x) * w.val x) volume ∧ ∫ x, ⟪u.grad x, w.grad x⟫_ℝ = ∫ x, (g x
    (u.val x) - V x * u.val x) * w.val x := by
  obtain ⟨hg, hid⟩ := hu w; have hpot := WeightedD12.integrable_pot_mul_mul u w
  have hu_gr : Integrable (fun x ↦ ⟪u.grad x, w.grad x⟫_ℝ) volume := (memLp_d12Grad
    u.toD12).integrable_inner (memLp_d12Grad w.toD12)
  rw [WeightedD12.inner_eq_integral, integral_add hu_gr hpot] at hid
  rw [show (fun x ↦ (g x (u.val x) - V x * u.val x) * w.val x) =
    fun x ↦ g x (u.val x) * w.val x - V x * u.val x * w.val x by ext x; ring]
  exact ⟨hg.sub hpot, by rw [integral_sub hg hpot]; linarith⟩
/-! ### 2. Moser iteration `L^∞` estimate -/
private lemma holderTriple_ofReal_one {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := zero_lt_one.trans hq
  exact ⟨by rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr hq0.le),
    ← one_div, ← one_div, hpq, ENNReal.ofReal_one, inv_one]⟩
private lemma lintegral_ofReal_four_le {N : ℕ} {f g₁ g₂ g₃ g₄ : RN N → ℝ} {c₁ c₂ c₃ c₄ : ℝ} (hf :
    Integrable f volume) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hm₁ :
    AEStronglyMeasurable g₁ volume) (hm₂ : AEStronglyMeasurable g₂ volume) (hm₃ :
    AEStronglyMeasurable g₃ volume) (hm₄ : AEStronglyMeasurable g₄ volume) (hnn₁ : ∀ᵐ x, 0 ≤ g₁ x)
    (hnn₂ : ∀ᵐ x, 0 ≤ g₂ x) (hnn₃ : ∀ᵐ x, 0 ≤ g₃ x) (hnn₄ : ∀ᵐ x, 0 ≤ g₄ x) (hle : ∀ᵐ x, f x ≤ c₁ *
    g₁ x + c₂ * g₂ x + c₃ * g₃ x + c₄ * g₄ x) : ENNReal.ofReal (∫ x, f x) ≤ ENNReal.ofReal c₁ *
    eLpNorm g₁ 1 volume + ENNReal.ofReal c₂ * eLpNorm g₂ 1 volume + ENNReal.ofReal c₃ * eLpNorm g₃ 1
    volume + ENNReal.ofReal c₄ * eLpNorm g₄ 1 volume := by
  have hf_pos : Integrable (fun x ↦ max (f x) 0) volume := hf.sup (integrable_zero _ _ _)
  have hterm : ∀ {c : ℝ} {g : RN N → ℝ}, AEStronglyMeasurable g volume →
      AEMeasurable (fun x ↦ ENNReal.ofReal c * ‖g x‖ₑ) volume ∧
      (∫⁻ x, ENNReal.ofReal c * ‖g x‖ₑ) = ENNReal.ofReal c * eLpNorm g 1 volume := fun hmg ↦
    ⟨hmg.eNorm.const_mul _, by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_eNorm hmg]⟩
  obtain ⟨ha₁, he₁⟩ := hterm (c := c₁) hm₁; obtain ⟨ha₂, he₂⟩ := hterm (c := c₂) hm₂
  obtain ⟨ha₃, he₃⟩ := hterm (c := c₃) hm₃; obtain ⟨_, he₄⟩ := hterm (c := c₄) hm₄
  calc ENNReal.ofReal (∫ x, f x) ≤ ENNReal.ofReal (∫ x, max (f x) 0) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hf_pos fun _ ↦ le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) :=
        ofReal_integral_eq_lintegral_ofReal hf_pos (.of_forall fun _ ↦ le_max_right _ _)
    _ ≤ ∫⁻ x, (((ENNReal.ofReal c₁ * ‖g₁ x‖ₑ + ENNReal.ofReal c₂ * ‖g₂ x‖ₑ) +
          ENNReal.ofReal c₃ * ‖g₃ x‖ₑ) + ENNReal.ofReal c₄ * ‖g₄ x‖ₑ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hle, hnn₁, hnn₂, hnn₃, hnn₄] with x hx h1 h2 h3 h4
        refine (ENNReal.ofReal_le_ofReal (max_le hx (by positivity))).trans_eq ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hc₁,
          ENNReal.ofReal_mul hc₂, ENNReal.ofReal_mul hc₃, ENNReal.ofReal_mul hc₄,
          Real.eNorm_eq_ofReal h1, Real.eNorm_eq_ofReal h2, Real.eNorm_eq_ofReal h3,
          Real.eNorm_eq_ofReal h4]
    _ = ENNReal.ofReal c₁ * eLpNorm g₁ 1 volume + ENNReal.ofReal c₂ * eLpNorm g₂ 1 volume +
          ENNReal.ofReal c₃ * eLpNorm g₃ 1 volume + ENNReal.ofReal c₄ * eLpNorm g₄ 1 volume := by
        rw [lintegral_add_left' (f := fun x ↦ (ENNReal.ofReal c₁ * ‖g₁ x‖ₑ + ENNReal.ofReal c₂ * ‖g₂
          x‖ₑ) + ENNReal.ofReal c₃ * ‖g₃ x‖ₑ) ((ha₁.add ha₂).add ha₃), lintegral_add_left' (f := fun
          x ↦ ENNReal.ofReal c₁ * ‖g₁ x‖ₑ + ENNReal.ofReal c₂ * ‖g₂ x‖ₑ) (ha₁.add ha₂),
          lintegral_add_left' ha₁, he₁, he₂, he₃, he₄]
private lemma moser_sum_bounds {σ₀ : ℝ} (hσ₀ : 1 < σ₀) (j : ℕ) : (1 / 2 : ℝ) * (∑ i ∈ Finset.range
    j, (1 / σ₀) ^ (i + 1)) ≤ 1 / (2 * (σ₀ - 1)) ∧ (∑ i ∈ Finset.range j, ((i : ℝ) + 1) * (1 / σ₀) ^
    (i + 1)) ≤ σ₀ / (σ₀ - 1) ^ 2 := by
  have hσ₀_pos : 0 < σ₀ := zero_lt_one.trans hσ₀; have hsub_pos : 0 < σ₀ - 1 := sub_pos.mpr hσ₀
  let r : ℝ := 1 / σ₀; have hr_pos : 0 < r := by positivity
  have h1r_pos : 0 < 1 - r := sub_pos.mpr ((div_lt_one hσ₀_pos).mpr hσ₀)
  have hid1 : ∀ m : ℕ, (1 - r) * ∑ i ∈ Finset.range m, r ^ (i + 1) = r * (1 - r ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ r m]; ring
  have hid2 : ∀ m : ℕ, (1 - r) ^ 2 * ∑ i ∈ Finset.range m, ((i : ℝ) + 1) * r ^ (i + 1) = r - r ^ (m
    + 1) * ((m : ℝ) * (1 - r) + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ r (m + 1)]; push_cast; ring
  have hle1 : ∑ i ∈ Finset.range j, r ^ (i + 1) ≤ 1 / (σ₀ - 1) := by
    rw [show 1 / (σ₀ - 1) = r / (1 - r) by dsimp [r]; field_simp [hσ₀_pos.ne', hsub_pos.ne'],
      le_div_iff₀' h1r_pos, hid1 j]; nlinarith [pow_nonneg hr_pos.le j]
  refine
    ⟨(mul_le_mul_of_nonneg_left hle1 (by positivity)).trans_eq (by field_simp [hsub_pos.ne']), ?_⟩
  rw [show σ₀ / (σ₀ - 1) ^ 2 = r / (1 - r) ^ 2 by dsimp [r]; field_simp [hσ₀_pos.ne', hsub_pos.ne'],
    le_div_iff₀' (sq_pos_of_pos h1r_pos), hid2 j]
  linarith [show 0 ≤ r ^ (j + 1) * ((j : ℝ) * (1 - r) + 1) by positivity]
private lemma ae_abs_le_of_eLpNorm_geom {N : ℕ} {f : RN N → ℝ} {q₀ σ₀ B : ℝ} (hq₀ : 0 < q₀) (hσ₀ : 1
    < σ₀) (hB : 0 ≤ B) (hbound : ∀ j : ℕ, eLpNorm f (ENNReal.ofReal (q₀ * σ₀ ^ j)) volume ≤
    ENNReal.ofReal B) : ∀ᵐ x : RN N, |f x| ≤ B := by
  have hn_ae : ∀ n : ℕ, ∀ᵐ x : RN N, |f x| ≤ B + 1 / ((n : ℝ) + 1) := fun n ↦ by
    let c : ℝ := B + 1 / ((n : ℝ) + 1); have hc_pos : 0 < c := by positivity
    have hS_zero : volume {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} = 0 := by
      rcases eq_or_lt_of_le hB with rfl | hB_pos
      · have h0 := mul_meas_ge_le_pow_eLpNorm' (μ := volume) (f := f) (p := ENNReal.ofReal (q₀ * σ₀
          ^ 0)) (ENNReal.ofReal_pos.mpr (by simpa using hq₀)).ne' ENNReal.ofReal_ne_top
          (ENNReal.ofReal c)
        have hb0 := hbound 0; rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hb0
        rw [show (ENNReal.ofReal (q₀ * σ₀ ^ 0)).toReal = q₀ by
            rw [pow_zero, mul_one, ENNReal.toReal_ofReal hq₀.le],
          hb0, ENNReal.zero_rpow_of_pos hq₀, nonpos_iff_eq_zero, mul_eq_zero] at h0
        exact h0.resolve_left (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hc_pos)
          ENNReal.ofReal_ne_top).ne'
      · have hBc_pos : 0 < B / c := div_pos hB_pos hc_pos
        have hBc_lt1 : B / c < 1 := (div_lt_one hc_pos).mpr
          (by dsimp [c]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
        let r₀ : ℝ := (B / c) ^ (q₀ * (σ₀ - 1))
        have hj_le : ∀ j : ℕ, volume {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} ≤ ENNReal.ofReal (r₀ ^ j) :=
          fun j ↦ by
          let qj : ℝ := q₀ * σ₀ ^ j
          have hqj_pos : 0 < qj := mul_pos hq₀ (pow_pos (zero_lt_one.trans hσ₀) j)
          have h1 := (mul_meas_ge_le_pow_eLpNorm' (μ := volume) (f := f) (p := ENNReal.ofReal qj)
            (ENNReal.ofReal_pos.mpr hqj_pos).ne' ENNReal.ofReal_ne_top (ENNReal.ofReal c)).trans
            (ENNReal.rpow_le_rpow (hbound j) (by rw [ENNReal.toReal_ofReal hqj_pos.le]; linarith))
          rw [ENNReal.toReal_ofReal hqj_pos.le, ENNReal.ofReal_rpow_of_pos hc_pos,
            ENNReal.ofReal_rpow_of_pos hB_pos, show B ^ qj = c ^ qj * (B / c) ^ qj by
              rw [← Real.mul_rpow hc_pos.le hBc_pos.le, mul_div_cancel₀ _ hc_pos.ne'],
            ENNReal.ofReal_mul (by positivity)] at h1
          have hbern : (j : ℝ) * (q₀ * (σ₀ - 1)) ≤ qj := by
            dsimp [qj]; nlinarith [one_add_mul_sub_le_pow (a := σ₀) (by linarith) j]
          exact ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            ENNReal.ofReal_ne_top).mp h1).trans (ENNReal.ofReal_le_ofReal
              ((Real.rpow_le_rpow_of_exponent_ge hBc_pos hBc_lt1.le hbern).trans_eq (by
                dsimp [r₀]; rw [mul_comm (j : ℝ), Real.rpow_mul hBc_pos.le, Real.rpow_natCast])))
        have htend : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (r₀ ^ j)) atTop (𝓝 0) := by
          simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
              (Real.rpow_lt_one hBc_pos.le hBc_lt1 (mul_pos hq₀ (sub_pos.mpr hσ₀))))
        exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend (.of_forall hj_le))
          bot_le
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS_zero] with x hx
    exact ((ENNReal.ofReal_lt_ofReal_iff hc_pos).mp (Real.eNorm_eq_ofReal_abs _ ▸ not_le.mp hx)).le
  filter_upwards [ae_all_iff.mpr hn_ae] with x hx
  have htend_B : Tendsto (fun n : ℕ ↦ B + 1 / ((n : ℝ) + 1)) atTop (𝓝 B) := by
    simpa using (tendsto_const_nhds (x := B)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_B (.of_forall hx)
private def moserKa2 (a₁ a₂ p : ℝ) : ℝ :=
  if a₂ = 0 then 0
  else a₂ * (2 ^ (p - 1) * a₁ * a₂ ^ (p - 2) + 1) * ((a₂ + 1) / a₂) ^ (p - 1) * 2 ^ (p - 1)
private lemma moserKa2_nonneg {a₁ a₂ : ℝ} (p : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) : 0 ≤ moserKa2 a₁ a₂
    p := by
  unfold moserKa2; split_ifs with h0
  · exact le_rfl
  · have ha₂_pos : 0 < a₂ := lt_of_le_of_ne ha₂ (Ne.symm h0); positivity
private lemma moser_pt_g_bound {a₁ a₂ p u_x v_x vm_x g_x : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (hp2 : 2
    < p) (hgt : a₂ < u_x) (hv_eq : v_x = u_x - a₂) (hvm_nn : 0 ≤ vm_x) (hg : |g_x| ≤ a₁ * |u_x| ^ (p
    - 1) + a₂) : g_x * vm_x ≤ (2 * a₁) * (u_x ^ (p - 2) * (v_x * vm_x)) + (a₂ * (2 ^ (p - 1) * a₁ *
    a₂ ^ (p - 2) + 1)) * vm_x := by
  have hu_pos : 0 < u_x := ha₂.trans_lt hgt; have hv_pos : 0 < v_x := by linarith
  have h1 : g_x ≤ a₁ * u_x ^ (p - 1) + a₂ := (le_abs_self g_x).trans
    (by rwa [abs_of_pos hu_pos] at hg)
  have hbase : a₁ * u_x ^ (p - 1) + a₂ ≤ (2 * a₁) * (u_x ^ (p - 2) * v_x) + a₂ * (2 ^ (p - 1) * a₁ *
    a₂ ^ (p - 2) + 1) := by
    rcases le_or_gt a₂ v_x with hav | hav
    · have hp1 : u_x ^ (p - 1) ≤ 2 * u_x ^ (p - 2) * v_x := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hu_pos.ne']
        exact (mul_le_mul_of_nonneg_left (by linarith : u_x ≤ 2 * v_x)
          (Real.rpow_nonneg hu_pos.le _)).trans_eq (by ring)
      have ha₂_le : a₂ ≤ a₂ * (2 ^ (p - 1) * a₁ * a₂ ^ (p - 2) + 1) := by
        rcases eq_or_lt_of_le ha₂ with rfl | ha₂_p <;> [simp; exact le_mul_of_one_le_right ha₂_p.le
          (by linarith [show 0 ≤ 2 ^ (p - 1) * a₁ * a₂ ^ (p - 2) by positivity])]
      linarith [mul_le_mul_of_nonneg_left hp1 ha₁.le]
    · have ha₂_pos : 0 < a₂ := hv_pos.trans hav
      have hp1 : u_x ^ (p - 1) ≤ 2 ^ (p - 1) * a₂ ^ (p - 2) * a₂ :=
        (Real.rpow_le_rpow hu_pos.le (by linarith : u_x ≤ 2 * a₂) (by linarith)).trans_eq (by
          rw [Real.mul_rpow zero_le_two ha₂_pos.le, show p - 1 = (p - 2) + 1 by ring,
            Real.rpow_add_one ha₂_pos.ne']; ring)
      linarith [mul_le_mul_of_nonneg_left hp1 ha₁.le,
        show 0 ≤ (2 * a₁) * (u_x ^ (p - 2) * v_x) by positivity]
  exact (mul_le_mul_of_nonneg_right (h1.trans hbase) hvm_nn).trans_eq (by ring)
private lemma moser_ind_a₂_alg {a₂ p s_star θ₁ L : ℝ} (ha₂_pos : 0 < a₂) (hp2 : 2 < p) (hs_pos : 0 <
    s_star) (hθ₁_pos : 0 < θ₁) (hL_nn : 0 ≤ L) (hexp_le : s_star * θ₁ ≤ p - 1) : ((L / a₂) ^ s_star)
    ^ θ₁ ≤ ((a₂ + 1) / a₂) ^ (p - 1) * 2 ^ (p - 1) * (L ^ (p - 1) + 1) := by
  have hLa_nn : 0 ≤ L / a₂ := div_nonneg hL_nn ha₂_pos.le; rw [← Real.rpow_mul hLa_nn]
  have h2 : 1 + L / a₂ ≤ ((a₂ + 1) / a₂) * (1 + L) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha₂_pos,
      show (1 + L / a₂) * a₂ = a₂ + L by field_simp [ha₂_pos.ne']]
    nlinarith [mul_nonneg ha₂_pos.le hL_nn]
  have hmL_pow : (max L 1) ^ (p - 1) ≤ L ^ (p - 1) + 1 := by
    rcases le_or_gt L 1 with hL1 | hL1
    · rw [max_eq_right hL1, Real.one_rpow]; linarith [Real.rpow_nonneg hL_nn (p - 1)]
    · rw [max_eq_left hL1.le]; linarith
  have h3 : (1 + L) ^ (p - 1) ≤ 2 ^ (p - 1) * (L ^ (p - 1) + 1) :=
    ((Real.rpow_le_rpow (by positivity) (by linarith [le_max_left L 1, le_max_right L 1])
      (by linarith)).trans_eq (Real.mul_rpow zero_le_two
        (le_trans zero_le_one (le_max_right L 1)))).trans
      (mul_le_mul_of_nonneg_left hmL_pow (by positivity))
  exact (((Real.rpow_le_rpow hLa_nn (by linarith) (mul_nonneg hs_pos.le hθ₁_pos.le)).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le)).trans
    ((Real.rpow_le_rpow (by positivity) h2 (by linarith)).trans_eq
      (Real.mul_rpow (by positivity) (by positivity)))).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by positivity))
private lemma moser_one_step {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V} {R k a₁ a₂ p α volBd
    β : ℝ} (hα0 : 0 ≤ α) (hvol : 0 ≤ volBd) (hαV : ∀ x, V x < 0 → -α ≤ V x) (hvolV : volume.real {x
    | V x < 0} ≤ volBd) {g : RN N → ℝ → ℝ} (hg1 : SatisfiesG1 N V g R k) (hg2 : SatisfiesG2 N g a₁
    a₂ p) {u : WeightedD12 N V hV} (hu : IsWeakSol V g u)
    (hβ_ge : (TauCeti.sobolevConjugate N 2 + 2 - p) / 2 ≤ β) :
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
    let L := ‖WeightedD12.toL2StarL u‖; let s_star := TauCeti.sobolevConjugate N 2
    let v := u.posPartAbove hg2.2.1
    let q_prev := ENNReal.ofReal (2 * β * (s_star / (s_star + 2 - p)))
    eLpNorm v.val (ENNReal.ofReal (s_star * β)) volume ^ (2 * β) ≤ ENNReal.ofReal (β ^ 2 *
      (bestSobolevConst N)⁻¹ * ((2 * a₁ * L ^ (p - 2) + α * volBd ^ ((p - 2) / s_star)) + (moserKa2
      a₁ a₂ p * L ^ (p - 1) + (moserKa2 a₁ a₂ p + α * a₂ * (1 + volBd))))) * (eLpNorm v.val q_prev
      volume ^ (2 * β) + eLpNorm v.val q_prev volume ^ (2 * β - 1)) := by
  have hN := hV.dim_ge; let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  have hV_nn := pot_nonneg_of_satisfiesG1 hV.continuous hg1; rcases hg1 with ⟨_, hk, hg1_ae⟩
  have ha₂ : 0 ≤ a₂ := hg2.2.1; rcases hg2 with ⟨ha₁, _, hp2, hp_lt, hg2_ae⟩
  set s_star : ℝ := TauCeti.sobolevConjugate N 2
  have hs_pos : 0 < s_star := zero_lt_two.trans (two_lt_sobolevConjugate_two hN)
  set τ : ℝ := s_star / (p - 2); set τ' : ℝ := s_star / (s_star + 2 - p)
  set σ₀ : ℝ := (s_star + 2 - p) / 2; have hσ₀ : 1 < σ₀ := by dsimp [σ₀]; linarith
  have hβ : 1 < β := lt_of_lt_of_le hσ₀ hβ_ge; have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hτ : 1 < τ := (one_lt_div (by linarith)).mpr (by linarith)
  have hτ' : 1 < τ' := (one_lt_div (by linarith)).mpr (by linarith)
  let _ : ENNReal.HolderTriple (ENNReal.ofReal τ) (ENNReal.ofReal τ') 1 :=
    holderTriple_ofReal_one hτ hτ' (by
      dsimp [τ, τ']; field_simp [hs_pos.ne', show p - 2 ≠ 0 by linarith,
        show s_star + 2 - p ≠ 0 by linarith]; ring)
  set q₁ : ℝ := 2 * β * τ' / (2 * β - 1); have h2β1_pos : 0 < 2 * β - 1 := by linarith
  have hq₁ : 1 < q₁ := (one_lt_div h2β1_pos).mpr (by nlinarith)
  set θ₁ : ℝ := 1 - (2 * β - 1) / (2 * β * τ')
  have hθ₁_pos : 0 < θ₁ := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
  have hθ₁_lt1 : θ₁ < 1 := sub_lt_self 1 (div_pos h2β1_pos (by positivity))
  set q₁' : ℝ := 1 / θ₁; have hq₁' : 1 < q₁' := one_lt_one_div hθ₁_pos hθ₁_lt1
  let _ : ENNReal.HolderTriple (ENNReal.ofReal q₁') (ENNReal.ofReal q₁) 1 :=
    holderTriple_ofReal_one hq₁' hq₁ (by
      dsimp [q₁', θ₁, q₁]
      field_simp [hθ₁_pos.ne', show 2 * β * τ' ≠ 0 by positivity, h2β1_pos.ne']; ring)
  set v : WeightedD12 N V hV := u.posPartAbove ha₂
  have hv_nn : ∀ᵐ x : RN N, 0 ≤ v.val x := (u.val_posPartAbove_ae ha₂).mono fun _ hx ↦ hx.symm ▸
    le_max_right _ _
  set L : ℝ := ‖WeightedD12.toL2StarL u‖; have hL_nn : 0 ≤ L := norm_nonneg _
  have hL_eLp : eLpNorm u.val (d12Exp N) volume = ENNReal.ofReal L := by
    rw [show L = ‖WeightedD12.toL2StarL u‖ from rfl, ofReal_norm, WeightedD12.toL2StarL_apply,
      Lp.eNorm_def]; exact congrArg (fun ν ↦ eLpNorm _ _ ν) (restrict_top_eq N).symm
  set A₃ : ℝ := 2 * a₁ * L ^ (p - 2) + α * volBd ^ ((p - 2) / s_star)
  set A₄ : ℝ := moserKa2 a₁ a₂ p * L ^ (p - 1) + (moserKa2 a₁ a₂ p + α * a₂ * (1 + volBd))
  set E_prev : ℝ≥0∞ := eLpNorm v.val (ENNReal.ofReal (2 * β * τ')) volume
  set RHS_B : ℝ≥0∞ := ENNReal.ofReal (β ^ 2 * (bestSobolevConst N)⁻¹ * (A₃ + A₄)) * (E_prev ^ (2 *
    β) + E_prev ^ (2 * β - 1))
  let u_mk : RN N → ℝ := u.memLp_val.aestronglyMeasurable.mk u.val
  have hu_mk_ae : u.val =ᵐ[volume] u_mk := u.memLp_val.aestronglyMeasurable.ae_eq_mk
  have hs_a₂_meas : MeasurableSet {y : RN N | a₂ < u_mk y} := measurableSet_lt measurable_const
    u.memLp_val.aestronglyMeasurable.measurable_mk
  have hs_V_meas : MeasurableSet {y : RN N | V y < 0} := (isOpen_lt hV.continuous
    continuous_const).measurableSet
  let ind_a₂ : RN N → ℝ := {y | a₂ < u_mk y}.indicator fun _ ↦ 1
  let ind_V : RN N → ℝ := {y | V y < 0}.indicator fun _ ↦ 1
  have hind_eq : ∀ {s : Set (RN N)} {q : ℝ}, MeasurableSet s → 1 < q →
      eLpNorm (s.indicator fun _ ↦ (1 : ℝ)) (ENNReal.ofReal q) volume = (volume s) ^ (1 / q) :=
    fun hs hq ↦ by rw [eLpNorm_indicator_const hs.nullMeasurableSet
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (zero_lt_one.trans hq).le, eNorm_one, one_mul]
  have hvol_V_le : volume {y : RN N | V y < 0} ≤ ENNReal.ofReal volBd := by
    rw [← ENNReal.ofReal_toReal hV.isBounded_neg.measure_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal hvolV
  have hind_V_τ : eLpNorm ind_V (ENNReal.ofReal τ) volume ≤ ENNReal.ofReal (volBd ^ ((p - 2) /
    s_star)) := by
    rw [hind_eq hs_V_meas hτ, show 1 / τ = (p - 2) / s_star by dsimp [τ]; field_simp [hs_pos.ne']]
    exact (ENNReal.rpow_le_rpow hvol_V_le (by positivity)).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg hvol (by positivity))
  have hind_V_q₁' : eLpNorm ind_V (ENNReal.ofReal q₁') volume ≤ ENNReal.ofReal (1 + volBd) := by
    rw [hind_eq hs_V_meas hq₁', show 1 / q₁' = θ₁ by dsimp [q₁']; field_simp [hθ₁_pos.ne']]
    have hrpow_v : volBd ^ θ₁ ≤ 1 + volBd := by
      rcases le_or_gt volBd 1 with hv1 | hv1
      · exact (Real.rpow_le_one hvol hv1 hθ₁_pos.le).trans (by linarith)
      · exact (Real.rpow_le_rpow_of_exponent_le hv1.le hθ₁_lt1.le).trans
          (by rw [Real.rpow_one]; linarith)
    exact ((ENNReal.rpow_le_rpow hvol_V_le hθ₁_pos.le).trans_eq (ENNReal.ofReal_rpow_of_nonneg hvol
      hθ₁_pos.le)).trans (ENNReal.ofReal_le_ofReal hrpow_v)
  have hu_p2 : eLpNorm (fun x ↦ ‖u.val x‖ ^ (p - 2)) (ENNReal.ofReal τ) volume = ENNReal.ofReal (L ^
    (p - 2)) := by
    rw [eLpNorm_norm_rpow u.val u.memLp_val.aestronglyMeasurable (by linarith),
      ← ENNReal.ofReal_mul (zero_lt_one.trans hτ).le,
      show τ * (p - 2) = s_star by dsimp [τ]; field_simp [show p - 2 ≠ 0 by linarith],
      ← d12Exp_def, hL_eLp, ENNReal.ofReal_rpow_of_nonneg hL_nn (by linarith)]
  have hind_a₂_q₁' : 0 < a₂ → eLpNorm ind_a₂ (ENNReal.ofReal q₁') volume ≤ ENNReal.ofReal (((a₂ + 1)
    / a₂) ^ (p - 1) * 2 ^ (p - 1) * (L ^ (p - 1) + 1)) := fun ha₂_pos ↦ by
      have hcongr_eq : volume {y : RN N | a₂ < u_mk y} = volume {y : RN N | a₂ < u.val y} :=
        measure_congr (hu_mk_ae.symm.mono fun y hy ↦ by simp [hy])
      have hsub_a₂ : {y : RN N | a₂ < u.val y} ⊆ {y : RN N | ENNReal.ofReal a₂ ≤ ‖u.val y‖ₑ} := fun
        y (hy : a₂ < u.val y) ↦ by
          change ENNReal.ofReal a₂ ≤ ‖u.val y‖ₑ; rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hy.le.trans (le_abs_self _))
      have hcongr_m := hcongr_eq.le.trans (measure_mono hsub_a₂)
      have hmark := mul_meas_ge_le_pow_eLpNorm' (μ := volume) (f := u.val) (p := d12Exp N)
        (ENNReal.ofReal_pos.mpr hs_pos).ne' d12Exp_ne_top (ENNReal.ofReal a₂)
      rw [d12Exp_toReal hN, hL_eLp, ENNReal.ofReal_rpow_of_pos ha₂_pos,
        ENNReal.ofReal_rpow_of_nonneg hL_nn hs_pos.le,
        show L ^ s_star = a₂ ^ s_star * (L / a₂) ^ s_star by
          rw [← Real.mul_rpow ha₂_pos.le (div_nonneg hL_nn ha₂_pos.le), mul_div_cancel₀ _
            ha₂_pos.ne'], ENNReal.ofReal_mul (by positivity)] at hmark
      have hvol_a₂ : volume {y : RN N | a₂ < u_mk y} ≤ ENNReal.ofReal ((L / a₂) ^ s_star) :=
        (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          ENNReal.ofReal_ne_top).mp ((mul_le_mul_of_nonneg_left hcongr_m bot_le).trans hmark)
      rw [hind_eq hs_a₂_meas hq₁', show 1 / q₁' = θ₁ by dsimp [q₁']; field_simp [hθ₁_pos.ne']]
      have hexp_le : s_star * θ₁ ≤ p - 1 := by
        rw [show s_star * θ₁ = (p - 2) + σ₀ / β by
          dsimp [θ₁, σ₀, τ']
          field_simp [hs_pos.ne', hβ_pos.ne', show s_star + 2 - p ≠ 0 by linarith]; ring]
        linarith [(div_le_one hβ_pos).mpr hβ_ge]
      exact ((ENNReal.rpow_le_rpow hvol_a₂ hθ₁_pos.le).trans_eq
        (ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ₁_pos.le)).trans
        (ENNReal.ofReal_le_ofReal (moser_ind_a₂_alg ha₂_pos hp2 hs_pos hθ₁_pos hL_nn hexp_le))
  have hhold : ∀ {p₁ p₂ : ℝ≥0∞} [ENNReal.HolderTriple p₁ p₂ 1] {c A : ℝ} {B : ℝ≥0∞} {φ f : RN N →
    ℝ}, 0 ≤ c → eLpNorm φ p₁ volume ≤ ENNReal.ofReal A → eLpNorm f p₂ volume ≤ B → ENNReal.ofReal c
    * eLpNorm (fun x ↦ φ x * f x) 1 volume ≤ ENNReal.ofReal (c * A) * B := fun {p₁ p₂ _ c _ _ φ f}
    hc hφ hf ↦ by
      have hh := eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := volume) (p := p₁) (q := p₂) zero_lt_one (φ
        := φ) (f := f)
      change eLpNorm (fun x ↦ φ x * f x) 1 volume ≤ _ at hh
      exact (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul hφ hf bot_le bot_le)) bot_le).trans_eq
        (by rw [← mul_assoc, ← ENNReal.ofReal_mul hc])
  have hn_step : ∀ n : ℕ,
      ∫⁻ x, ‖(v.moserW hβ (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).val x‖ₑ ^ s_star ≤
        RHS_B ^ (s_star / 2) := fun n ↦ by
    set m : ℝ := (n : ℝ) + 1; have hm_pos : 0 < m := by positivity
    let w_m := v.moserW hβ hm_pos.le; let v_m := v.moserV hβ hm_pos.le
    have hwv_ae : ∀ᵐ x, (0 ≤ w_m.val x ∧ w_m.val x ≤ v.val x ^ β) ∧ (0 ≤ v_m.val x ∧ v_m.val x ≤
      v.val x ^ (2 * β - 1)) := by
      filter_upwards [hv_nn, v.val_moserW_ae hv_nn hβ hm_pos.le, v.val_moserV_ae hv_nn hβ hm_pos.le]
        with x hx hwx hvx
      rw [hwx, hvx]; split_ifs with hle
      · exact ⟨⟨Real.rpow_nonneg hx _, le_rfl⟩, ⟨Real.rpow_nonneg hx _, le_rfl⟩⟩
      · have hv_pos : 0 < v.val x := lt_of_le_of_ne hx fun h0 ↦ hle
          (by rw [← h0, Real.zero_rpow (sub_pos.mpr hβ).ne']; exact hm_pos.le)
        refine ⟨⟨mul_nonneg hm_pos.le hx, (mul_le_mul_of_nonneg_right (not_le.mp hle).le hx
            ).trans_eq (by rw [← Real.rpow_add_one hv_pos.ne', sub_add_cancel])⟩,
          ⟨mul_nonneg (sq_nonneg m) hx, (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hm_pos.le (not_le.mp hle).le 2) hx).trans_eq ?_⟩⟩
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hv_pos.le, ← Real.rpow_add_one hv_pos.ne']
        congr 1; push_cast; ring
    obtain ⟨hint_fm, hu_eq⟩ := hu.integral_grad_inner_eq v_m
    have hgrad_eq : ∫ x, ⟪v.grad x, v_m.grad x⟫_ℝ = ∫ x, ⟪u.grad x, v_m.grad x⟫_ℝ := by
      refine integral_congr_ae ?_; filter_upwards [u.val_posPartAbove_ae ha₂, u.grad_posPartAbove_ae
        ha₂, v.grad_moserV_ae hv_nn hβ hm_pos.le] with x hv_v hv_g hvm_g
      by_cases hgt : a₂ < u.val x
      · rw [hv_g, indicator_of_mem hgt]
      · have hv0 : v.val x = 0 := hv_v.trans (max_eq_right (sub_nonpos.mpr (not_lt.mp hgt)))
        rw [hvm_g, hv0, Real.zero_rpow (sub_pos.mpr hβ).ne',
          show (if (0 : ℝ) ≤ m then _ else _) = ((2 * β - 1) * (0 : ℝ) ^ (2 * β - 2)) • v.grad x
            from by simp [hm_pos.le],
          Real.zero_rpow (by linarith : 2 * β - 2 ≠ 0), mul_zero, zero_smul, inner_zero_right,
          inner_zero_right]
    have hsob_wm : ‖d12ValL hN w_m.toD12‖ ^ 2 ≤ β ^ 2 * (bestSobolevConst N)⁻¹ * ∫ x, (g x (u.val x)
      - V x * u.val x) * v_m.val x := by
      have hmos : ‖w_m.toD12‖ ^ 2 ≤ β ^ 2 / (2 * β - 1) * ∫ x, (g x (u.val x) - V x * u.val x) *
        v_m.val x := by
        rw [d12_norm_sq_eq_integral, ← hu_eq, ← hgrad_eq]
        exact WeightedD12.moser_integral_grad_le hv_nn hβ hm_pos.le
      have hd12_le : ‖w_m.toD12‖ ^ 2 ≤
          β ^ 2 * ∫ x, (g x (u.val x) - V x * u.val x) * v_m.val x :=
        hmos.trans (mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg β) (by linarith))
          (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hmos) (by positivity)))
      exact (inv_bestSobolevConst_eq N ▸ d12_sobolev_sq hN w_m.toD12).trans
        ((mul_le_mul_of_nonneg_left hd12_le
          (inv_nonneg.mpr (bestSobolevConst_nonneg N))).trans_eq (by ring))
    have hc₂_nn : 0 ≤ a₂ * (2 ^ (p - 1) * a₁ * a₂ ^ (p - 2) + 1) := by
      rcases eq_or_lt_of_le ha₂ with rfl | ha₂_p <;> [simp; positivity]
    have hpt_fm : ∀ᵐ x : RN N, (g x (u.val x) - V x * u.val x) * v_m.val x ≤ (2 * a₁) * (‖u.val x‖ ^
      (p - 2) * ‖w_m.val x‖ ^ (2 : ℝ)) + α * (ind_V x * ‖w_m.val x‖ ^ (2 : ℝ)) + (a₂ * (2 ^ (p - 1)
      * a₁ * a₂ ^ (p - 2) + 1)) * (ind_a₂ x * v_m.val x) + (α * a₂) * (ind_V x * v_m.val x) := by
      filter_upwards [u.val_posPartAbove_ae ha₂, v.moser_prod_eq_sq_ae hv_nn hβ hm_pos.le,
        v.val_moserV_ae hv_nn hβ hm_pos.le, hwv_ae, hu_mk_ae, hg1_ae, hg2_ae] with x hv_v hprod
        hvm_v hwv_bd humk hgx1 hgx2
      have hvm_nn : 0 ≤ v_m.val x := hwv_bd.2.1
      have hind_a₂_nn : 0 ≤ ind_a₂ x := indicator_nonneg (fun _ _ ↦ zero_le_one) x
      have hind_V_nn : 0 ≤ ind_V x := indicator_nonneg (fun _ _ ↦ zero_le_one) x
      have hrhs_nn : 0 ≤ (2 * a₁) * (‖u.val x‖ ^ (p - 2) * ‖w_m.val x‖ ^ (2 : ℝ)) +
          α * (ind_V x * ‖w_m.val x‖ ^ (2 : ℝ)) +
          (a₂ * (2 ^ (p - 1) * a₁ * a₂ ^ (p - 2) + 1)) * (ind_a₂ x * v_m.val x) +
          (α * a₂) * (ind_V x * v_m.val x) := by positivity
      by_cases hgt : a₂ < u.val x
      · have hu_pos : 0 < u.val x := ha₂.trans_lt hgt; by_cases hRx : R ≤ ‖x‖
        · have h1 := (le_abs_self _).trans (hgx1 hRx (u.val x))
          rw [abs_of_pos hu_pos, mul_assoc] at h1
          have hg_le := h1.trans (mul_le_of_le_one_left (mul_nonneg (hV_nn x hRx) hu_pos.le)
            ((div_le_one (zero_lt_one.trans hk)).mpr hk.le))
          exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg_le) hvm_nn).trans hrhs_nn
        · have hv_eq : v.val x = u.val x - a₂ := hv_v.trans (max_eq_left (sub_pos.mpr hgt).le)
          have hw_sq : ‖w_m.val x‖ ^ (2 : ℝ) = v.val x * v_m.val x := by
            rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← hprod]
          have hg_part : g x (u.val x) * v_m.val x ≤ (2 * a₁) * (‖u.val x‖ ^ (p - 2) * ‖w_m.val x‖ ^
            (2 : ℝ)) + (a₂ * (2 ^ (p - 1) * a₁ * a₂ ^ (p - 2) + 1)) * (ind_a₂ x * v_m.val x) := by
            rw [show ind_a₂ x = 1 from indicator_of_mem (by dsimp; rwa [← humk]) _,
              one_mul, Real.norm_of_nonneg hu_pos.le, hw_sq]
            exact moser_pt_g_bound ha₁ ha₂ hp2 hgt hv_eq hvm_nn (hgx2 (u.val x))
          have hV_part : -V x * u.val x * v_m.val x ≤ α * (ind_V x * ‖w_m.val x‖ ^ (2 : ℝ)) + (α *
            a₂) * (ind_V x * v_m.val x) := by
            by_cases hVx : V x < 0
            · rw [show ind_V x = 1 from indicator_of_mem hVx _, one_mul, one_mul, hw_sq,
                show -V x * u.val x * v_m.val x = -V x * ((v.val x + a₂) * v_m.val x) by
                  rw [show u.val x = v.val x + a₂ by linarith]; ring]
              exact (mul_le_mul_of_nonneg_right (neg_le.mp (hαV x hVx))
                (mul_nonneg (by linarith) hvm_nn)).trans_eq (by ring)
            · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
                (not_lt.mp hVx)) hu_pos.le) hvm_nn).trans (by positivity)
          linarith
      · have hv0 : v.val x = 0 := hv_v.trans (max_eq_right (sub_nonpos.mpr (not_lt.mp hgt)))
        have hvm0 : v_m.val x = 0 := by
          rw [hvm_v, hv0, Real.zero_rpow (sub_pos.mpr hβ).ne',
            show (if (0 : ℝ) ≤ m then _ else _) = (0 : ℝ) ^ (2 * β - 1) from by simp [hm_pos.le],
            Real.zero_rpow h2β1_pos.ne']
        exact (by rw [hvm0, mul_zero] : (g x (u.val x) - V x * u.val x) * v_m.val x = 0).trans_le
          hrhs_nn
    have hm_w : AEStronglyMeasurable (fun x ↦ ‖w_m.val x‖ ^ (2 : ℝ)) volume :=
      (w_m.memLp_val.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℝ)).aestronglyMeasurable
    have h_ofReal_I := lintegral_ofReal_four_le hint_fm (by positivity) hα0 hc₂_nn (mul_nonneg hα0
      ha₂) ((u.memLp_val.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)
      ).aestronglyMeasurable.mul hm_w) ((aestronglyMeasurable_const.indicator hs_V_meas).mul hm_w)
      ((aestronglyMeasurable_const.indicator hs_a₂_meas).mul v_m.memLp_val.aestronglyMeasurable)
      ((aestronglyMeasurable_const.indicator hs_V_meas).mul v_m.memLp_val.aestronglyMeasurable)
      (.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg
      (norm_nonneg _) _)) (.of_forall fun x ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one)
      x) (Real.rpow_nonneg (norm_nonneg _) _)) (hwv_ae.mono fun x hx ↦ mul_nonneg (indicator_nonneg
      (fun _ _ ↦ zero_le_one) x) hx.2.1) (hwv_ae.mono fun x hx ↦ mul_nonneg (indicator_nonneg (fun _
      _ ↦ zero_le_one) x) hx.2.1) hpt_fm
    have hwm_τ' : eLpNorm (fun x ↦ ‖w_m.val x‖ ^ (2 : ℝ)) (ENNReal.ofReal τ') volume ≤ E_prev ^ (2 *
      β) := by
      refine (eLpNorm_mono_ae (g := fun x ↦ ‖v.val x‖ ^ (2 * β)) hm_w ?_).trans_eq (by
        rw [eLpNorm_norm_rpow v.val v.memLp_val.aestronglyMeasurable (by positivity),
          ← ENNReal.ofReal_mul (zero_lt_one.trans hτ').le, mul_comm τ' (2 * β)])
      filter_upwards [hv_nn, hwv_ae] with x hvx hwvx
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hwvx.1.1,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hvx]
      exact (Real.rpow_le_rpow hwvx.1.1 hwvx.1.2 zero_le_two).trans_eq
        (by rw [← Real.rpow_mul hvx, mul_comm])
    have hvm_q₁ : eLpNorm v_m.val (ENNReal.ofReal q₁) volume ≤ E_prev ^ (2 * β - 1) := by
      refine (eLpNorm_mono_ae (g := fun x ↦ ‖v.val x‖ ^ (2 * β - 1))
        v_m.memLp_val.aestronglyMeasurable ?_).trans_eq (by
          rw [eLpNorm_norm_rpow v.val v.memLp_val.aestronglyMeasurable h2β1_pos,
            ← ENNReal.ofReal_mul (zero_lt_one.trans hq₁).le,
            show q₁ * (2 * β - 1) = 2 * β * τ' by dsimp [q₁]; field_simp [h2β1_pos.ne']])
      filter_upwards [hv_nn, hwv_ae] with x hvx hwvx
      rw [Real.norm_of_nonneg hwvx.2.1, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg hvx]; exact hwvx.2.2
    have ht1 := hhold (by positivity : 0 ≤ 2 * a₁) hu_p2.le hwm_τ'
    have ht3 := hhold hα0 hind_V_τ hwm_τ'; have ht4 := hhold (mul_nonneg hα0 ha₂) hind_V_q₁' hvm_q₁
    have ht2 : ENNReal.ofReal (a₂ * (2 ^ (p - 1) * a₁ * a₂ ^ (p - 2) + 1)) * eLpNorm (fun x ↦ ind_a₂
      x * v_m.val x) 1 volume ≤ ENNReal.ofReal (moserKa2 a₁ a₂ p * L ^ (p - 1) + moserKa2 a₁ a₂ p) *
      E_prev ^ (2 * β - 1) := by
      rcases eq_or_lt_of_le ha₂ with rfl | ha₂_pos <;> [simp;
        exact (hhold hc₂_nn (hind_a₂_q₁' ha₂_pos) hvm_q₁).trans_eq (by
          congr 2; simp only [moserKa2, ha₂_pos.ne', ↓reduceIte]; ring)]
    have hsum_I : ENNReal.ofReal (∫ x, (g x (u.val x) - V x * u.val x) * v_m.val x) ≤ ENNReal.ofReal
      (A₃ + A₄) * (E_prev ^ (2 * β) + E_prev ^ (2 * β - 1)) := by
      have hk_nn := moserKa2_nonneg p ha₁ ha₂
      have hA₃_nn : 0 ≤ A₃ := by dsimp [A₃]; positivity
      have hA₄_nn : 0 ≤ A₄ := by dsimp [A₄]; positivity
      refine (h_ofReal_I.trans (add_le_add (add_le_add (add_le_add ht1 ht3) ht2) ht4)).trans ?_
      rw [add_assoc (_ + _), ← add_mul, ← add_mul,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), add_assoc (moserKa2 a₁ a₂ p * _),
        mul_add (ENNReal.ofReal (A₃ + A₄))]
      exact add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
        (a := A₃) hA₄_nn)) bot_le) (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_left (a := A₄) hA₃_nn)) bot_le)
    have hwm_sq : (eLpNorm w_m.val (d12Exp N) volume) ^ (2 : ℝ) ≤ RHS_B := by
      have he : eLpNorm w_m.val (d12Exp N) volume = ENNReal.ofReal ‖d12ValL hN w_m.toD12‖ := by
        rw [ofReal_norm, Lp.eNorm_def]
        exact congrArg (fun ν ↦ eLpNorm _ _ ν) (restrict_top_eq N).symm
      have hc_nn : 0 ≤ β ^ 2 * (bestSobolevConst N)⁻¹ := mul_nonneg (sq_nonneg _) (inv_nonneg.mpr
        (bestSobolevConst_nonneg N))
      calc (eLpNorm w_m.val (d12Exp N) volume) ^ (2 : ℝ)
          = ENNReal.ofReal (‖d12ValL hN w_m.toD12‖ ^ 2) := by
            rw [he, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
        _ ≤ ENNReal.ofReal (β ^ 2 * (bestSobolevConst N)⁻¹) *
              ENNReal.ofReal (∫ x, (g x (u.val x) - V x * u.val x) * v_m.val x) :=
            (ENNReal.ofReal_le_ofReal hsob_wm).trans_eq (ENNReal.ofReal_mul hc_nn)
        _ ≤ RHS_B := (mul_le_mul_of_nonneg_left hsum_I bot_le).trans_eq
            (by rw [← mul_assoc, ← ENNReal.ofReal_mul hc_nn])
    have heLp := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := d12Exp N) (ENNReal.ofReal_pos.mpr
      hs_pos).ne' d12Exp_ne_top w_m.memLp_val.aestronglyMeasurable
    rw [d12Exp_toReal hN] at heLp
    rw [show (∫⁻ x, ‖w_m.val x‖ₑ ^ s_star) =
        ((eLpNorm w_m.val (d12Exp N) volume) ^ (2 : ℝ)) ^ (s_star / 2) by
      rw [heLp, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / s_star) * ((2 : ℝ) * (s_star / 2)) = 1 by field_simp [hs_pos.ne'],
        ENNReal.rpow_one]]
    exact ENNReal.rpow_le_rpow hwm_sq (by positivity)
  have hfatou : ∫⁻ x, ‖v.val x‖ₑ ^ (s_star * β) ≤ RHS_B ^ (s_star / 2) := by
    let F : ℕ → RN N → ℝ≥0∞ := fun n x ↦
      ‖(v.moserW hβ (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).val x‖ₑ ^ s_star
    have hae_lim : ∀ᵐ x : RN N, ‖v.val x‖ₑ ^ (s_star * β) = liminf (fun n ↦ F n x) atTop := by
      filter_upwards [hv_nn, ae_all_iff.mpr fun n : ℕ ↦
        v.val_moserW_ae hv_nn hβ (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)] with x hvx hwn
      obtain ⟨K, hK⟩ := exists_nat_gt (v.val x ^ (β - 1))
      refine (tendsto_const_nhds.congr' ?_).liminf_eq.symm
      filter_upwards [eventually_ge_atTop K] with n hn
      have hle_n : v.val x ^ (β - 1) ≤ (n : ℝ) + 1 := hK.le.trans
        (by linarith [show (K : ℝ) ≤ n by exact_mod_cast hn])
      dsimp [F]; simp only [hwn n, hle_n, ↓reduceIte]
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hvx _), Real.eNorm_eq_ofReal hvx, ←
        ENNReal.ofReal_rpow_of_nonneg hvx hβ_pos.le, ← ENNReal.rpow_mul, mul_comm β s_star]
    exact (lintegral_congr_ae hae_lim).trans_le ((lintegral_liminf_le' (f := F) fun n ↦
      ((v.moserW hβ (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).memLp_val.aestronglyMeasurable
        ).eNorm.pow_const s_star).trans
      ((Filter.liminf_le_liminf (.of_forall hn_step)).trans_eq (liminf_const _)))
  have hv_eLp := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := ENNReal.ofReal (s_star * β))
    (ENNReal.ofReal_pos.mpr (mul_pos hs_pos hβ_pos)).ne' ENNReal.ofReal_ne_top
    v.memLp_val.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal (mul_pos hs_pos hβ_pos).le] at hv_eLp
  change eLpNorm v.val (ENNReal.ofReal (s_star * β)) volume ^ (2 * β) ≤ RHS_B
  rw [hv_eLp, ← ENNReal.rpow_mul,
    show 1 / (s_star * β) * (2 * β) = 2 / s_star by field_simp [hs_pos.ne', hβ_pos.ne']]
  exact (ENNReal.rpow_le_rpow hfatou (by positivity)).trans_eq
    (by rw [← ENNReal.rpow_mul, show s_star / 2 * (2 / s_star) = 1 by field_simp [hs_pos.ne'],
      ENNReal.rpow_one])
private def moserConsts (N : ℕ) (a₁ a₂ p α volBd : ℝ) : ℝ × ℝ × ℝ :=
  let s_star := TauCeti.sobolevConjugate N 2; let σ₀ := (s_star + 2 - p) / 2
  let Λ := σ₀ ^ (2 * σ₀ / (σ₀ - 1)); let μ_c := 2 ^ (s_star - p) * Λ * 2 * (bestSobolevConst N)⁻¹
  (μ_c * (2 * a₁), μ_c * moserKa2 a₁ a₂ p,
    μ_c * (α * volBd ^ ((p - 2) / s_star) + moserKa2 a₁ a₂ p + α * a₂ * (1 + volBd)) +
      2 ^ (s_star - p) * (2 * Λ) + (2 * a₂) ^ (s_star - p))
private lemma moser_posPart_ae_le {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V} {R k a₁ a₂ p α
    volBd : ℝ} (hα0 : 0 ≤ α) (hvol : 0 ≤ volBd) (hαV : ∀ x, V x < 0 → -α ≤ V x) (hvolV : volume.real
    {x | V x < 0} ≤ volBd) {g : RN N → ℝ → ℝ} (hg1 : SatisfiesG1 N V g R k) (hg2 : SatisfiesG2 N g
    a₁ a₂ p) {u : WeightedD12 N V hV} (hu : IsWeakSol V g u) :
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
    let c := moserConsts N a₁ a₂ p α volBd; let L := ‖WeightedD12.toL2StarL u‖
    ∀ᵐ x : RN N, max (u.val x) 0 ≤ (c.1 * L ^ (p - 2) + c.2.1 * L ^ (p - 1) + c.2.2) ^ (1 /
      (TauCeti.sobolevConjugate N 2 - p)) * (1 + L) := by
  have hN := hV.dim_ge; let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  have ha₂ : 0 ≤ a₂ := hg2.2.1; rcases hg2 with ⟨ha₁, _, hp2, hp_lt, hg2_ae⟩
  have hg2' : SatisfiesG2 N g a₁ a₂ p := ⟨ha₁, ha₂, hp2, hp_lt, hg2_ae⟩
  set s_star : ℝ := TauCeti.sobolevConjugate N 2
  have hs_pos : 0 < s_star := zero_lt_two.trans (two_lt_sobolevConjugate_two hN)
  set τ' : ℝ := s_star / (s_star + 2 - p); set σ₀ : ℝ := (s_star + 2 - p) / 2
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_pos : 0 < σ₀ := zero_lt_one.trans hσ₀
  have h2σ1 : 2 * (σ₀ - 1) = s_star - p := by dsimp [σ₀]; ring
  set v : WeightedD12 N V hV := u.posPartAbove ha₂; set L : ℝ := ‖WeightedD12.toL2StarL u‖
  have hL_nn : 0 ≤ L := norm_nonneg _
  set A₃ : ℝ := 2 * a₁ * L ^ (p - 2) + α * volBd ^ ((p - 2) / s_star)
  set A₄ : ℝ := moserKa2 a₁ a₂ p * L ^ (p - 1) + (moserKa2 a₁ a₂ p + α * a₂ * (1 + volBd))
  have hA₃_nn : 0 ≤ A₃ := by dsimp [A₃]; positivity
  have hA₄_nn : 0 ≤ A₄ := by have hk := moserKa2_nonneg p ha₁ ha₂; dsimp [A₄]; positivity
  set K : ℝ := 2 * ((bestSobolevConst N)⁻¹ * (A₃ + A₄) + 1); have hK_ge1 : 1 ≤ K := by
    have hnn := mul_nonneg (inv_nonneg.mpr (bestSobolevConst_nonneg N)) (add_nonneg hA₃_nn hA₄_nn)
    dsimp [K]; linarith
  let P_seq : ℕ → ℝ := fun j ↦ σ₀ ^ (∑ i ∈ Finset.range j, ((i : ℝ) + 1) * (1 / σ₀) ^ (i + 1)) * K ^
    ((1 / 2 : ℝ) * ∑ i ∈ Finset.range j, (1 / σ₀) ^ (i + 1))
  have hP_ge1 : ∀ j, 1 ≤ P_seq j := fun j ↦ one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hσ₀.le (Finset.sum_nonneg fun _ _ ↦ by positivity))
    (Real.one_le_rpow hK_ge1
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)))
  have hind : ∀ j : ℕ, eLpNorm v.val (ENNReal.ofReal (s_star * σ₀ ^ j)) volume ≤ ENNReal.ofReal
    (P_seq j * (1 + L)) := by
    intro j; induction j with
    | zero =>
      rw [show P_seq 0 = 1 by simp [P_seq], one_mul, pow_zero, mul_one, ← d12Exp_def]
      refine (eLpNorm_mono_ae (g := u.val) v.memLp_val.aestronglyMeasurable ?_).trans ?_
      · filter_upwards [u.val_posPartAbove_ae ha₂] with x hx
        rw [hx, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
        exact (max_le_max (sub_le_self _ ha₂) le_rfl).trans (max_le (le_abs_self _) (abs_nonneg _))
      · rw [show eLpNorm u.val (d12Exp N) volume = ENNReal.ofReal L by
          rw [show L = ‖WeightedD12.toL2StarL u‖ from rfl, ofReal_norm, WeightedD12.toL2StarL_apply,
            Lp.eNorm_def]
          exact congrArg (fun ν ↦ eLpNorm _ _ ν) (restrict_top_eq N).symm]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    | succ j ih =>
      set β : ℝ := σ₀ ^ (j + 1); have hβ_pos : 0 < β := pow_pos hσ₀_pos _; have hβ_ge : σ₀ ≤ β := by
        dsimp [β]; simpa using pow_le_pow_right₀ hσ₀.le (Nat.succ_le_succ (Nat.zero_le j))
      have hstep : eLpNorm v.val (ENNReal.ofReal (s_star * β)) volume ^ (2 * β) ≤ ENNReal.ofReal (β
        ^ 2 * (bestSobolevConst N)⁻¹ * (A₃ + A₄)) * (eLpNorm v.val (ENNReal.ofReal (2 * β * τ'))
        volume ^ (2 * β) + eLpNorm v.val (ENNReal.ofReal (2 * β * τ')) volume ^ (2 * β - 1)) :=
        moser_one_step hα0 hvol hαV hvolV hg1 hg2' hu hβ_ge
      rw [show 2 * β * τ' = s_star * σ₀ ^ j by
        dsimp [β, σ₀, τ']; rw [pow_succ]; field_simp [show s_star + 2 - p ≠ 0 by linarith]] at hstep
      set B_j : ℝ := P_seq j * (1 + L)
      have hB_j_ge1 : 1 ≤ B_j := one_le_mul_of_one_le_of_one_le (hP_ge1 j) (by linarith)
      have hB_j_pos : 0 < B_j := zero_lt_one.trans_le hB_j_ge1
      have hpow_sum : eLpNorm v.val (ENNReal.ofReal (s_star * σ₀ ^ j)) volume ^ (2 * β) + eLpNorm
        v.val (ENNReal.ofReal (s_star * σ₀ ^ j)) volume ^ (2 * β - 1) ≤ ENNReal.ofReal (2 * B_j ^ (2
        * β)) := by
        have h1 := (ENNReal.rpow_le_rpow ih (by positivity)).trans_eq (ENNReal.ofReal_rpow_of_pos
          hB_j_pos (p := 2 * β))
        have h2 := ((ENNReal.rpow_le_rpow ih (by linarith : 0 ≤ 2 * β - 1)).trans_eq
          (ENNReal.ofReal_rpow_of_pos hB_j_pos)).trans (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_exponent_le hB_j_ge1 (z := 2 * β) (by linarith)))
        exact (add_le_add h1 h2).trans_eq
          (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul])
      have hprod_le : eLpNorm v.val (ENNReal.ofReal (s_star * β)) volume ^ (2 * β) ≤ ENNReal.ofReal
        (β ^ 2 * K * B_j ^ (2 * β)) := by
        refine (hstep.trans (mul_le_mul_of_nonneg_left hpow_sum bot_le)).trans ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr
          (bestSobolevConst_nonneg N))) (add_nonneg hA₃_nn hA₄_nn))]
        have hK_le : 2 * ((bestSobolevConst N)⁻¹ * (A₃ + A₄)) ≤ K := by dsimp [K]; linarith
        exact ENNReal.ofReal_le_ofReal (by
          calc β ^ 2 * (bestSobolevConst N)⁻¹ * (A₃ + A₄) * (2 * B_j ^ (2 * β))
              = β ^ 2 * (2 * ((bestSobolevConst N)⁻¹ * (A₃ + A₄))) * B_j ^ (2 * β) := by ring
            _ ≤ β ^ 2 * K * B_j ^ (2 * β) := by gcongr)
      have hrpow_inv := ENNReal.rpow_le_rpow hprod_le (by positivity : 0 ≤ 1 / (2 * β))
      have hprod_pos : 0 < β ^ 2 * K * B_j ^ (2 * β) := mul_pos (mul_pos (sq_pos_of_pos hβ_pos)
        (zero_lt_one.trans_le hK_ge1)) (Real.rpow_pos_of_pos hB_j_pos _)
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (by positivity), ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_pos hprod_pos] at hrpow_inv
      refine hrpow_inv.trans_eq (congrArg ENNReal.ofReal ?_)
      have hβ_rpow : (β ^ 2) ^ (1 / (2 * β)) = σ₀ ^ (((j : ℝ) + 1) * (1 / σ₀) ^ (j + 1)) := by
        rw [← Real.rpow_natCast β 2, ← Real.rpow_mul hβ_pos.le, Nat.cast_ofNat,
          show (2 : ℝ) * (1 / (2 * β)) = 1 / β by field_simp [hβ_pos.ne']]
        dsimp [β]; rw [← Real.rpow_natCast σ₀ (j + 1), ← Real.rpow_mul hσ₀_pos.le,
          Real.rpow_natCast σ₀ (j + 1), Nat.cast_add, Nat.cast_one, one_div_pow]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (sq_nonneg β) (zero_lt_one.trans_le hK_ge1).le, hβ_rpow,
        ← Real.rpow_mul hB_j_pos.le, mul_one_div_cancel (by positivity), Real.rpow_one]
      dsimp [P_seq, B_j, β]; rw [Finset.sum_range_succ, Finset.sum_range_succ,
        mul_add (1 / 2 : ℝ), Real.rpow_add hσ₀_pos, Real.rpow_add (zero_lt_one.trans_le hK_ge1),
        one_div_pow, show (1 / 2 : ℝ) * (1 / σ₀ ^ (j + 1)) = 1 / (2 * σ₀ ^ (j + 1)) by ring]; ring
  set P_inf : ℝ := σ₀ ^ (σ₀ / (σ₀ - 1) ^ 2) * K ^ (1 / (2 * (σ₀ - 1)))
  have hv_ae_bd := ae_abs_le_of_eLpNorm_geom (B := P_inf * (1 + L)) hs_pos hσ₀ (by positivity) fun j
    ↦ by
      obtain ⟨hs1, hs2⟩ := moser_sum_bounds hσ₀ j
      exact (hind j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hσ₀.le hs2)
          (Real.rpow_le_rpow_of_exponent_le hK_ge1 hs1) (by positivity) (by positivity))
        (by positivity)))
  set c := moserConsts N a₁ a₂ p α volBd
  set M : ℝ := (c.1 * L ^ (p - 2) + c.2.1 * L ^ (p - 1) + c.2.2) ^ (1 / (s_star - p)) * (1 + L)
  have hB_le_M : P_inf * (1 + L) + a₂ ≤ M := by
    set Λ : ℝ := σ₀ ^ (2 * σ₀ / (σ₀ - 1)); have hΛ_pos : 0 < Λ := Real.rpow_pos_of_pos hσ₀_pos _
    set γ : ℝ := s_star - p; have hγ_pos : 0 < γ := sub_pos.mpr hp_lt
    have hP_eq : P_inf = (Λ * K) ^ (1 / γ) := by
      have hΛ_pow : σ₀ ^ (σ₀ / (σ₀ - 1) ^ 2) = Λ ^ (1 / γ) := by
        dsimp [Λ]; rw [← Real.rpow_mul hσ₀_pos.le, ← h2σ1]; congr 1
        field_simp [(sub_pos.mpr hσ₀).ne']
      dsimp [P_inf]; rw [hΛ_pow, h2σ1, ← Real.mul_rpow hΛ_pos.le (zero_lt_one.trans_le hK_ge1).le]
    have ha₂_le : a₂ ≤ (a₂ ^ γ) ^ (1 / γ) * (1 + L) := by
      rw [← Real.rpow_mul ha₂, mul_one_div_cancel hγ_pos.ne', Real.rpow_one]
      exact le_mul_of_one_le_right ha₂ (by linarith)
    let S : ℝ := Λ * K + a₂ ^ γ
    have hsum_rpow : (Λ * K) ^ (1 / γ) + (a₂ ^ γ) ^ (1 / γ) ≤ (2 ^ γ * (Λ * K) + (2 * a₂) ^ γ) ^ (1
      / γ) := by
      have h1 : (Λ * K) ^ (1 / γ) ≤ S ^ (1 / γ) := Real.rpow_le_rpow (mul_pos hΛ_pos
        (zero_lt_one.trans_le hK_ge1)).le (le_add_of_nonneg_right (Real.rpow_nonneg ha₂ γ))
        (by positivity)
      have h2 : (a₂ ^ γ) ^ (1 / γ) ≤ S ^ (1 / γ) := Real.rpow_le_rpow (Real.rpow_nonneg ha₂ γ)
        (le_add_of_nonneg_left (mul_pos hΛ_pos (zero_lt_one.trans_le hK_ge1)).le) (by positivity)
      calc (Λ * K) ^ (1 / γ) + (a₂ ^ γ) ^ (1 / γ) ≤ 2 * S ^ (1 / γ) := by linarith
        _ = (2 ^ γ * S) ^ (1 / γ) := by
            rw [Real.mul_rpow (by positivity) (by dsimp [S]; positivity),
              ← Real.rpow_mul zero_le_two, mul_one_div_cancel hγ_pos.ne', Real.rpow_one]
        _ = (2 ^ γ * (Λ * K) + (2 * a₂) ^ γ) ^ (1 / γ) := by
            congr 1; dsimp [S]; rw [Real.mul_rpow zero_le_two ha₂]; ring
    calc P_inf * (1 + L) + a₂
        ≤ ((Λ * K) ^ (1 / γ) + (a₂ ^ γ) ^ (1 / γ)) * (1 + L) := by rw [← hP_eq]; linarith
      _ ≤ (2 ^ γ * (Λ * K) + (2 * a₂) ^ γ) ^ (1 / γ) * (1 + L) :=
          mul_le_mul_of_nonneg_right hsum_rpow (by positivity)
      _ = M := by
          rw [show 2 ^ γ * (Λ * K) + (2 * a₂) ^ γ = c.1 * L ^ (p - 2) + c.2.1 * L ^ (p - 1) + c.2.2
            by dsimp only [c, moserConsts, s_star, σ₀, Λ, K, A₃, A₄, γ]; ring]
  change ∀ᵐ x : RN N, max (u.val x) 0 ≤ M
  filter_upwards [u.val_posPartAbove_ae ha₂, hv_ae_bd] with x hvx hbd
  have hv_le : v.val x ≤ P_inf * (1 + L) := (le_abs_self _).trans hbd
  have hup : max (u.val x) 0 ≤ v.val x + a₂ := by
    rw [hvx]; rcases le_or_gt (u.val x) a₂ with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), zero_add]; exact max_le h ha₂
    · rw [max_eq_left (sub_pos.mpr h).le, sub_add_cancel]; exact (max_eq_left (ha₂.trans h.le)).le
  exact hup.trans (by linarith)
/-- **Lemma 3.1 & Remark 3.2**: uniform Moser `L^∞(ℝ^N)`
constants `C₁, C₂, C₃ ≥ 0` (`a₂ = 0 → C₂ = 0`) independent of `R`, `V`, `g`, and `u`. -/
theorem exists_moser_linfty_constants {N : ℕ} (hN : 3 ≤ N) {a₁ a₂ p α volBd k : ℝ} (ha₁ : 0 < a₁)
    (ha₂ : 0 ≤ a₂) (_hp2 : 2 < p) (hp_lt : p < TauCeti.sobolevConjugate N 2) (hα : 0 ≤ α) (hvol : 0
    ≤ volBd) (_hk : 1 < k) : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∃ C₃ ≥ 0, (a₂ = 0 → C₂ = 0) ∧ ∀ {R : ℝ} (_ : 0 < R)
    {V : RN N → ℝ} (hV : IsAdmissiblePot N V) (_ : ∀ x, V x < 0 → -α ≤ V x) (_ : volume.real {x | V
    x < 0} ≤ volBd) {g : RN N → ℝ → ℝ} (_ : SatisfiesG1 N V g R k) (_ : SatisfiesG2 N g a₁ a₂ p) {u
    : WeightedD12 N V hV} (_ : IsWeakSol V g u),
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩; let L := ‖WeightedD12.toL2StarL u‖
    let M := (C₁ * L ^ (p - 2) + C₂ * L ^ (p - 1) + C₃) ^
      (1 / (TauCeti.sobolevConjugate N 2 - p)) * (1 + L); MemLp u.val ⊤ volume ∧ (∀ᵐ x : RN N,
      |u.val x| ≤ M) ∧ eLpNorm u.val ⊤ volume ≤ ENNReal.ofReal M := by
  have hs_pos : 0 < TauCeti.sobolevConjugate N 2 := zero_lt_two.trans (two_lt_sobolevConjugate_two
    hN)
  have hσ₀ : 1 < (TauCeti.sobolevConjugate N 2 + 2 - p) / 2 := by linarith
  have hΛ_nn : 0 ≤ ((TauCeti.sobolevConjugate N 2 + 2 - p) / 2) ^ (2 * ((TauCeti.sobolevConjugate N
    2 + 2 - p) / 2) / ((TauCeti.sobolevConjugate N 2 + 2 - p) / 2 - 1)) := Real.rpow_nonneg
    (zero_lt_one.trans hσ₀).le _
  have hbsc : 0 ≤ (bestSobolevConst N)⁻¹ := inv_nonneg.mpr (bestSobolevConst_nonneg N)
  have hk_nn := moserKa2_nonneg p ha₁ ha₂; let c := moserConsts N a₁ a₂ p α volBd
  refine ⟨c.1, by dsimp [c, moserConsts]; positivity, c.2.1, by dsimp [c, moserConsts]; positivity,
    c.2.2, by dsimp [c, moserConsts]; positivity,
    fun ha₂0 ↦ by simp only [c, moserConsts, moserKa2, ha₂0, ↓reduceIte, mul_zero], ?_⟩
  intro R _ V hV hαV hvolV g hg1 hg2 u hu; let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
  have hpos := moser_posPart_ae_le hα hvol hαV hvolV hg1 hg2 hu
  have hg1_neg : SatisfiesG1 N V (fun x s ↦ -g x (-s)) R k := ⟨hg1.1, hg1.2.1,
    hg1.2.2.mono fun _ hx hRx s ↦ by rw [abs_neg]; simpa [abs_neg] using hx hRx (-s)⟩
  have hg2_neg : SatisfiesG2 N (fun x s ↦ -g x (-s)) a₁ a₂ p := ⟨hg2.1, hg2.2.1, hg2.2.2.1,
    hg2.2.2.2.1, hg2.2.2.2.2.mono fun _ hx s ↦ by rw [abs_neg]; simpa [abs_neg] using hx (-s)⟩
  have hneg := moser_posPart_ae_le hα hvol hαV hvolV hg1_neg hg2_neg hu.neg
  set L := ‖WeightedD12.toL2StarL u‖
  set M := (c.1 * L ^ (p - 2) + c.2.1 * L ^ (p - 1) + c.2.2) ^ (1 / (TauCeti.sobolevConjugate N 2 -
    p)) * (1 + L)
  have habs : ∀ᵐ x : RN N, |u.val x| ≤ M := by
    filter_upwards [hpos, hneg, WeightedD12.val_neg_ae u] with x hp hn hnx
    dsimp only at hp hn; rw [map_neg, norm_neg, hnx] at hn
    exact abs_le.mpr ⟨by linarith [le_max_left (-u.val x) 0], (le_max_left (u.val x) 0).trans hp⟩
  refine ⟨memLp_top_of_bound u.memLp_val.aestronglyMeasurable M (habs.mono fun _ hx ↦
    Real.norm_eq_abs _ ▸ hx), habs, ?_⟩
  rw [eLpNorm_exponent_top u.memLp_val.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (habs.mono fun _ hx ↦ Real.norm_eq_abs _ ▸ hx)
/-- **Lemma 3.1**: under `(V_1)` and `(g_1)`--`(g_2)`, every weak solution
`u ∈ WeightedD12 N V hV` belongs to `L^∞(ℝ^N)` with uniform `L^{2^*}`-to-`L^∞` bound. -/
theorem weakSol_memLp_top_and_bound {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V) (hV1 :
    SatisfiesV1 N V) {a₁ a₂ p k : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (hp2 : 2 < p) (hp_lt : p <
    TauCeti.sobolevConjugate N 2) (hk : 1 < k) : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∃ C₃ ≥ 0, (a₂ = 0 → C₂ = 0) ∧ ∀
    {R : ℝ} {g : RN N → ℝ → ℝ} (_ : SatisfiesG1 N V g R k) (_ : SatisfiesG2 N g a₁ a₂ p) {u :
    WeightedD12 N V hV} (_ : IsWeakSol V g u),
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩; let L := ‖WeightedD12.toL2StarL u‖
    let M := (C₁ * L ^ (p - 2) + C₂ * L ^ (p - 1) + C₃) ^
      (1 / (TauCeti.sobolevConjugate N 2 - p)) * (1 + L); MemLp u.val ⊤ volume ∧ (∀ᵐ x : RN N,
      |u.val x| ≤ M) ∧ eLpNorm u.val ⊤ volume ≤ ENNReal.ofReal M := by
  obtain ⟨α, hα0, hαV, _, _, _⟩ := hV1.exists_alpha hV.dim_ge
  obtain ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, ha₂0, hbd⟩ := exists_moser_linfty_constants hV.dim_ge ha₁ ha₂
    hp2 hp_lt hα0 (measureReal_nonneg (μ := volume) (s := negPotSet V)) hk
  exact ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, ha₂0, fun {R g} hg1 hg2 {u} hu ↦
    hbd hg1.1 hV hαV (by rw [negPotSet_def]) hg1 hg2 hu⟩

end Papers.arxiv_2212_13300

end
