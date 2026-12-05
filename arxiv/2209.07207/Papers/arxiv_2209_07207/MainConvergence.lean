module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Dugandžija, A. Michelangeli, I.
   Vojnović, "Generalised solutions to linear and non-linear Schr\"{o}dinger-type equations with
   point defect: Colombeau and non-Colombeau regimes", arXiv:2209.07207,
   https://arxiv.org/abs/2209.07207, DOI: https://doi.org/10.1016/j.exmath.2023.125533. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07207.HartreeEvolution
public import Papers.arxiv_2209_07207.ResolventConvergence

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Linear and Nonlinear `L^∞([0, T], L²(ℝ³))` Convergence, Theorem 2.3, and Remark 4.1

Formalization of Section 4, Theorem 2.3, and
Remark 4.1 for `arXiv:2209.07207` (`v1`) under standard Lean
axioms:

* Abstract nonlinear Trotter–Kato–Duhamel convergence:
  `tendsto_sSup_mildHartreeSolution_of_tendsto_resolvent` (handling both fixed and converging
  initial data `a_net → a` in `L²(ℝ³)`).
* Linear Schrödinger propagator convergence (`main.tex`, lines 851–861) and Remark 4.1
  (`rem_no_unif_operator_norm`, `main.tex`, lines 864–867).
* **Theorem 2.3**: `thm_main1_part_i`, `thm_main1_part_ii`, and `thm_main1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_07207

open Filter MeasureTheory Metric Set Topology TauCeti.ProjValMeasure
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace LinearPMap NNReal Real

/-! ### Section 1: Abstract Nonlinear Trotter–Kato–Duhamel Convergence on `[0, T]` -/

private theorem tendsto_sSup_Icc_zero_of_eventually_lt {α : Type*} {l : Filter α}
    {a b : ℝ} (hab : a ≤ b) {φ : α → ℝ → ℝ} (hnn : ∀ i t, t ∈ Set.Icc a b → 0 ≤ φ i t)
    (hunif : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Set.Icc a b, φ i t < ε) :
    Tendsto (fun i ↦ sSup (φ i '' Set.Icc a b)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hunif (ε / 2) (half_pos hε)] with i hi
  have hbdd : BddAbove (φ i '' Set.Icc a b) := by
    refine ⟨ε / 2, ?_⟩; rintro _ ⟨t, ht, rfl⟩; exact (hi t ht).le
  have h0 : 0 ≤ sSup (φ i '' Set.Icc a b) :=
    (hnn i a (Set.left_mem_Icc.mpr hab)).trans
      (le_csSup hbdd ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)
  have hle : sSup (φ i '' Set.Icc a b) ≤ ε / 2 := by
    refine csSup_le ((Set.nonempty_Icc.mpr hab).image (φ i)) ?_
    rintro _ ⟨t, ht, rfl⟩; exact (hi t ht).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith

private theorem tendsto_short_step_mildHartree {α : Type*} {l : Filter α}
    {H_net : α → L2R3 →ₗ.[ℂ] L2R3} {H₀ : L2R3 →ₗ.[ℂ] L2R3}
    (hH : ∀ i, IsSelfAdjoint (H_net i)) (hH₀ : IsSelfAdjoint H₀)
    (hres : ∀ x : L2R3, Tendsto (fun i ↦ (H_net i).resolvent (-Complex.I) x) l
      (𝓝 (H₀.resolvent (-Complex.I) x)))
    {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    {a_net : α → L2R3} {a : L2R3} (ha : Tendsto a_net l (𝓝 a))
    {u_net : α → ℝ → L2R3} {u : ℝ → L2R3}
    (hu_net : ∀ᶠ i in l, IsMildHartreeSolution (H_net i) (hH i) w (a_net i) (u_net i))
    (hu : IsMildHartreeSolution H₀ hH₀ w a u)
    {t₀ δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : 3 * (eLpNorm w ∞ MeasureTheory.volume).toReal * (‖a‖ + 1) ^ 2 * δ ≤ 1 / 2)
    (ht₀ : Tendsto (fun i ↦ u_net i t₀) l (𝓝 (u t₀))) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ h ∈ Set.Icc 0 δ, ‖u_net i (t₀ + h) - u (t₀ + h)‖ < ε := by
  intro ε hε
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  set L : ℝ := 3 * Winf * (‖a‖ + 1) ^ 2
  have hL_nn : 0 ≤ L := by positivity
  have hev_a : ∀ᶠ i in l, ‖a_net i‖ ≤ ‖a‖ + 1 := by
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp ha).eventually
      (gt_mem_nhds one_pos)] with i hi
    linarith [norm_sub_norm_le (a_net i) a]
  have hev_P1 : ∀ᶠ i in l, ‖u_net i t₀ - u t₀‖ < ε / 8 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp ht₀).eventually (gt_mem_nhds (by positivity))
  have hev_P2 : ∀ᶠ i in l, ∀ h ∈ Set.Icc 0 δ,
      ‖schrodingerPropagator (H_net i) (hH i) h (u t₀) -
        schrodingerPropagator H₀ hH₀ h (u t₀)‖ < ε / 8 := by
    filter_upwards [LinearPMap.tendsto_uniform_pvmUnitaryGroup_of_tendsto_resolvent hH hH₀ hres
      (isCompact_Icc (a := -δ) (b := 0)) (isCompact_singleton (x := u t₀)) (ε / 8)
      (by positivity)] with i hi h hh
    exact hi (-h) ⟨neg_le_neg hh.2, neg_nonpos.mpr hh.1⟩ (u t₀) rfl
  let f_u (s : ℝ) : L2R3 := hartreeNonlinearity w (u (t₀ + s))
  have hf_cont : Continuous f_u :=
    (continuous_hartreeNonlinearity w).comp (hu.1.comp (continuous_const.add continuous_id))
  have hR_sup := LinearPMap.tendsto_sSup_duhamel_pvmUnitaryGroup_of_tendsto_resolvent hH hH₀ hres
    hδ hf_cont.continuousOn
  have hev_R : ∀ᶠ i in l, ∀ h ∈ Set.Icc 0 δ,
      ‖(∫ s in (0 : ℝ)..h, schrodingerPropagator (H_net i) (hH i) (h - s) (f_u s)) -
        ∫ s in (0 : ℝ)..h, schrodingerPropagator H₀ hH₀ (h - s) (f_u s)‖ < ε / 8 := by
    have hlt := (tendsto_iff_norm_sub_tendsto_zero.mp hR_sup).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 16))
    filter_upwards [hlt] with i hi
    rw [sub_zero] at hi
    have hbdd : BddAbove ((fun t : ℝ ↦
        ‖(∫ s in (0 : ℝ)..t, schrodingerPropagator (H_net i) (hH i) (t - s) (f_u s)) -
          ∫ s in (0 : ℝ)..t, schrodingerPropagator H₀ hH₀ (t - s) (f_u s)‖) '' Set.Icc 0 δ) := by
      refine ⟨2 * (Winf * ‖a‖ ^ 3) * δ, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have hb1 : ‖∫ s in (0 : ℝ)..t,
          schrodingerPropagator (H_net i) (hH i) (t - s) (f_u s)‖ ≤ (Winf * ‖a‖ ^ 3) * δ := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
          (f := fun s ↦ schrodingerPropagator (H_net i) (hH i) (t - s) (f_u s))
          (C := Winf * ‖a‖ ^ 3) fun s _ ↦ by
            rw [norm_schrodingerPropagator_apply]
            exact (norm_hartreeNonlinearity_le hw (u (t₀ + s))).trans_eq (by rw [hu.norm_eq])
        rw [sub_zero, abs_of_nonneg ht.1] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
      have hb2 : ‖∫ s in (0 : ℝ)..t,
          schrodingerPropagator H₀ hH₀ (t - s) (f_u s)‖ ≤ (Winf * ‖a‖ ^ 3) * δ := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
          (f := fun s ↦ schrodingerPropagator H₀ hH₀ (t - s) (f_u s))
          (C := Winf * ‖a‖ ^ 3) fun s _ ↦ by
            rw [norm_schrodingerPropagator_apply]
            exact (norm_hartreeNonlinearity_le hw (u (t₀ + s))).trans_eq (by rw [hu.norm_eq])
        rw [sub_zero, abs_of_nonneg ht.1] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
      linarith [_root_.norm_sub_le
        (∫ s in (0 : ℝ)..t, schrodingerPropagator (H_net i) (hH i) (t - s) (f_u s))
        (∫ s in (0 : ℝ)..t, schrodingerPropagator H₀ hH₀ (t - s) (f_u s))]
    intro h hh
    have hle := le_csSup hbdd ⟨h, hh, rfl⟩
    have hsup_lt : sSup ((fun t : ℝ ↦
        ‖(∫ s in (0 : ℝ)..t, schrodingerPropagator (H_net i) (hH i) (t - s) (f_u s)) -
          ∫ s in (0 : ℝ)..t, schrodingerPropagator H₀ hH₀ (t - s) (f_u s)‖) '' Set.Icc 0 δ) <
        ε / 16 := (le_abs_self _).trans_lt (Real.norm_eq_abs _ ▸ hi)
    linarith
  filter_upwards [hu_net, hev_a, hev_P1, hev_P2, hev_R] with i hui hai hP1 hP2 hR
  let d_i (r : ℝ) : ℝ := ‖u_net i (t₀ + r) - u (t₀ + r)‖
  have hd_cont : Continuous d_i :=
    (((hui.1.comp (continuous_const.add continuous_id)).sub
      (hu.1.comp (continuous_const.add continuous_id))).norm)
  have hd_bdd : BddAbove (d_i '' Set.Icc 0 δ) :=
    (isCompact_Icc.image hd_cont).bddAbove
  set M_i : ℝ := sSup (d_i '' Set.Icc 0 δ)
  have hM_nn : 0 ≤ M_i :=
    (norm_nonneg _).trans (le_csSup hd_bdd ⟨0, Set.left_mem_Icc.mpr hδ, rfl⟩)
  have hpt_bd : ∀ h ∈ Set.Icc 0 δ, d_i h ≤ 3 * ε / 8 + (1 / 2) * M_i := by
    intro h hh
    dsimp only [d_i]
    rw [hui.apply_add t₀ h, hu.apply_add t₀ h]
    set Ui := fun s : ℝ ↦ schrodingerPropagator (H_net i) (hH i) s
    set U0 := fun s : ℝ ↦ schrodingerPropagator H₀ hH₀ s
    have hc_i1 : Continuous (fun s : ℝ ↦ Ui (h - s) (hartreeNonlinearity w (u_net i (t₀ + s)))) :=
      ((H_net i).realSpectralPVM (hH i)).continuous_pvmUnitaryGroup_uncurry.comp
        (((continuous_const.sub continuous_id).neg).prodMk
          ((continuous_hartreeNonlinearity w).comp
            (hui.1.comp (continuous_const.add continuous_id))))
    have hc_i2 : Continuous (fun s : ℝ ↦ Ui (h - s) (f_u s)) :=
      ((H_net i).realSpectralPVM (hH i)).continuous_pvmUnitaryGroup_uncurry.comp
        (((continuous_const.sub continuous_id).neg).prodMk hf_cont)
    set Q_int := (∫ s in (0 : ℝ)..h, Ui (h - s) (hartreeNonlinearity w (u_net i (t₀ + s)))) -
      ∫ s in (0 : ℝ)..h, Ui (h - s) (f_u s)
    set R_int := (∫ s in (0 : ℝ)..h, Ui (h - s) (f_u s)) -
      ∫ s in (0 : ℝ)..h, U0 (h - s) (f_u s)
    have hsplit : (Ui h (u_net i t₀) -
          Complex.I • ∫ s in (0 : ℝ)..h,
            Ui (h - s) (hartreeNonlinearity w (u_net i (t₀ + s)))) -
        (U0 h (u t₀) - Complex.I • ∫ s in (0 : ℝ)..h, U0 (h - s) (f_u s)) =
        Ui h (u_net i t₀ - u t₀) + (Ui h (u t₀) - U0 h (u t₀)) -
          Complex.I • Q_int - Complex.I • R_int := by
      rw [map_sub (Ui h)]
      dsimp only [Q_int, R_int]
      rw [smul_sub, smul_sub]
      abel
    rw [hsplit]
    have hQ_le : ‖Complex.I • Q_int‖ ≤ (1 / 2) * M_i := by
      rw [norm_smul, Complex.norm_I, one_mul]
      dsimp only [Q_int]
      rw [← intervalIntegral.integral_sub (hc_i1.intervalIntegrable 0 h)
        (hc_i2.intervalIntegrable 0 h)]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
        (f := fun s ↦ Ui (h - s) (hartreeNonlinearity w (u_net i (t₀ + s))) - Ui (h - s) (f_u s))
        (C := L * M_i) fun s hs ↦ by
          rw [Set.uIoc_of_le hh.1] at hs
          have hs_mem : s ∈ Set.Icc 0 δ := ⟨hs.1.le, hs.2.trans hh.2⟩
          dsimp only [Ui]
          rw [← map_sub, norm_schrodingerPropagator_apply]
          have hm_le : max ‖u_net i (t₀ + s)‖ ‖u (t₀ + s)‖ ≤ ‖a‖ + 1 := by
            rw [hui.norm_eq, hu.norm_eq]
            exact max_le hai (by linarith)
          calc ‖hartreeNonlinearity w (u_net i (t₀ + s)) - f_u s‖
              ≤ 3 * Winf * max ‖u_net i (t₀ + s)‖ ‖u (t₀ + s)‖ ^ 2 * d_i s :=
                norm_hartreeNonlinearity_sub_le hw _ _
            _ ≤ L * d_i s :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg (u_net i (t₀ + s)))) hm_le 2)
                    (by positivity))
                  (norm_nonneg _)
            _ ≤ L * M_i := mul_le_mul_of_nonneg_left (le_csSup hd_bdd ⟨s, hs_mem, rfl⟩) hL_nn
      rw [sub_zero, abs_of_nonneg hh.1] at h1
      calc ‖∫ s in (0 : ℝ)..h,
            (Ui (h - s) (hartreeNonlinearity w (u_net i (t₀ + s))) - Ui (h - s) (f_u s))‖
          ≤ L * M_i * h := h1
        _ ≤ L * M_i * δ := mul_le_mul_of_nonneg_left hh.2 (mul_nonneg hL_nn hM_nn)
        _ = (L * δ) * M_i := by ring
        _ ≤ (1 / 2) * M_i := mul_le_mul_of_nonneg_right hstep hM_nn
    have hP1_i : ‖Ui h (u_net i t₀ - u t₀)‖ < ε / 8 := by
      dsimp only [Ui]; rw [norm_schrodingerPropagator_apply]; exact hP1
    have hP2_i : ‖Ui h (u t₀) - U0 h (u t₀)‖ < ε / 8 := hP2 h hh
    have hR_i : ‖Complex.I • R_int‖ < ε / 8 := by
      rw [norm_smul, Complex.norm_I, one_mul]; exact hR h hh
    have htri1 := _root_.norm_sub_le
      (Ui h (u_net i t₀ - u t₀) + (Ui h (u t₀) - U0 h (u t₀)) - Complex.I • Q_int)
      (Complex.I • R_int)
    have htri2 := _root_.norm_sub_le
      (Ui h (u_net i t₀ - u t₀) + (Ui h (u t₀) - U0 h (u t₀)))
      (Complex.I • Q_int)
    have htri3 := norm_add_le (Ui h (u_net i t₀ - u t₀)) (Ui h (u t₀) - U0 h (u t₀))
    linarith
  have hM_le : M_i ≤ 3 * ε / 8 + (1 / 2) * M_i := by
    refine csSup_le ((Set.nonempty_Icc.mpr hδ).image d_i) ?_
    rintro _ ⟨h, hh, rfl⟩
    exact hpt_bd h hh
  have hM_lt : M_i < ε := by linarith
  intro h hh
  exact (le_csSup hd_bdd ⟨h, hh, rfl⟩).trans_lt hM_lt

/-- **Unified Nonlinear Trotter–Kato–Duhamel Convergence Theorem**:
if self-adjoint operators `H_net i` converge to `H₀` in strong resolvent sense at `-i`, `w ∈ L^∞`,
and initial data `a_net i → a` in `L²(ℝ³)`, then the corresponding mild Hartree solutions converge
uniformly in `L^∞([0, T], L²(ℝ³))` for every `T ≥ 0`. -/
theorem tendsto_sSup_mildHartreeSolution_of_tendsto_resolvent {α : Type*} {l : Filter α}
    {H_net : α → L2R3 →ₗ.[ℂ] L2R3} {H₀ : L2R3 →ₗ.[ℂ] L2R3}
    (hH : ∀ i, IsSelfAdjoint (H_net i)) (hH₀ : IsSelfAdjoint H₀)
    (hres : ∀ x : L2R3, Tendsto (fun i ↦ (H_net i).resolvent (-Complex.I) x) l
      (𝓝 (H₀.resolvent (-Complex.I) x)))
    {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    {a_net : α → L2R3} {a : L2R3} (ha : Tendsto a_net l (𝓝 a))
    {u_net : α → ℝ → L2R3} {u : ℝ → L2R3}
    (hu_net : ∀ᶠ i in l, IsMildHartreeSolution (H_net i) (hH i) w (a_net i) (u_net i))
    (hu : IsMildHartreeSolution H₀ hH₀ w a u)
    {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun i ↦ sSup ((fun t : ℝ ↦ ‖u_net i t - u t‖) '' Set.Icc 0 T)) l (𝓝 0) := by
  set L : ℝ := 3 * (eLpNorm w ∞ MeasureTheory.volume).toReal * (‖a‖ + 1) ^ 2
  have hL_nn : 0 ≤ L := by positivity
  set τ : ℝ := (2 * (L + 1))⁻¹
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hLτ : L * τ ≤ 1 / 2 := by
    dsimp only [τ]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hind : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Set.Icc 0 ((k : ℝ) * τ),
      ‖u_net i t - u t‖ < ε := by
    intro k
    induction k with
    | zero =>
      intro ε hε
      filter_upwards [hu_net,
        (tendsto_iff_norm_sub_tendsto_zero.mp ha).eventually (gt_mem_nhds hε)] with i hui hai t ht
      rw [Nat.cast_zero, zero_mul] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      rwa [hui.apply_zero, hu.apply_zero]
    | succ k ih =>
      have ht_k : Tendsto (fun i ↦ u_net i ((k : ℝ) * τ)) l (𝓝 (u ((k : ℝ) * τ))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [ih ε hε] with i hi
        rw [dist_eq_norm]
        exact hi ((k : ℝ) * τ) ⟨by positivity, le_rfl⟩
      intro ε hε
      filter_upwards [ih ε hε, tendsto_short_step_mildHartree hH hH₀ hres hw ha hu_net hu
        hτ_pos.le hLτ ht_k ε hε] with i hi1 hi2 t ht
      by_cases hle : t ≤ (k : ℝ) * τ
      · exact hi1 t ⟨ht.1, hle⟩
      · push Not at hle
        have hmem : t - (k : ℝ) * τ ∈ Set.Icc 0 τ := by
          refine ⟨by linarith, ?_⟩
          have h1 : t ≤ ((k : ℝ) + 1) * τ := by simpa [Nat.cast_add, Nat.cast_one] using ht.2
          linarith
        simpa only [add_sub_cancel] using hi2 (t - (k : ℝ) * τ) hmem
  set N : ℕ := ⌈T / τ⌉₊
  have hTN : T ≤ (N : ℝ) * τ :=
    (div_le_iff₀ hτ_pos).mp (Nat.le_ceil (T / τ))
  refine tendsto_sSup_Icc_zero_of_eventually_lt hT (fun _ _ _ ↦ norm_nonneg _) fun ε hε ↦ ?_
  filter_upwards [hind N ε hε] with i hi t ht
  exact hi t ⟨ht.1, ht.2.trans hTN⟩

/-! ### Section 2: Linear Case (`main.tex`, lines 851–861) and Remark 4.1 (`main.tex`, 864–867) -/

private theorem strong_resolvent_neg_I_part_i {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) {η : ℝ → ℝ} (hη : IsScalingDistortion η)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 3)
    (hnonres : σ = 2 → ∀ φ : L2R3, birmanSchwingerOp V hV 0 le_rfl φ = -φ → φ = 0)
    (hV_nn : 2 < σ → ¬ (V =ᵐ[MeasureTheory.volume] 0) → 0 ≤ᵐ[MeasureTheory.volume] V) :
    ∀ x : L2R3, Tendsto (fun ε : ℝ ↦
      (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolvent (-Complex.I) x)
      (𝓝[>] 0) (𝓝 (freeNegLaplacian.resolvent (-Complex.I) x)) := by
  rcases le_or_gt σ 2 with hσ2 | hσ2
  · intro x
    have hnorm := (tendsto_norm_resolvent_scaledSchrodingerOp_of_le_two hV hV_int hη hσ0 hσ2
      hnonres).2 (by simp : (-Complex.I).im ≠ 0)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ε ↦ ?_) (by simpa using hnorm.mul_const ‖x‖)
    exact ((scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε).resolvent (-Complex.I) -
      freeNegLaplacian.resolvent (-Complex.I)).le_opNorm x
  · have hnn : 0 ≤ᵐ[MeasureTheory.volume] V := by
      by_cases hV0 : V =ᵐ[MeasureTheory.volume] 0
      · exact hV0.mono fun _ hx ↦ hx.ge
      · exact hV_nn hσ2 hV0
    exact (tendsto_resolvent_scaledSchrodingerOp_of_le_three_nonneg hV hV_int hnn hη hσ3).2
      (by simp : (-Complex.I).im ≠ 0)

/-- **Linear Case (i) of Theorem 2.3** (`main.tex`, lines 851–856): uniform convergence of the
linear unitary Schrödinger propagator `e^{-i t H_ε} a → e^{i t \Delta} a` on `[0, T]`. -/
theorem tendsto_sSup_linearPropagator_part_i {T : ℝ} (hT : 0 ≤ T) {V : R3 → ℝ}
    (hV : MemRealRollnik V) (hV_int : Integrable V MeasureTheory.volume)
    {η : ℝ → ℝ} (hη : IsScalingDistortion η) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 3)
    (hnonres : σ = 2 → ∀ φ : L2R3, birmanSchwingerOp V hV 0 le_rfl φ = -φ → φ = 0)
    (hV_nn : 2 < σ → ¬ (V =ᵐ[MeasureTheory.volume] 0) → 0 ≤ᵐ[MeasureTheory.volume] V)
    (a : L2R3) :
    Tendsto (fun ε : ℝ ↦ sSup ((fun t : ℝ ↦
      ‖schrodingerPropagator (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε)
          (isSelfAdjoint_scaledSchrodingerOpTotal η σ hV.memRollnikPlusLInfty ε) t a -
        schrodingerPropagator freeNegLaplacian isSelfAdjoint_freeNegLaplacian t a‖) '' Set.Icc 0 T))
      (𝓝[>] 0) (𝓝 0) :=
  LinearPMap.tendsto_sSup_Icc_pvmUnitaryGroup_neg_sub_of_tendsto_resolvent
    (isSelfAdjoint_scaledSchrodingerOpTotal η σ hV.memRollnikPlusLInfty)
    isSelfAdjoint_freeNegLaplacian
    (strong_resolvent_neg_I_part_i hV hV_int hη hσ0 hσ3 hnonres hV_nn) hT a

private theorem tendsto_apply_of_tendsto_opNorm_zero {F : ℝ → L2R3 →L[ℂ] L2R3} {G : L2R3 →L[ℂ] L2R3}
    (h : Tendsto (fun ε : ℝ ↦ ‖F ε - G‖) (𝓝[>] 0) (𝓝 0)) (x : L2R3) :
    Tendsto (fun ε : ℝ ↦ F ε x) (𝓝[>] 0) (𝓝 (G x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ε ↦ ?_) (by simpa using h.mul_const ‖x‖)
  simpa only [sub_apply] using (F ε - G).le_opNorm x

/-- **Linear Case (ii) of Theorem 2.3** (`main.tex`, lines 857–861): uniform convergence of the
linear unitary Schrödinger propagator `e^{-i t H_ε} a → e^{-i t (-\Delta_\alpha)} a` on `[0, T]`
in the `σ = 2` zero-energy resonant regime. -/
theorem tendsto_sSup_linearPropagator_part_ii {T : ℝ} (hT : 0 ≤ T) {V : R3 → ℝ}
    (hV : MemRealRollnik V)
    (hV_w : Integrable (fun x : R3 ↦ (1 + ‖x‖) * V x) MeasureTheory.volume)
    {η : ℝ → ℝ} (hη : IsScalingDistortion η) {φ : L2R3}
    (hres : HasSimpleZeroEnergyResonance V hV φ)
    (hnorm : ⟪φ, potSignCLM V hV.aestronglyMeasurable φ⟫_ℂ = -1) (a : L2R3) :
    let α := resonanceScatteringParam η V φ
    Tendsto (fun ε : ℝ ↦ sSup ((fun t : ℝ ↦
      ‖schrodingerPropagator (scaledSchrodingerOpTotal η 2 V hV.memRollnikPlusLInfty ε)
          (isSelfAdjoint_scaledSchrodingerOpTotal η 2 hV.memRollnikPlusLInfty ε) t a -
        schrodingerPropagator (pointInteractionOp α)
          (isSelfAdjoint_pointInteractionOp α) t a‖) '' Set.Icc 0 T))
      (𝓝[>] 0) (𝓝 0) := by
  intro α
  exact LinearPMap.tendsto_sSup_Icc_pvmUnitaryGroup_neg_sub_of_tendsto_resolvent
    (isSelfAdjoint_scaledSchrodingerOpTotal η 2 hV.memRollnikPlusLInfty)
    (isSelfAdjoint_pointInteractionOp α)
    (tendsto_apply_of_tendsto_opNorm_zero
      ((tendsto_norm_resolvent_scaledSchrodingerOp_resonance hV hV_w hη hres hnorm).2
        (by simp : (-Complex.I).im ≠ 0)))
    hT a

private theorem rem_no_unif_resolvent_bound (n : ℕ) :
    let U := (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).symm
    let c_pt : R3 := WithLp.toLp 2 (fun _ : Fin 3 ↦ ((n : ℝ) + 2 : ℝ))
    let ω₀ (ξ : R3) : ℝ := -TauCeti.laplacianSymbol ξ
    let ω (ξ : R3) : ℝ := ω₀ ξ + (Metric.ball c_pt 1).indicator (fun _ ↦ (1 : ℝ)) ξ
    let T : L2R3 →ₗ.[ℂ] L2R3 :=
      LinearPMap.unitaryConj U (MeasureTheory.mulRealLp MeasureTheory.volume ω)
    ‖T.resolvent (-Complex.I) - freeNegLaplacian.resolvent (-Complex.I)‖ ≤ ((n : ℝ) + 1)⁻¹ := by
  intro U c_pt ω₀ ω T
  have hm_ω₀ : Measurable ω₀ := by
    dsimp only [ω₀]; simp only [TauCeti.laplacianSymbol_apply]; fun_prop
  have hm_ω : Measurable ω := hm_ω₀.add (measurable_const.indicator measurableSet_ball)
  set M₀ : L2R3 →ₗ.[ℂ] L2R3 := MeasureTheory.mulRealLp MeasureTheory.volume ω₀
  set M : L2R3 →ₗ.[ℂ] L2R3 := MeasureTheory.mulRealLp MeasureTheory.volume ω
  have hM₀_sa : IsSelfAdjoint M₀ :=
    MeasureTheory.isSelfAdjoint_mulRealLp MeasureTheory.volume ω₀ hm_ω₀.aemeasurable
  have hM_sa : IsSelfAdjoint M :=
    MeasureTheory.isSelfAdjoint_mulRealLp MeasureTheory.volume ω hm_ω.aemeasurable
  have hT₀_eq : LinearPMap.unitaryConj U M₀ = freeNegLaplacian := freeNegLaplacian_def.symm
  have hc_norm : (n : ℝ) + 2 ≤ ‖c_pt‖ := by
    have hsq : ((n : ℝ) + 2) ^ 2 ≤ ‖c_pt‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∀ i : Fin 3, ‖c_pt i‖ ^ 2 = ((n : ℝ) + 2) ^ 2 := fun _ ↦ by
        change ‖((n : ℝ) + 2)‖ ^ 2 = ((n : ℝ) + 2) ^ 2
        rw [Real.norm_of_nonneg (by positivity)]
      simp_rw [h1]
      have hnn : 0 ≤ ((n : ℝ) + 2) ^ 2 := sq_nonneg _
      simp; linarith
    nlinarith [norm_nonneg c_pt]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
  have hr1 := LinearPMap.resolvent_unitaryConj U (A := M) hM_sa.neg_I_mem_resolventSet
  have hr0 := LinearPMap.resolvent_unitaryConj U (A := M₀) hM₀_sa.neg_I_mem_resolventSet
  rw [← hT₀_eq, sub_apply, hr1]
  change ‖U (M.resolvent (-Complex.I) (U.symm g)) -
    ((LinearPMap.unitaryConj U M₀).resolvent (-Complex.I)) g‖ ≤ _
  rw [hr0]
  change ‖U (M.resolvent (-Complex.I) (U.symm g)) - U (M₀.resolvent (-Complex.I) (U.symm g))‖ ≤ _
  rw [← map_sub, U.norm_map, ← U.symm.norm_map g]
  set h : L2R3 := U.symm g
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  have hto : (Lp.memLp (M.resolvent (-Complex.I) h - M₀.resolvent (-Complex.I) h)).toLp _ =
      M.resolvent (-Complex.I) h - M₀.resolvent (-Complex.I) h :=
    Lp.ext (Lp.memLp _).coeFn_toLp
  have hto_h : (Lp.memLp h).toLp _ = h := Lp.ext (Lp.memLp h).coeFn_toLp
  conv_lhs => rw [← hto]
  rw [mul_pow, MeasureTheory.MemLp.norm_toLp_sq]
  conv_rhs => rw [← hto_h]
  rw [MeasureTheory.MemLp.norm_toLp_sq, ← integral_const_mul]
  have hint_h : Integrable (fun ξ : R3 ↦ ‖(h : R3 → ℂ) ξ‖ ^ 2) MeasureTheory.volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      (Lp.memLp h).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine integral_mono_ae
    (by simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      (Lp.memLp (M.resolvent (-Complex.I) h - M₀.resolvent (-Complex.I) h))
        |>.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
    (hint_h.const_mul _) ?_
  filter_upwards [Lp.coeFn_sub (M.resolvent (-Complex.I) h) (M₀.resolvent (-Complex.I) h),
    MeasureTheory.resolvent_mulRealLp_apply_ae MeasureTheory.volume ω
      hm_ω.aemeasurable hM_sa.neg_I_mem_resolventSet h,
    MeasureTheory.resolvent_mulRealLp_apply_ae MeasureTheory.volume ω₀
      hm_ω₀.aemeasurable hM₀_sa.neg_I_mem_resolventSet h] with ξ hsub hn_ae h0_ae
  rw [hsub, Pi.sub_apply, hn_ae, h0_ae, ← sub_mul, norm_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
  by_cases hξ : ξ ∈ Metric.ball c_pt 1
  · have hξ_ge : (n : ℝ) + 1 ≤ ‖ξ‖ := by
      have hlt : ‖ξ - c_pt‖ < 1 := by rwa [mem_ball_iff_norm] at hξ
      have htri : ‖c_pt‖ ≤ ‖ξ - c_pt‖ + ‖ξ‖ := by
        simpa only [sub_add_cancel] using (norm_add_le (c_pt - ξ) ξ).trans_eq
          (by rw [norm_sub_rev, add_comm])
      linarith [hc_norm]
    have hω₀_ge : (n : ℝ) + 1 ≤ ω₀ ξ := by
      dsimp only [ω₀]; rw [TauCeti.laplacianSymbol_apply, neg_neg]
      have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
      have hξ1 : (1 : ℝ) ≤ ‖ξ‖ := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hξ_sq : ‖ξ‖ ≤ ‖ξ‖ ^ 2 := by nlinarith
      nlinarith
    set a : ℂ := -Complex.I - (ω ξ : ℂ)
    set b : ℂ := -Complex.I - (ω₀ ξ : ℂ)
    have ha1 : (1 : ℝ) ≤ ‖a‖ := by
      have him : a.im = -1 := by simp [a]
      have hab := Complex.abs_im_le_norm a; rwa [him, abs_neg, abs_one] at hab
    have hb_ge : (n : ℝ) + 1 ≤ ‖b‖ := by
      have hre : b.re = -ω₀ ξ := by simp [b]
      have hab := Complex.abs_re_le_norm b
      have hω_nn : 0 ≤ ω₀ ξ := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [hre, abs_neg, abs_of_nonneg hω_nn] at hab
      exact hω₀_ge.trans hab
    have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hba : b - a = 1 := by
      dsimp only [a, b, ω]; rw [Set.indicator_of_mem hξ]; push_cast; ring
    have hinv_diff : a⁻¹ - b⁻¹ = (a * b)⁻¹ := by
      rw [inv_sub_inv' ha_ne hb_ne, hba, mul_one, ← mul_inv]
    change ‖a⁻¹ - b⁻¹‖ ≤ ((n : ℝ) + 1)⁻¹
    rw [hinv_diff, norm_inv, norm_mul]
    exact inv_anti₀ (by positivity) (by nlinarith)
  · dsimp only [ω]; rw [Set.indicator_of_notMem hξ, add_zero, sub_self, norm_zero]; positivity

/-- **Remark 4.1 (`\label{rem:no-unif-operator}`, `main.tex`, lines 864–867; Reed & Simon Vol. I,
Problem VIII.29)** realized directly on `L²(ℝ³)` with limit operator `freeNegLaplacian`: there
exists a sequence of self-adjoint operators `T_n : L2R3 →ₗ.[ℂ] L2R3` converging in **operator-norm
resolvent sense** to `-\Delta` at `-i`, while for every `n : ℕ` there is a unit state `f_n ∈ L²(ℝ³)`
such that `‖e^{-i π T_n} f_n - e^{i π \Delta} f_n‖_{L²} = 2`. -/
theorem rem_no_unif_operator_norm :
    ∃ (T : ℕ → L2R3 →ₗ.[ℂ] L2R3) (hT : ∀ n, IsSelfAdjoint (T n)),
      Tendsto (fun n : ℕ ↦
        ‖(T n).resolvent (-Complex.I) - freeNegLaplacian.resolvent (-Complex.I)‖) atTop (𝓝 0) ∧
      ∀ n : ℕ, ∃ f : L2R3, ‖f‖ = 1 ∧
        ‖schrodingerPropagator (T n) (hT n) Real.pi f -
          schrodingerPropagator freeNegLaplacian isSelfAdjoint_freeNegLaplacian Real.pi f‖ = 2 := by
  set U := (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).symm
  let c_pt (n : ℕ) : R3 := WithLp.toLp 2 (fun _ : Fin 3 ↦ ((n : ℝ) + 2 : ℝ))
  let B_set (n : ℕ) : Set R3 := Metric.ball (c_pt n) 1
  let ω₀ (ξ : R3) : ℝ := -TauCeti.laplacianSymbol ξ
  have hm_ω₀ : Measurable ω₀ := by
    dsimp only [ω₀]; simp only [TauCeti.laplacianSymbol_apply]; fun_prop
  let ω (n : ℕ) (ξ : R3) : ℝ := ω₀ ξ + (B_set n).indicator (fun _ ↦ (1 : ℝ)) ξ
  have hm_ω (n : ℕ) : Measurable (ω n) :=
    hm_ω₀.add (measurable_const.indicator measurableSet_ball)
  let M₀ : L2R3 →ₗ.[ℂ] L2R3 := MeasureTheory.mulRealLp MeasureTheory.volume ω₀
  let M (n : ℕ) : L2R3 →ₗ.[ℂ] L2R3 := MeasureTheory.mulRealLp MeasureTheory.volume (ω n)
  have hM₀_sa : IsSelfAdjoint M₀ :=
    MeasureTheory.isSelfAdjoint_mulRealLp MeasureTheory.volume ω₀ hm_ω₀.aemeasurable
  have hM_sa (n : ℕ) : IsSelfAdjoint (M n) :=
    MeasureTheory.isSelfAdjoint_mulRealLp MeasureTheory.volume (ω n) (hm_ω n).aemeasurable
  let T (n : ℕ) : L2R3 →ₗ.[ℂ] L2R3 := LinearPMap.unitaryConj U (M n)
  have hT_sa (n : ℕ) : IsSelfAdjoint (T n) := LinearPMap.isSelfAdjoint_unitaryConj (hM_sa n)
  have hlim0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨T, hT_sa, squeeze_zero (fun _ ↦ norm_nonneg _) rem_no_unif_resolvent_bound hlim0,
    fun n ↦ ?_⟩
  let ind_n : L2R3 := indicatorConstLp 2 (s := B_set n) measurableSet_ball
    (measure_ball_lt_top (x := c_pt n) (r := 1)).ne (1 : ℂ)
  have hind_pos : 0 < ‖ind_n‖ := by
    dsimp only [ind_n]
    rw [norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
      norm_one, one_mul, Measure.real_def, EuclideanSpace.volume_ball_fin_three,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
    positivity
  let h_n : L2R3 := ((‖ind_n‖⁻¹ : ℝ) : ℂ) • ind_n
  have hhn_norm : ‖h_n‖ = 1 := by
    dsimp only [h_n]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hind_pos.le),
      inv_mul_cancel₀ hind_pos.ne']
  let f_n : L2R3 := U h_n
  have hfn_norm : ‖f_n‖ = 1 := (U.norm_map h_n).trans hhn_norm
  refine ⟨f_n, hfn_norm, ?_⟩
  have hpvm0 : M₀.realSpectralPVM hM₀_sa =
      MeasureTheory.mulRealLpPVM MeasureTheory.volume ω₀ hm_ω₀ :=
    (LinearPMap.eq_realSpectralPVM_of_integral_resolvent hM₀_sa (hz := by simp)
      (MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM MeasureTheory.volume ω₀
        hm_ω₀ (by simp)).symm).symm
  have hpvmn : (M n).realSpectralPVM (hM_sa n) =
      MeasureTheory.mulRealLpPVM MeasureTheory.volume (ω n) (hm_ω n) :=
    (LinearPMap.eq_realSpectralPVM_of_integral_resolvent (hM_sa n) (hz := by simp)
      (MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM MeasureTheory.volume (ω n)
        (hm_ω n) (by simp)).symm).symm
  have hprop_n : schrodingerPropagator (T n) (hT_sa n) Real.pi f_n =
      U (pvmUnitaryGroup ((M n).realSpectralPVM (hM_sa n)) (-Real.pi) h_n) := by
    rw [schrodingerPropagator_def]
    have h := LinearPMap.pvmUnitaryGroup_realSpectralPVM_unitaryConj U (hM_sa n) (-Real.pi) f_n
    rwa [U.symm_apply_apply] at h
  have hprop_0 : schrodingerPropagator freeNegLaplacian isSelfAdjoint_freeNegLaplacian Real.pi f_n =
      U (pvmUnitaryGroup (M₀.realSpectralPVM hM₀_sa) (-Real.pi) h_n) := by
    rw [schrodingerPropagator_def]
    have h := LinearPMap.pvmUnitaryGroup_realSpectralPVM_unitaryConj U hM₀_sa (-Real.pi) f_n
    have h' : (LinearPMap.unitaryConj U M₀).realSpectralPVM
        (LinearPMap.isSelfAdjoint_unitaryConj hM₀_sa) =
        freeNegLaplacian.realSpectralPVM isSelfAdjoint_freeNegLaplacian := by
      congr 1; exact freeNegLaplacian_def.symm
    rwa [h', U.symm_apply_apply] at h
  rw [hprop_n, hprop_0, ← map_sub, U.norm_map]
  set p₁ := (MeasureTheory.mulRealLpPVM MeasureTheory.volume (ω n) (hm_ω n)).integral
    (expISymbol (-Real.pi)) h_n
  set p₀ := (MeasureTheory.mulRealLpPVM MeasureTheory.volume ω₀ hm_ω₀).integral
    (expISymbol (-Real.pi)) h_n
  have hp_eq : pvmUnitaryGroup ((M n).realSpectralPVM (hM_sa n)) (-Real.pi) h_n -
      pvmUnitaryGroup (M₀.realSpectralPVM hM₀_sa) (-Real.pi) h_n = p₁ - p₀ := by
    rw [hpvmn, hpvm0, pvmUnitaryGroup_apply, pvmUnitaryGroup_apply]
  rw [hp_eq]
  have hae_diff : ((p₁ - p₀ : L2R3) : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      ((-2 : ℂ) • p₀ : L2R3) := by
    have hind_ae : (ind_n : R3 → ℂ) =ᵐ[MeasureTheory.volume]
        (B_set n).indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_sub p₁ p₀, Lp.coeFn_smul (-2 : ℂ) p₀,
      MeasureTheory.coeFn_mulRealLpPVM_integral MeasureTheory.volume (ω n) (hm_ω n)
        (expISymbol (-Real.pi)) h_n,
      MeasureTheory.coeFn_mulRealLpPVM_integral MeasureTheory.volume ω₀
        hm_ω₀ (expISymbol (-Real.pi)) h_n,
      Lp.coeFn_smul ((‖ind_n‖⁻¹ : ℝ) : ℂ) ind_n, hind_ae]
      with ξ hsub hsm2 h1 h0 hhn hind_ξ
    rw [hsub, Pi.sub_apply, hsm2, Pi.smul_apply, h1, h0, expISymbol_apply, expISymbol_apply]
    by_cases hξ : ξ ∈ B_set n
    · dsimp only [ω]
      simp only [Set.indicator_of_mem hξ, smul_eq_mul, Complex.ofReal_neg]
      have hexp : Complex.exp (Complex.I * -(Real.pi : ℂ) * ((ω₀ ξ + 1 : ℝ) : ℂ)) =
           -Complex.exp (Complex.I * -(Real.pi : ℂ) * (ω₀ ξ : ℂ)) := by
        have hsp : Complex.I * -(Real.pi : ℂ) * ((ω₀ ξ + 1 : ℝ) : ℂ) =
            Complex.I * -(Real.pi : ℂ) * (ω₀ ξ : ℂ) + -((Real.pi : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hsp, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
          mul_neg_one]
      rw [hexp]; ring
    · have h0_ξ : (h_n : R3 → ℂ) ξ = 0 := by
        rw [hhn, Pi.smul_apply, hind_ξ, Set.indicator_of_notMem hξ, smul_zero]
      simp [h0_ξ]
  have heq_lp : p₁ - p₀ = (-2 : ℂ) • p₀ := Lp.ext hae_diff
  have hp₀_eq : p₀ = pvmUnitaryGroup (M₀.realSpectralPVM hM₀_sa) (-Real.pi) h_n := by
    rw [hpvm0, pvmUnitaryGroup_apply]
  rw [heq_lp, hp₀_eq, norm_smul, norm_pvmUnitaryGroup_apply, hhn_norm]
  norm_num

/-! ### Section 3: Theorem 2.3 — Main Convergence Theorem -/

private theorem isMildHartreeSolution_congr_op {A B : L2R3 →ₗ.[ℂ] L2R3} (heq : A = B)
    {hA : IsSelfAdjoint A} {hB : IsSelfAdjoint B} {w : R3 → ℝ} {a : L2R3} {u : ℝ → L2R3}
    (hu : IsMildHartreeSolution A hA w a u) : IsMildHartreeSolution B hB w a u := by
  subst heq; exact hu

/-- **Theorem 2.3(i)**: in the Colombeau or
sub-Colombeau non-resonant regimes (`σ ∈ [0, 3]`, `-1` not an eigenvalue of `u(-\Delta)⁻¹v` when
`σ = 2`, and `0 ≤ᵐ V` when `σ ∈ (2, 3]` and `V` is not a.e. zero), the unique mild `L²`-solutions
`u_ε` to `i ∂_t u_ε = (-\Delta + V_ε) u_ε + (w * |u_ε|²) u_ε` with initial datum `a ∈ L²(ℝ³)`
converge in `L^∞([0, T], L²(ℝ³))` to the unique mild `L²`-solution `u` of the free Hartree
equation `i ∂_t u = -\Delta u + (w * |u|²) u`. -/
theorem thm_main1_part_i {T : ℝ} (hT : 0 < T) {w : R3 → ℝ} (hw : IsAdmissibleHartreePotential w)
    {V : R3 → ℝ} (hV : MemRealRollnik V) (hV_int : Integrable V MeasureTheory.volume)
    {η : ℝ → ℝ} (hη : IsScalingDistortion η) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 3)
    (hnonres : σ = 2 → ∀ φ : L2R3, birmanSchwingerOp V hV 0 le_rfl φ = -φ → φ = 0)
    (hV_nn : 2 < σ → ¬ (V =ᵐ[MeasureTheory.volume] 0) → 0 ≤ᵐ[MeasureTheory.volume] V)
    (a : L2R3) {u_eps : ℝ → ℝ → L2R3}
    (hu_eps : ∀ ε : ℝ, (hε : ε ∈ Set.Ioc 0 1) →
      IsMildHartreeSolution (scaledSchrodingerOp η σ V hV.memRollnikPlusLInfty ε hε.1)
        (isSelfAdjoint_scaledSchrodingerOp η σ hV.memRollnikPlusLInfty hε.1) w a (u_eps ε)) :
    ∃! u : ℝ → L2R3,
      IsMildHartreeSolution freeNegLaplacian isSelfAdjoint_freeNegLaplacian w a u ∧
      Tendsto (fun ε : ℝ ↦ sSup ((fun t : ℝ ↦ ‖u_eps ε t - u t‖) '' Set.Icc 0 T))
        (𝓝[>] 0) (𝓝 0) := by
  have hw_inf := ((isAdmissibleHartreePotential_iff w).mp hw).1
  obtain ⟨u, hu, huniq⟩ :=
    existsUnique_mildHartreeSolution freeNegLaplacian isSelfAdjoint_freeNegLaplacian hw_inf a
  have hev_mild : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      IsMildHartreeSolution (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε)
        (isSelfAdjoint_scaledSchrodingerOpTotal η σ hV.memRollnikPlusLInfty ε) w a (u_eps ε) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    exact isMildHartreeSolution_congr_op (scaledSchrodingerOpTotal_of_pos η σ V _ hε.1).symm
      (hu_eps ε hε)
  have hconv := tendsto_sSup_mildHartreeSolution_of_tendsto_resolvent
    (isSelfAdjoint_scaledSchrodingerOpTotal η σ hV.memRollnikPlusLInfty)
    isSelfAdjoint_freeNegLaplacian
    (strong_resolvent_neg_I_part_i hV hV_int hη hσ0 hσ3 hnonres hV_nn)
    hw_inf tendsto_const_nhds hev_mild hu hT.le
  exact ⟨u, ⟨hu, hconv⟩, fun u' hu' ↦ huniq u' hu'.1⟩

/-- **Theorem 2.3(ii)**: in the zero-energy
resonant regime (`σ = 2`, `(1 + ‖·‖) V ∈ L¹(ℝ³)`, `HasSimpleZeroEnergyResonance V hV φ` normalized
by `\int \mathrm{sign}(V) |\phi|² = -1`), the mild `L²`-solutions `u_ε` converge in
`L^∞([0, T], L²(ℝ³))` to the unique mild `L²`-solution `v` of the point-interaction Hartree
equation `i ∂_t v = -\Delta_\alpha v + (w * |v|²) v` with `\alpha = -\eta'(0) / |\int V\psi|²`. -/
theorem thm_main1_part_ii {T : ℝ} (hT : 0 < T) {w : R3 → ℝ} (hw : IsAdmissibleHartreePotential w)
    {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_w : Integrable (fun x : R3 ↦ (1 + ‖x‖) * V x) MeasureTheory.volume)
    {η : ℝ → ℝ} (hη : IsScalingDistortion η) {φ : L2R3}
    (hres : HasSimpleZeroEnergyResonance V hV φ)
    (hnorm : ⟪φ, potSignCLM V hV.aestronglyMeasurable φ⟫_ℂ = -1)
    (a : L2R3) {u_eps : ℝ → ℝ → L2R3}
    (hu_eps : ∀ ε : ℝ, (hε : ε ∈ Set.Ioc 0 1) →
      IsMildHartreeSolution (scaledSchrodingerOp η 2 V hV.memRollnikPlusLInfty ε hε.1)
        (isSelfAdjoint_scaledSchrodingerOp η 2 hV.memRollnikPlusLInfty hε.1) w a (u_eps ε)) :
    let α := resonanceScatteringParam η V φ
    ∃! v : ℝ → L2R3,
      IsMildHartreeSolution (pointInteractionOp α) (isSelfAdjoint_pointInteractionOp α) w a v ∧
      Tendsto (fun ε : ℝ ↦ sSup ((fun t : ℝ ↦ ‖u_eps ε t - v t‖) '' Set.Icc 0 T))
        (𝓝[>] 0) (𝓝 0) := by
  intro α
  have hw_inf := ((isAdmissibleHartreePotential_iff w).mp hw).1
  obtain ⟨v, hv, huniq⟩ := existsUnique_mildHartreeSolution (pointInteractionOp α)
    (isSelfAdjoint_pointInteractionOp α) hw_inf a
  have hev_mild : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      IsMildHartreeSolution (scaledSchrodingerOpTotal η 2 V hV.memRollnikPlusLInfty ε)
        (isSelfAdjoint_scaledSchrodingerOpTotal η 2 hV.memRollnikPlusLInfty ε) w a (u_eps ε) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    exact isMildHartreeSolution_congr_op (scaledSchrodingerOpTotal_of_pos η 2 V _ hε.1).symm
      (hu_eps ε hε)
  have hres_strong : ∀ x : L2R3, Tendsto (fun ε : ℝ ↦
      (scaledSchrodingerOpTotal η 2 V hV.memRollnikPlusLInfty ε).resolvent (-Complex.I) x)
      (𝓝[>] 0) (𝓝 ((pointInteractionOp α).resolvent (-Complex.I) x)) :=
    tendsto_apply_of_tendsto_opNorm_zero
      ((tendsto_norm_resolvent_scaledSchrodingerOp_resonance hV hV_w hη hres hnorm).2
        (by simp : (-Complex.I).im ≠ 0))
  have hconv := tendsto_sSup_mildHartreeSolution_of_tendsto_resolvent
    (isSelfAdjoint_scaledSchrodingerOpTotal η 2 hV.memRollnikPlusLInfty)
    (isSelfAdjoint_pointInteractionOp α) hres_strong hw_inf tendsto_const_nhds hev_mild hv hT.le
  exact ⟨v, ⟨hv, hconv⟩, fun v' hv' ↦ huniq v' hv'.1⟩

/-- **Canonical-solution specialization of Theorem 2.3**: direct convergence
of `mildHartreeSolution (scaledSchrodingerOpTotal ...)` in both regimes (i) and (ii). -/
theorem thm_main1 {T : ℝ} (hT : 0 < T) {w : R3 → ℝ} (hw : IsAdmissibleHartreePotential w)
    (a : L2R3) :
    have hw_inf := ((isAdmissibleHartreePotential_iff w).mp hw).1
    (∀ {V : R3 → ℝ} (hV : MemRealRollnik V), Integrable V MeasureTheory.volume →
      ∀ {η : ℝ → ℝ}, IsScalingDistortion η → ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ 3 →
        (σ = 2 → ∀ φ : L2R3, birmanSchwingerOp V hV 0 le_rfl φ = -φ → φ = 0) →
        (2 < σ → ¬ (V =ᵐ[MeasureTheory.volume] 0) → 0 ≤ᵐ[MeasureTheory.volume] V) →
        Tendsto (fun ε : ℝ ↦ sSup ((fun t : ℝ ↦
          ‖mildHartreeSolution (scaledSchrodingerOpTotal η σ V hV.memRollnikPlusLInfty ε)
              (isSelfAdjoint_scaledSchrodingerOpTotal η σ hV.memRollnikPlusLInfty ε) w hw_inf a t -
            mildHartreeSolution freeNegLaplacian isSelfAdjoint_freeNegLaplacian w hw_inf a t‖) ''
          Set.Icc 0 T)) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ {V : R3 → ℝ} (hV : MemRealRollnik V),
      Integrable (fun x : R3 ↦ (1 + ‖x‖) * V x) MeasureTheory.volume →
      ∀ {η : ℝ → ℝ}, IsScalingDistortion η → ∀ {φ : L2R3},
        HasSimpleZeroEnergyResonance V hV φ →
        ⟪φ, potSignCLM V hV.aestronglyMeasurable φ⟫_ℂ = -1 →
        let α := resonanceScatteringParam η V φ
        Tendsto (fun ε : ℝ ↦ sSup ((fun t : ℝ ↦
          ‖mildHartreeSolution (scaledSchrodingerOpTotal η 2 V hV.memRollnikPlusLInfty ε)
              (isSelfAdjoint_scaledSchrodingerOpTotal η 2 hV.memRollnikPlusLInfty ε) w hw_inf a t -
            mildHartreeSolution (pointInteractionOp α) (isSelfAdjoint_pointInteractionOp α)
              w hw_inf a t‖) '' Set.Icc 0 T)) (𝓝[>] 0) (𝓝 0)) := by
  have hw_inf := ((isAdmissibleHartreePotential_iff w).mp hw).1
  refine ⟨fun {V} hV hV_int {η} hη {σ} hσ0 hσ3 hnonres hV_nn ↦ ?_,
    fun {V} hV hV_w {η} hη {φ} hres hnorm ↦ ?_⟩
  · refine tendsto_sSup_mildHartreeSolution_of_tendsto_resolvent
      (isSelfAdjoint_scaledSchrodingerOpTotal η σ hV.memRollnikPlusLInfty)
      isSelfAdjoint_freeNegLaplacian
      (strong_resolvent_neg_I_part_i hV hV_int hη hσ0 hσ3 hnonres hV_nn)
      hw_inf tendsto_const_nhds
      (Eventually.of_forall fun ε ↦ isMildHartreeSolution_mildHartreeSolution _ _ hw_inf a)
      (isMildHartreeSolution_mildHartreeSolution _ _ hw_inf a) hT.le
  · intro α
    exact tendsto_sSup_mildHartreeSolution_of_tendsto_resolvent
      (isSelfAdjoint_scaledSchrodingerOpTotal η 2 hV.memRollnikPlusLInfty)
      (isSelfAdjoint_pointInteractionOp α)
      (tendsto_apply_of_tendsto_opNorm_zero
        ((tendsto_norm_resolvent_scaledSchrodingerOp_resonance hV hV_w hη hres hnorm).2
          (by simp : (-Complex.I).im ≠ 0)))
      hw_inf tendsto_const_nhds
      (Eventually.of_forall fun ε ↦ isMildHartreeSolution_mildHartreeSolution _ _ hw_inf a)
      (isMildHartreeSolution_mildHartreeSolution _ _ hw_inf a) hT.le

end Papers.arxiv_2209_07207
