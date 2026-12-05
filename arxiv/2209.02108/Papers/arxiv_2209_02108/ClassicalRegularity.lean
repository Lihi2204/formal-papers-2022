module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno S. V. Araújo, Reginaldo Demarque,
   Luiz Viana, "Regularity results for degenerate wave equations in a neighborhood of the
   boundary", arXiv:2209.02108, https://arxiv.org/abs/2209.02108. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02108.MultiplierIdentities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Classical Hidden Regularity and Classical Theorem 2.3

This module proves classical hidden regularity (`classical_boundaryDeriv_L2_le`, Proposition 2.2
for classical trajectories) and the classical boundary-layer energy estimate (`classical_thm2_3`,
Theorem 2.3 for classical trajectories) from Araújo, Demarque, and Viana (`arXiv:2209.02108`,
Section 2, lines 642-837), building on the multiplier identities in `MultiplierIdentities.lean`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02108

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

private lemma integrableOn_const_Ioo {a b : ℝ} (c : ℝ) :
    IntegrableOn (fun _ => c) (Set.Ioo a b) volume :=
  integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)

private lemma setIntegral_const_timeIoo {T : ℝ} (hT : 0 < T) (c : ℝ) :
    ∫ _t in timeIoo T, c = T * c := by
  change ∫ _t in Set.Ioo (0 : ℝ) T, c = T * c
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hT.le]

private lemma integrableOn_l2Unit_Ioo (g : L2Unit) {s : Set ℝ} (hs : s ⊆ unitIoo) :
    IntegrableOn g s volume :=
  IntegrableOn.mono_set ((Lp.memLp g).integrable one_le_two) hs

private lemma integrableOn_sq_l2Unit (g : L2Unit) {s : Set ℝ} (hs : s ⊆ unitIoo) :
    IntegrableOn (fun x => (g x) ^ 2) s volume :=
  IntegrableOn.mono_set (Lp.memLp g).integrable_sq hs

private lemma integral_sq_Ioo_sub (g : L2Unit) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (∫ x in Set.Ioo a 1, (g x) ^ 2) - (∫ x in Set.Ioo b 1, (g x) ^ 2) =
      ∫ x in Set.Ioo a b, (g x) ^ 2 := by
  have hi1 : IntervalIntegrable (fun x => (g x) ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (integrableOn_sq_l2Unit g (Set.Ioo_subset_Ioo ha0 hb1))
  have hi2 : IntervalIntegrable (fun x => (g x) ^ 2) volume b 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb1).mpr
      (integrableOn_sq_l2Unit g (Set.Ioo_subset_Ioo_left (ha0.trans hab)))
  have heq : ∀ {c d : ℝ}, c ≤ d → ∫ x in Set.Ioo c d, (g x) ^ 2 = ∫ x in c..d, (g x) ^ 2 :=
    fun hcd => by
      rw [intervalIntegral.integral_of_le hcd, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [heq (hab.trans hb1), heq hb1, heq hab]
  linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]

private lemma abs_integral_mul_cont_Ioo_le {a M : ℝ} (ha0 : 0 < a) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc a 1)) (hM : 0 ≤ M) (hbdd : ∀ x ∈ Set.Ioo a 1, |φ x| ≤ M)
    (f g : L2Unit) :
    |∫ x in Set.Ioo a 1, f x * (φ x * g x)| ≤ M * ‖f‖ * ‖g‖ :=
  abs_integral_mul_bdd_Ioo_le ha0
    ((hφ.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) hM
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; exact hbdd x hx) f g

private lemma classical_energy_quad_bounds {α T : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U) :
    let E₀ := (∫ s in timeIoo T, ‖f s‖) ^ 2 +
      (1 / 2) * (‖WithLp.snd (U 0)‖ ^ 2 + ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2)
    0 ≤ E₀ ∧
    (∀ t ∈ Set.Icc 0 T,
      ‖(WithLp.fst (U t)).toH1.wDeriv‖ ^ 2 + ‖WithLp.snd (U t)‖ ^ 2 ≤ 4 * E₀) ∧
    (∀ t ∈ Set.Icc 0 T, ‖WithLp.snd (U t)‖ * ‖(WithLp.fst (U t)).toH1.wDeriv‖ ≤ 2 * E₀) ∧
    (‖WithLp.snd (U 0)‖ * ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ≤ E₀) ∧
    ((∫ s in timeIoo T, ‖f s‖) * (‖U 0‖ + ∫ s in timeIoo T, ‖f s‖) ≤ 2 * E₀) := by
  dsimp only
  have hsq : ∀ t, ‖U t‖ ^ 2 = ‖(WithLp.fst (U t)).toH1.wDeriv‖ ^ 2 + ‖WithLp.snd (U t)‖ ^ 2 :=
    fun t => by rw [WithLp.prod_norm_sq_eq_of_L2, EnergyH1.norm_eq]
  have h0 := hsq 0
  have hUt : ∀ t ∈ Set.Icc 0 T,
      ‖(WithLp.fst (U t)).toH1.wDeriv‖ ^ 2 + ‖WithLp.snd (U t)‖ ^ 2 ≤
        4 * ((∫ s in timeIoo T, ‖f s‖) ^ 2 +
          (1 / 2) * (‖WithLp.snd (U 0)‖ ^ 2 + ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2)) :=
    fun t ht => by
      have h1 : ‖U t‖ ^ 2 ≤ (‖U 0‖ + ∫ s in timeIoo T, ‖f s‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (classical_energy_bound hα0 hα2 hT hf_cont hsol ht) 2
      rw [hsq] at h1
      nlinarith [sq_nonneg (‖U 0‖ - ∫ s in timeIoo T, ‖f s‖), sq_nonneg (∫ s in timeIoo T, ‖f s‖)]
  refine ⟨by positivity, hUt, fun t ht => ?_, ?_, ?_⟩
  · nlinarith [hUt t ht, sq_nonneg (‖WithLp.snd (U t)‖ - ‖(WithLp.fst (U t)).toH1.wDeriv‖)]
  · nlinarith [sq_nonneg (‖WithLp.snd (U 0)‖ - ‖(WithLp.fst (U 0)).toH1.wDeriv‖),
      sq_nonneg (∫ s in timeIoo T, ‖f s‖)]
  · nlinarith [sq_nonneg (‖U 0‖ - ∫ s in timeIoo T, ‖f s‖), sq_nonneg (∫ s in timeIoo T, ‖f s‖)]

private lemma abs_integral_time_f_le {α T M : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (hM : 0 ≤ M) {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit} {g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U)
    (hg_int : IntegrableOn g (timeIoo T) volume)
    (hg_le : ∀ t ∈ timeIoo T, |g t| ≤ M * ‖f t‖ * ‖(WithLp.fst (U t)).toH1.wDeriv‖) :
    |∫ t in timeIoo T, g t| ≤ 2 * M * ((∫ s in timeIoo T, ‖f s‖) ^ 2 +
      (1 / 2) * (‖WithLp.snd (U 0)‖ ^ 2 + ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2)) := by
  obtain ⟨_, _, _, _, hfU⟩ := classical_energy_quad_bounds hα0 hα2 hT hf_cont hsol
  have hle : ∫ t in timeIoo T, |g t| ≤
      ∫ t in timeIoo T, M * (‖U 0‖ + ∫ s in timeIoo T, ‖f s‖) * ‖f t‖ := by
    refine setIntegral_mono_on hg_int.norm
      (((hf_cont.norm.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self).const_mul _) measurableSet_Ioo fun t ht => ?_
    have hw_le : ‖(WithLp.fst (U t)).toH1.wDeriv‖ ≤ ‖U 0‖ + ∫ s in timeIoo T, ‖f s‖ := by
      refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans
        (classical_energy_bound hα0 hα2 hT hf_cont hsol (Set.Ioo_subset_Icc_self ht))
      rw [WithLp.prod_norm_sq_eq_of_L2, EnergyH1.norm_eq]
      nlinarith [sq_nonneg ‖WithLp.snd (U t)‖]
    calc |g t| ≤ M * ‖f t‖ * ‖(WithLp.fst (U t)).toH1.wDeriv‖ := hg_le t ht
      _ ≤ M * ‖f t‖ * (‖U 0‖ + ∫ s in timeIoo T, ‖f s‖) :=
          mul_le_mul_of_nonneg_left hw_le (mul_nonneg hM (norm_nonneg _))
      _ = M * (‖U 0‖ + ∫ s in timeIoo T, ‖f s‖) * ‖f t‖ := by ring
  rw [integral_const_mul] at hle
  calc |∫ t in timeIoo T, g t| ≤ ∫ t in timeIoo T, |g t| := abs_integral_le_integral_abs
    _ ≤ M * ((∫ s in timeIoo T, ‖f s‖) * (‖U 0‖ + ∫ s in timeIoo T, ‖f s‖)) := by linarith
    _ ≤ M * (2 * ((∫ s in timeIoo T, ‖f s‖) ^ 2 +
          (1 / 2) * (‖WithLp.snd (U 0)‖ ^ 2 + ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hfU hM
    _ = _ := by ring

/-- Classical hidden regularity (Proposition 2.2 for classical trajectories of
`arXiv:2209.02108`, lines 660-687): the boundary derivative at `x = 1` lies in `L^2(0, T)`
with a uniform bound depending only on `α` and `T`. -/
theorem classical_boundaryDeriv_L2_le {α T : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hT : 0 < T) :
    ∃ C > 0, ∀ {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit},
      ContinuousOn f (Set.Icc 0 T) →
      (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
        (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U) →
      ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2 ≤
        C * ((∫ t in timeIoo T, ‖f t‖) ^ 2 +
          (1 / 2) * (‖WithLp.snd (U 0)‖ ^ 2 + ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2)) := by
  refine ⟨16 * T + 10 * (2 : ℝ) ^ (α / 2), by positivity, fun {U f} hf_cont hsol => ?_⟩
  set E₀ := (∫ s in timeIoo T, ‖f s‖) ^ 2 +
    (1 / 2) * (‖WithLp.snd (U 0)‖ ^ 2 + ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2)
  obtain ⟨_, hUt, hvw_t, hvw_0, _⟩ := classical_energy_quad_bounds hα0 hα2 hT hf_cont hsol
  let η : ℝ → ℝ := fun x => if x ≤ 1 / 2 then 0 else 4 * (x - 1 / 2) ^ 2
  let η' : ℝ → ℝ := fun x => if x ≤ 1 / 2 then 0 else 8 * (x - 1 / 2)
  have hη0 : ∀ x ≤ (1 / 2 : ℝ), η x = 0 := fun x hx => ite_eq_left_iff.mpr fun h => (h hx).elim
  have hη1 : η 1 = 1 := by
    simp only [η, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]; norm_num
  have hη_deriv : ∀ x, HasDerivAt η (η' x) x := fun x => by
    rcases lt_trichotomy x (1 / 2 : ℝ) with hx | rfl | hx
    · have hev : η =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy; exact hη0 y hy.le
      rw [show η' x = 0 by simp only [η', hx.le, ↓reduceIte]]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · rw [show η' (1 / 2) = 0 by simp only [η', le_rfl, ↓reduceIte],
        hasDerivAt_iff_tendsto_slope_zero]
      have hbd : ∀ h : ℝ, ‖h⁻¹ • (η (1 / 2 + h) - η (1 / 2))‖ ≤ 4 * ‖h‖ := fun h => by
        rw [hη0 _ le_rfl, sub_zero, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs,
          Real.norm_eq_abs]
        by_cases hh : 1 / 2 + h ≤ 1 / 2
        · simp only [η, hh, ↓reduceIte, abs_zero, mul_zero]; positivity
        · have hh0 : 0 < h := by linarith
          simp only [η, hh, ↓reduceIte, add_sub_cancel_left]
          rw [abs_of_pos hh0, abs_of_pos (by positivity)]
          have : h⁻¹ * (4 * h ^ 2) = 4 * h := by field_simp
          linarith
      have ht0 : Tendsto (fun h : ℝ => 4 * ‖h‖) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
          ((continuous_norm : Continuous fun h : ℝ => ‖h‖).tendsto (0 : ℝ))
      exact squeeze_zero_norm hbd (ht0.mono_left nhdsWithin_le_nhds)
    · have hev : η =ᶠ[𝓝 x] fun y => 4 * (y - 1 / 2) ^ 2 := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        simp only [η, not_le.mpr hy, ↓reduceIte]
      rw [show η' x = 8 * (x - 1 / 2) by simp only [η', not_le.mpr hx, ↓reduceIte]]
      exact ((((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 2).const_mul 4).congr_of_eventuallyEq
        hev |>.congr_deriv (by dsimp only [id]; ring)
  have hη'_cont : ContinuousOn η' (Set.Icc (1 / 2 : ℝ) 1) :=
    ((continuousOn_const (c := (8 : ℝ))).mul
      (continuousOn_id.sub (continuousOn_const (c := (1 / 2 : ℝ))))).congr fun x hx => by
      dsimp only [η']; split_ifs with h
      · have : x = 1 / 2 := le_antisymm h hx.1; subst this; norm_num
      · rfl
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  have hid :=
    classical_multiplier_identity_2_9 hα0 hα2 ha0 ha1 hT hη0 hη_deriv hη'_cont hf_cont hsol
  have hU_cont : ContinuousOn U (Set.Icc 0 T) := hsol.continuousOn.mono fun _ h => h.1
  have hφ_cont : ContinuousOn (fun x : ℝ => 2 * x ^ (-(α / 2)) * η x) (Set.Icc (1 / 2 : ℝ) 1) :=
    (continuousOn_const.mul (continuousOn_rpow_Icc ha0)).mul
      (Set.uIcc_of_le ha1.le ▸ (ac_of_hasDerivAt_continuousOn ha1.le
        (fun x _ => hη_deriv x) hη'_cont).continuousOn)
  have hMφ0 : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (α / 2) := by positivity
  have hφ_bdd : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, |2 * x ^ (-(α / 2)) * η x| ≤ 2 * (2 : ℝ) ^ (α / 2) :=
    fun x hx => by
      have hη_le : 0 ≤ η x ∧ η x ≤ 1 := by
        simp only [η, not_le.mpr hx.1, ↓reduceIte]; constructor <;> nlinarith [hx.1, hx.2]
      rw [abs_of_nonneg (by have := Real.rpow_nonneg (lt_trans ha0 hx.1).le (-(α / 2)); nlinarith)]
      have hrp : x ^ (-(α / 2)) ≤ (2 : ℝ) ^ (α / 2) :=
        (Real.rpow_le_rpow_of_nonpos ha0 hx.1.le (by linarith)).trans_eq
          (by rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv])
      nlinarith [Real.rpow_pos_of_pos (lt_trans ha0 hx.1) (-(α / 2))]
  have hmul_le : ∀ g h : L2Unit, |∫ x in Set.Ioo (1 / 2 : ℝ) 1,
      2 * g x * (x ^ (-(α / 2)) * h x) * η x| ≤ 2 * (2 : ℝ) ^ (α / 2) * ‖g‖ * ‖h‖ := fun g h => by
    have h1 := abs_integral_mul_cont_Ioo_le ha0 hφ_cont hMφ0 hφ_bdd g h
    rwa [show (∫ x in Set.Ioo (1 / 2 : ℝ) 1, g x * (2 * x ^ (-(α / 2)) * η x * h x)) =
      ∫ x in Set.Ioo (1 / 2 : ℝ) 1, 2 * g x * (x ^ (-(α / 2)) * h x) * η x from
      setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring] at h1
  have hbd_T : ∫ x in Set.Ioo (1 / 2 : ℝ) 1, 2 * WithLp.snd (U T) x *
      (x ^ (-(α / 2)) * (WithLp.fst (U T)).toH1.wDeriv x) * η x ≤ 4 * (2 : ℝ) ^ (α / 2) * E₀ :=
    (le_of_abs_le (hmul_le (WithLp.snd (U T)) (WithLp.fst (U T)).toH1.wDeriv)).trans (by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (hvw_t T ⟨hT.le, le_rfl⟩) hMφ0).trans_eq
        (by ring))
  have hbd_0 : -(∫ x in Set.Ioo (1 / 2 : ℝ) 1, 2 * WithLp.snd (U 0) x *
      (x ^ (-(α / 2)) * (WithLp.fst (U 0)).toH1.wDeriv x) * η x) ≤ 2 * (2 : ℝ) ^ (α / 2) * E₀ := by
    have h1 := (abs_le.mp (hmul_le (WithLp.snd (U 0)) (WithLp.fst (U 0)).toH1.wDeriv)).1
    have h2 : 2 * (2 : ℝ) ^ (α / 2) * (‖WithLp.snd (U 0)‖ * ‖(WithLp.fst (U 0)).toH1.wDeriv‖) ≤
        2 * (2 : ℝ) ^ (α / 2) * E₀ := mul_le_mul_of_nonneg_left hvw_0 hMφ0
    linarith [mul_assoc (2 * (2 : ℝ) ^ (α / 2)) ‖WithLp.snd (U 0)‖ ‖(WithLp.fst (U 0)).toH1.wDeriv‖]
  have hbd_f : -(∫ t in timeIoo T, ∫ x in Set.Ioo (1 / 2 : ℝ) 1,
      2 * f t x * (x ^ (-(α / 2)) * (WithLp.fst (U t)).toH1.wDeriv x) * η x) ≤
      4 * (2 : ℝ) ^ (α / 2) * E₀ := by
    have hint_f : IntegrableOn (fun t => ∫ x in Set.Ioo (1 / 2 : ℝ) 1,
        2 * f t x * (x ^ (-(α / 2)) * (WithLp.fst (U t)).toH1.wDeriv x) * η x)
        (timeIoo T) volume :=
      (integrableOn_time_mulCont ha0 hφ_cont hf_cont
        (continuousOn_wDeriv_fst hU_cont)).congr_fun
        (fun _ _ => setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring) measurableSet_Ioo
    have h1 := (abs_le.mp (abs_integral_time_f_le hα0 hα2 hT hMφ0 hf_cont hsol hint_f
      fun t _ => hmul_le _ _)).1
    dsimp only [E₀] at *; linarith
  have hα_nn : 0 ≤ ∫ t in timeIoo T, ∫ x in Set.Ioo (1 / 2 : ℝ) 1,
      α * x ^ (-1 : ℝ) * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * η x :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ =>
      setIntegral_nonneg measurableSet_Ioo fun x hx => by
      have : 0 ≤ η x := by simp only [η, not_le.mpr hx.1, ↓reduceIte]; positivity
      have := Real.rpow_nonneg (lt_trans ha0 hx.1).le (-1 : ℝ); positivity
  have hlhs_le : (∫ t in timeIoo T, ∫ x in Set.Ioo (1 / 2 : ℝ) 1,
      ((WithLp.snd (U t) x) ^ 2 - ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) * η' x) +
      (∫ t in timeIoo T, ∫ x in Set.Ioo (1 / 2 : ℝ) 1,
        2 * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * η' x) ≤ 16 * T * E₀ := by
    obtain ⟨hint_v, hint_w⟩ := integrableOn_sq_mul_rho' ha0 hη'_cont hU_cont
    have hsum : (∫ t in timeIoo T, ∫ x in Set.Ioo (1 / 2 : ℝ) 1,
        ((WithLp.snd (U t) x) ^ 2 - ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) * η' x) +
        (∫ t in timeIoo T, ∫ x in Set.Ioo (1 / 2 : ℝ) 1,
          2 * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * η' x) =
        ∫ t in timeIoo T, ((∫ x in Set.Ioo (1 / 2 : ℝ) 1, (WithLp.snd (U t) x) ^ 2 * η' x) +
          ∫ x in Set.Ioo (1 / 2 : ℝ) 1, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * η' x) := by
      rw [integral_diff_mul_rho' ha0 hη'_cont hU_cont, integral_add hint_v hint_w]
      have h2w : ∫ t in timeIoo T, ∫ x in Set.Ioo (1 / 2 : ℝ) 1,
          2 * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * η' x =
          2 * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 / 2 : ℝ) 1,
            ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * η' x := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun _ _ => ?_
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring
      linarith
    rw [hsum, show 16 * T * E₀ = ∫ _t in timeIoo T, (16 * E₀ : ℝ) by
      rw [setIntegral_const_timeIoo hT]; ring]
    refine setIntegral_mono_on (hint_v.add hint_w) (integrableOn_const_Ioo _) measurableSet_Ioo
      fun t ht => ?_
    have hle4 : ∀ g : L2Unit, ∫ x in Set.Ioo (1 / 2 : ℝ) 1, (g x) ^ 2 * η' x ≤ 4 * ‖g‖ ^ 2 :=
      fun g => by
        have hint_g : IntegrableOn (fun x => (g x) ^ 2 * η' x) (Set.Ioo (1 / 2 : ℝ) 1) volume := by
          simpa [mul_comm] using integrableOn_mul_cont_Ioo hη'_cont (integrableOn_sq_l2Unit g hsub)
        calc ∫ x in Set.Ioo (1 / 2 : ℝ) 1, (g x) ^ 2 * η' x
            ≤ ∫ x in Set.Ioo (1 / 2 : ℝ) 1, 4 * (g x) ^ 2 :=
              setIntegral_mono_on hint_g ((integrableOn_sq_l2Unit g hsub).const_mul 4)
                measurableSet_Ioo fun x hx => by
                  have : η' x ≤ 4 := by simp only [η', not_le.mpr hx.1, ↓reduceIte]; linarith [hx.2]
                  nlinarith [sq_nonneg (g x)]
          _ = 4 * ∫ x in Set.Ioo (1 / 2 : ℝ) 1, (g x) ^ 2 := integral_const_mul _ _
          _ ≤ 4 * ‖g‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (integral_sq_Ioo_le_norm_sq g hsub) (by norm_num)
    dsimp only [E₀]
    linarith [hle4 (WithLp.snd (U t)), hle4 (WithLp.fst (U t)).toH1.wDeriv,
      hUt t (Set.Ioo_subset_Icc_self ht)]
  rw [hη1] at hid; simp only [mul_one] at hid; linarith

private lemma abs_fluxRep_sub_one_le {α x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (g : L2Unit) :
    |fluxRep α g x - fluxRep α g 1| ≤ Real.sqrt (1 - x) * ‖g‖ := by
  rcases eq_or_lt_of_le hx1 with rfl | hx1'
  · simp
  have hsub : Set.Ioo x 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left hx0.le
  have hdiff : fluxRep α g x - fluxRep α g 1 = ∫ s in Set.Ioo x 1, g s := by
    have hftc := (fluxRep_ac_on_pos (α := α) hx0.le hx1 g).integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hx1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub (deriv_fluxRep_ae α g)),
      integral_neg] at hftc
    linarith
  rw [hdiff]
  by_cases hg0 : ‖g‖ = 0
  · rw [hg0, mul_zero, show ∫ s in Set.Ioo x 1, g s = 0 by
      rw [norm_eq_zero.mp hg0, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_zero ℝ 2 (volume.restrict unitIoo)))]; simp, abs_zero]
  have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
  have hlen_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr (sub_pos.mpr hx1')
  set c := ‖g‖ / Real.sqrt (1 - x)
  have hc_pos : 0 < c := div_pos hg_pos hlen_pos
  have hle : ∫ s in Set.Ioo x 1, |g s| ≤ ∫ s in Set.Ioo x 1, (c / 2 + (g s) ^ 2 / (2 * c)) :=
    setIntegral_mono_on (integrableOn_l2Unit_Ioo g hsub).norm
      ((integrableOn_const_Ioo _).add ((integrableOn_sq_l2Unit g hsub).div_const _))
      measurableSet_Ioo fun s _ => by
        have h1 : |g s| * (2 * c) ≤ c ^ 2 + (g s) ^ 2 := by
          rw [← sq_abs (g s)]; nlinarith [sq_nonneg (c - |g s|)]
        rw [show c / 2 + (g s) ^ 2 / (2 * c) = (c ^ 2 + (g s) ^ 2) / (2 * c) by field_simp]
        exact (le_div_iff₀ (by positivity)).mpr h1
  rw [integral_add (integrableOn_const_Ioo _) ((integrableOn_sq_l2Unit g hsub).div_const _),
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hx1), integral_div] at hle
  refine (abs_integral_le_integral_abs.trans (hle.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (integral_sq_Ioo_le_norm_sq g hsub) (by positivity))))).trans_eq ?_
  have hsq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt (sub_nonneg.mpr hx1)
  dsimp only [c]; field_simp [hlen_pos.ne', hg_pos.ne']; nlinarith [hsq]

private lemma abs_integral_mul_rep_rho'_le {α ε₀ κ : ℝ} (hα0 : 0 < α)
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1) (hκ0 : 0 < κ) (hκ1 : κ ≤ ε₀)
    {ρ' : ℝ → ℝ} (hρ'_cont : ContinuousOn ρ' (Set.Icc (1 - κ) 1))
    (hρ'_le : ∀ x ∈ Set.Ioo (1 - κ) 1, |ρ' x| ≤ 2 / κ) (g : L2Unit) (u : WeightedH1 α) :
    |∫ x in Set.Ioo (1 - κ) 1, g x * u.rep x * ρ' x| ≤
      2 * (1 - ε₀) ^ (-(α / 2)) * ‖g‖ * ‖u.wDeriv‖ := by
  have ha0 : 0 < 1 - κ := by linarith
  have ha1 : 1 - κ < 1 := by linarith
  have hsub : Set.Ioo (1 - κ) 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  have hrep_cont : ContinuousOn u.rep (Set.Icc (1 - κ) 1) :=
    Set.uIcc_of_le ha1.le ▸ (rep_ac_on_pos ha0 ha1 u).continuousOn
  by_cases hg0 : ‖g‖ = 0
  · have hzero : ∫ x in Set.Ioo (1 - κ) 1, g x * u.rep x * ρ' x = 0 := by
      rw [norm_eq_zero.mp hg0, integral_congr_ae (show (fun x =>
          (0 : L2Unit) x * u.rep x * ρ' x) =ᵐ[volume.restrict (Set.Ioo (1 - κ) 1)] fun _ => 0 by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
          (Lp.coeFn_zero ℝ 2 (volume.restrict unitIoo))] with x hx
        rw [hx, Pi.zero_apply, zero_mul, zero_mul])]
      simp
    rw [hg0, mul_zero, zero_mul, hzero, abs_zero]
  by_cases hw0 : ‖u.wDeriv‖ = 0
  · have hzero : ∫ x in Set.Ioo (1 - κ) 1, g x * u.rep x * ρ' x = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ)) fun x hx => by
        have h1 := rep_sq_le_one_sub_div_rpow hα0 u (hsub hx)
        have h2 := integral_sq_Ioo_le_norm_sq u.wDeriv (Set.Ioo_subset_Ioo_left (hsub hx).1.le)
        rw [hw0, zero_pow two_ne_zero] at h2
        have hrep0 : u.rep x = 0 := sq_eq_zero_iff.mp (le_antisymm
          (h1.trans (mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (sub_nonneg.mpr hx.2.le) (Real.rpow_nonneg (hsub hx).1.le _)) h2))
          (sq_nonneg _))
        rw [hrep0, mul_zero, zero_mul]]
      simp
    rw [hw0, mul_zero, hzero, abs_zero]
  have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
  have hw_pos : 0 < ‖u.wDeriv‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
  have h1ε : 0 < 1 - ε₀ := by linarith
  set c := (1 - ε₀) ^ (-(α / 2)) * (‖u.wDeriv‖ / ‖g‖)
  have hc_pos : 0 < c := by positivity
  have hint_l : IntegrableOn (fun x => |g x * u.rep x * ρ' x|) (Set.Ioo (1 - κ) 1) volume :=
    ((integrableOn_mul_cont_Ioo (hrep_cont.mul hρ'_cont)
      (integrableOn_l2Unit_Ioo g hsub)).congr_fun (fun x _ => by dsimp only [Pi.mul_apply]; ring)
      measurableSet_Ioo).norm
  have hint_u : IntegrableOn (fun x => (u.rep x) ^ 2) (Set.Ioo (1 - κ) 1) volume :=
    ((hrep_cont.pow 2).integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hle : ∫ x in Set.Ioo (1 - κ) 1, |g x * u.rep x * ρ' x| ≤
      ∫ x in Set.Ioo (1 - κ) 1, ((c / 2) * (g x) ^ 2 + (2 / (c * κ ^ 2)) * (u.rep x) ^ 2) :=
    setIntegral_mono_on hint_l
      (((integrableOn_sq_l2Unit g hsub).const_mul _).add (hint_u.const_mul _))
      measurableSet_Ioo fun x hx => by
        have h1 : |g x * u.rep x * ρ' x| ≤ |g x| * ((2 / κ) * |u.rep x|) := by
          rw [abs_mul, abs_mul]
          calc |g x| * |u.rep x| * |ρ' x| ≤ |g x| * |u.rep x| * (2 / κ) :=
                mul_le_mul_of_nonneg_left (hρ'_le x hx) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = |g x| * ((2 / κ) * |u.rep x|) := by ring
        have h2sq : (2 / κ) ^ 2 = 4 / κ ^ 2 := by ring
        have h3 : 2 * c * (|g x| * ((2 / κ) * |u.rep x|)) ≤
            c ^ 2 * (g x) ^ 2 + (4 / κ ^ 2) * (u.rep x) ^ 2 := by
          rw [← sq_abs (g x), ← sq_abs (u.rep x)]
          nlinarith [sq_nonneg (c * |g x| - (2 / κ) * |u.rep x|), h2sq]
        refine h1.trans ?_
        rw [show (c / 2) * (g x) ^ 2 + (2 / (c * κ ^ 2)) * (u.rep x) ^ 2 =
          (c ^ 2 * (g x) ^ 2 + (4 / κ ^ 2) * (u.rep x) ^ 2) / (2 * c) by field_simp; ring]
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [integral_add ((integrableOn_sq_l2Unit g hsub).const_mul _) (hint_u.const_mul _),
    integral_const_mul, integral_const_mul] at hle
  have hrep_term : (2 / (c * κ ^ 2)) * ∫ x in Set.Ioo (1 - κ) 1, (u.rep x) ^ 2 ≤
      (1 / (c * (1 - ε₀) ^ α)) * ‖u.wDeriv‖ ^ 2 := by
    rw [show (2 / (c * κ ^ 2)) * ∫ x in Set.Ioo (1 - κ) 1, (u.rep x) ^ 2 =
      (2 / c) * ((1 / κ ^ 2) * ∫ x in Set.Ioo (1 - κ) 1, (u.rep x) ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_left (inv_eps_sq_integral_rep_sq_le hα0 hε₀0 hε₀1 hκ0 hκ1 u)
      (by positivity)).trans_eq (by field_simp)
  have hsum_eq : (c / 2) * ‖g‖ ^ 2 + (1 / (c * (1 - ε₀) ^ α)) * ‖u.wDeriv‖ ^ 2 =
      (3 / 2) * (1 - ε₀) ^ (-(α / 2)) * ‖g‖ * ‖u.wDeriv‖ := by
    have hrp : (1 - ε₀) ^ (-(α / 2)) * (1 - ε₀) ^ α = (1 - ε₀) ^ (α / 2) := by
      rw [← Real.rpow_add h1ε]; congr 1; ring
    have hrp2 : ((1 - ε₀) ^ (α / 2))⁻¹ = (1 - ε₀) ^ (-(α / 2)) := by rw [← Real.rpow_neg h1ε.le]
    dsimp only [c]
    have h1 : (1 - ε₀) ^ (-(α / 2)) * (‖u.wDeriv‖ / ‖g‖) / 2 * ‖g‖ ^ 2 =
        (1 / 2) * (1 - ε₀) ^ (-(α / 2)) * ‖g‖ * ‖u.wDeriv‖ := by field_simp [hg_pos.ne']
    have h2 : 1 / ((1 - ε₀) ^ (-(α / 2)) * (‖u.wDeriv‖ / ‖g‖) * (1 - ε₀) ^ α) * ‖u.wDeriv‖ ^ 2 =
        (1 - ε₀) ^ (-(α / 2)) * ‖g‖ * ‖u.wDeriv‖ := by
      rw [show (1 - ε₀) ^ (-(α / 2)) * (‖u.wDeriv‖ / ‖g‖) * (1 - ε₀) ^ α =
        ((1 - ε₀) ^ (-(α / 2)) * (1 - ε₀) ^ α) * (‖u.wDeriv‖ / ‖g‖) by ring, hrp]
      have hpos : (1 - ε₀) ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos h1ε _).ne'
      rw [← hrp2]; field_simp [hpos, hw_pos.ne', hg_pos.ne']
    linarith
  have hfin := abs_integral_le_integral_abs.trans (hle.trans (add_le_add
    (mul_le_mul_of_nonneg_left (integral_sq_Ioo_le_norm_sq g hsub) (by positivity)) hrep_term))
  rw [hsum_eq] at hfin
  have hprod : 0 ≤ (1 - ε₀) ^ (-(α / 2)) * ‖g‖ * ‖u.wDeriv‖ := by positivity
  linarith

private lemma continuousOn_val_fst {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U : ℝ → WaveState α hα0 hα2} (hU : ContinuousOn U (Set.Icc 0 T)) :
    ContinuousOn (fun t => (WithLp.fst (U t)).toH1.val) (Set.Icc 0 T) := by
  have h1 := (((WeightedH1.valL.comp EnergyH1.toWeightedH1CLE.toContinuousLinearMap).comp
    (WithLp.fstL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit)).continuous.comp_continuousOn hU)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.fstL_apply, EnergyH1.toWeightedH1CLE_apply, WeightedH1.valL_apply] using h1

private lemma integrableOn_time_Ioo_rpow_rep_sq {α a b T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (ha0 : 0 < a) (hb1 : b ≤ 1) {U : ℝ → WaveState α hα0 hα2}
    (hU_cont : ContinuousOn U (Set.Icc 0 T)) :
    IntegrableOn (fun t => ∫ x in Set.Ioo a b, x ^ α * ((WithLp.fst (U t)).toH1.rep x) ^ 2)
      (timeIoo T) volume := by
  have hval_c := continuousOn_val_fst hU_cont
  have hsub_ab : Set.Ioo a b ⊆ Set.Ioo a 1 := Set.Ioo_subset_Ioo_right hb1
  have hφ_m : AEStronglyMeasurable ((Set.Ioo a b).indicator (fun x : ℝ => x ^ α))
      (volume.restrict (Set.Ioo a 1)) :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (by rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub_ab]
          exact ((continuousOn_rpow_Icc ha0).mono
            (hsub_ab.trans Set.Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo)
  have hφ_ae : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1),
      |(Set.Ioo a b).indicator (fun x : ℝ => x ^ α) x| ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    by_cases hm : x ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hm, abs_of_nonneg (Real.rpow_nonneg (lt_trans ha0 hx.1).le _)]
      exact Real.rpow_le_one (lt_trans ha0 hx.1).le hx.2.le hα0.le
    · simp [hm]
  let Lu := mulIndicatorL2 ha0 ((Set.Ioo a b).indicator (fun x : ℝ => x ^ α)) hφ_m zero_le_one hφ_ae
  have hLu := inner_mulIndicatorL2 ha0 ((Set.Ioo a b).indicator (fun x : ℝ => x ^ α)) hφ_m
    zero_le_one hφ_ae
  rw [show (fun t => ∫ x in Set.Ioo a b, x ^ α * ((WithLp.fst (U t)).toH1.rep x) ^ 2) =
      fun t => ⟪(WithLp.fst (U t)).toH1.val, Lu ((WithLp.fst (U t)).toH1.val)⟫_ℝ by
    ext t; rw [hLu]
    rw [show (∫ x in Set.Ioo a 1, (WithLp.fst (U t)).toH1.val x *
        ((Set.Ioo a b).indicator (fun x : ℝ => x ^ α) x * (WithLp.fst (U t)).toH1.val x)) =
        ∫ x in Set.Ioo a 1, (Set.Ioo a b).indicator
          (fun x => x ^ α * ((WithLp.fst (U t)).toH1.val x) ^ 2) x from
      setIntegral_congr_fun measurableSet_Ioo fun x _ => by
        by_cases hm : x ∈ Set.Ioo a b <;> simp [hm]; ring]
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub_ab]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (hsub_ab.trans (Set.Ioo_subset_Ioo_left ha0.le))
      (WithLp.fst (U t)).toH1.rep_ae_eq_val] with x hx; rw [hx]]
  have hLu_c : ContinuousOn (fun t => Lu (WithLp.fst (U t)).toH1.val) (Set.Icc 0 T) :=
    Lu.continuous.comp_continuousOn hval_c
  exact ((hval_c.inner hLu_c).integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self

/-- Continuity of the boundary-layer average functional `G` on `[0, ε₀]` and uniform spatial
Lipschitz bound on `∫ wDeriv²` near `x = 1`. -/
private lemma classical_thm2_3_G_cont {α ε₀ T : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1) (hT : 0 < T)
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit} (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U) :
    ∃ M_lip ≥ 0,
      (∀ t ∈ Set.Icc 0 T, ∀ {x₁ x₂ : ℝ}, 1 - ε₀ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 1 →
        ∫ x in Set.Ioo x₁ x₂, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 ≤ M_lip * (x₂ - x₁)) ∧
      ContinuousOn (fun ε => if ε ≤ 0 then ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2
        else (1 / ε) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
          ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) (Set.Icc 0 ε₀) := by
  have h1ε : 0 < 1 - ε₀ := by linarith
  obtain ⟨_, U', hU'_cont, hU'_spec⟩ :=
    TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff.mp hsol
  have hU_cont : ContinuousOn U (Set.Icc 0 T) := hsol.continuousOn.mono fun _ h => h.1
  have hU'_T : ContinuousOn U' (Set.Icc 0 T) := hU'_cont.mono fun _ h => h.1
  have hw_cont := continuousOn_wDeriv_fst hU_cont
  let A : ℝ → L2Unit := fun t => f t - WithLp.snd (U' t)
  have hA_cont : ContinuousOn A (Set.Icc 0 T) :=
    hf_cont.sub ((WithLp.sndL 2 ℝ _ _).continuous.comp_continuousOn hU'_T)
  have hA_eq : ∀ t ∈ Set.Icc 0 T, ∀ hu_dom : (WithLp.fst (U t)).toH1 ∈ opDomain α,
      A t = opApply hα0 ⟨(WithLp.fst (U t)).toH1, hu_dom⟩ := fun t ht hu_dom => by
    obtain ⟨hUt_dom, _, hUt_eq⟩ := hU'_spec t ht.1
    obtain ⟨_, _, hw_val⟩ := mem_waveGenerator_domain_iff.mp hUt_dom
    dsimp only [A]; rw [hUt_eq, waveGenerator_apply ⟨U t, hUt_dom⟩ hw_val]; simp
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  set M := max M₀ 0; have hM0 : 0 ≤ M := le_max_right _ _
  have hA_le : ∀ t ∈ Set.Icc 0 T, ‖A t‖ ≤ M := fun t ht => (hM₀ t ht).trans (le_max_left _ _)
  set K := (‖boundaryDerivOfL2 α‖ + 1) * M
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  have hF_bd : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (1 - ε₀) 1, |fluxRep α (A t) x| ≤ K ∧
      |fluxRep α (A t) x - fluxRep α (A t) 1| ≤ Real.sqrt (1 - x) * M := fun t ht x hx => by
    have h1 : |fluxRep α (A t) x - fluxRep α (A t) 1| ≤ Real.sqrt (1 - x) * M :=
      (abs_fluxRep_sub_one_le (α := α) (lt_of_lt_of_le h1ε hx.1) hx.2 (A t)).trans
        (mul_le_mul_of_nonneg_left (hA_le t ht) (Real.sqrt_nonneg _))
    have h2 : |fluxRep α (A t) 1| ≤ ‖boundaryDerivOfL2 α‖ * M := by
      rw [← boundaryDerivOfL2_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hA_le t ht)
        (ContinuousLinearMap.opNorm_nonneg (boundaryDerivOfL2 α)))
    have h3 : Real.sqrt (1 - x) ≤ 1 := by rw [Real.sqrt_le_one]; linarith [hx.1, hε₀1]
    exact ⟨by linarith [abs_sub_abs_le_abs_sub (fluxRep α (A t) x) (fluxRep α (A t) 1),
      mul_le_mul_of_nonneg_right h3 hM0], h1⟩
  have hw2_ae : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂volume.restrict (Set.Ioo (1 - ε₀) 1),
      ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 = x ^ (-α) * (fluxRep α (A t) x) ^ 2 := fun t ht => by
    obtain ⟨hUt_dom, _, _⟩ := hU'_spec t ht.1
    obtain ⟨hu_dom, _, _⟩ := mem_waveGenerator_domain_iff.mp hUt_dom
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left h1ε.le)
      (wDeriv_eq_rpow_fluxRep_ae hα0 hα2 ⟨(WithLp.fst (U t)).toH1, hu_dom⟩),
      ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [hx, ← hA_eq t ht hu_dom, mul_pow, sq, ← Real.rpow_add (lt_trans h1ε hxIoo.1)]
    congr 2; ring
  have hw2_le_ae : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂volume.restrict (Set.Ioo (1 - ε₀) 1),
      ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 ≤ (1 - ε₀) ^ (-α) * K ^ 2 := fun t ht => by
    filter_upwards [hw2_ae t ht, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [hx]
    have hsqF : (fluxRep α (A t) x) ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
        (hF_bd t ht x (Set.Ioo_subset_Icc_self hxIoo)).1 2
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos h1ε hxIoo.1.le (by linarith)) hsqF
      (sq_nonneg _) (Real.rpow_nonneg h1ε.le _)
  have hIoo_w2_le : ∀ t ∈ Set.Icc 0 T, ∀ {x₁ x₂ : ℝ}, 1 - ε₀ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 1 →
      ∫ x in Set.Ioo x₁ x₂, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 ≤
        (1 - ε₀) ^ (-α) * K ^ 2 * (x₂ - x₁) := fun t ht {x₁ x₂} hx₁ hle hx₂ => by
    have hsub12 : Set.Ioo x₁ x₂ ⊆ Set.Ioo (1 - ε₀) 1 := Set.Ioo_subset_Ioo hx₁ hx₂
    calc ∫ x in Set.Ioo x₁ x₂, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2
        ≤ ∫ _x in Set.Ioo x₁ x₂, ((1 - ε₀) ^ (-α) * K ^ 2) :=
          integral_mono_ae
            (integrableOn_sq_l2Unit _ (hsub12.trans (Set.Ioo_subset_Ioo_left h1ε.le)))
            (integrableOn_const_Ioo _)
            (ae_restrict_of_ae_restrict_of_subset hsub12 (hw2_le_ae t ht))
      _ = (1 - ε₀) ^ (-α) * K ^ 2 * (x₂ - x₁) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]; ring
  refine ⟨(1 - ε₀) ^ (-α) * K ^ 2, by positivity, hIoo_w2_le, ?_⟩
  let H : ℝ → ℝ := fun ε => ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
    ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2
  let G : ℝ → ℝ := fun ε => if ε ≤ 0 then ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2
    else (1 / ε) * H ε
  have hint_H : ∀ ε ∈ Set.Icc 0 ε₀, IntegrableOn (fun t => ∫ x in Set.Ioo (1 - ε) 1,
      ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) (timeIoo T) volume := fun ε hε =>
    (integrableOn_time_mulCont (by linarith [hε.2]) (continuousOn_const (c := (1 : ℝ)))
      hw_cont hw_cont).congr_fun
      (fun _ _ => setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring) measurableSet_Ioo
  have hH_cont : ContinuousOn H (Set.Icc 0 ε₀) := by
    have hmono : ∀ {a b : ℝ}, a ∈ Set.Icc 0 ε₀ → b ∈ Set.Icc 0 ε₀ → a ≤ b →
        0 ≤ H b - H a ∧ H b - H a ≤ (T * (1 - ε₀) ^ (-α) * K ^ 2) * (b - a) :=
      fun {a b} ha hb hab => by
        have hpt : ∀ t ∈ timeIoo T, (∫ x in Set.Ioo (1 - b) 1,
            ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) -
            (∫ x in Set.Ioo (1 - a) 1, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) =
            ∫ x in Set.Ioo (1 - b) (1 - a), ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 := fun t _ =>
          integral_sq_Ioo_sub _ (by linarith [hb.2]) (by linarith) (by linarith [ha.1])
        rw [show H b - H a = ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - b) (1 - a),
            ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 by
          rw [← integral_sub (hint_H b hb) (hint_H a ha)]
          exact setIntegral_congr_fun measurableSet_Ioo hpt]
        refine ⟨setIntegral_nonneg measurableSet_Ioo fun _ _ =>
          integral_nonneg fun _ => sq_nonneg _, ?_⟩
        rw [show (T * (1 - ε₀) ^ (-α) * K ^ 2) * (b - a) =
            ∫ _t in timeIoo T, ((1 - ε₀) ^ (-α) * K ^ 2 * (b - a)) by
          rw [setIntegral_const_timeIoo hT]; ring]
        refine setIntegral_mono_on
          (((hint_H b hb).sub (hint_H a ha)).congr_fun hpt measurableSet_Ioo)
          (integrableOn_const_Ioo _) measurableSet_Ioo fun t ht =>
          (hIoo_w2_le t (Set.Ioo_subset_Icc_self ht) (by linarith [hb.2]) (by linarith)
            (by linarith [ha.1])).trans_eq (by ring)
    refine Metric.continuousOn_iff.mpr fun ε hε δ hδ => ?_
    set L := T * (1 - ε₀) ^ (-α) * K ^ 2 + 1
    refine ⟨δ / L, div_pos hδ (by positivity), fun x hx hxd => ?_⟩
    rw [Real.dist_eq] at hxd ⊢
    have hlip : |H x - H ε| ≤ (T * (1 - ε₀) ^ (-α) * K ^ 2) * |x - ε| := by
      rcases le_total ε x with h | h
      · rw [abs_of_nonneg (hmono hε hx h).1, abs_of_nonneg (sub_nonneg.mpr h)]
        exact (hmono hε hx h).2
      · rw [← abs_neg, neg_sub, abs_of_nonneg (hmono hx hε h).1, ← abs_neg (x - ε), neg_sub,
          abs_of_nonneg (sub_nonneg.mpr h)]
        exact (hmono hx hε h).2
    calc |H x - H ε| ≤ (T * (1 - ε₀) ^ (-α) * K ^ 2) * |x - ε| := hlip
      _ ≤ L * |x - ε| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < L * (δ / L) := mul_lt_mul_of_pos_left hxd (by positivity)
      _ = δ := mul_div_cancel₀ _ (by positivity)
  change ContinuousOn G (Set.Icc 0 ε₀)
  intro ε hε
  rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
  · rw [ContinuousWithinAt, show G 0 = ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2 by
      simp only [G, le_rfl, ↓reduceIte], Metric.tendsto_nhdsWithin_nhds]
    have hzero_lim : Tendsto (fun r : ℝ =>
        T * (((1 - r) ^ (-α) - 1) * K ^ 2 + 2 * K * M * Real.sqrt r))
        (𝓝[Set.Icc 0 ε₀] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ =>
          T * (((1 - r) ^ (-α) - 1) * K ^ 2 + 2 * K * M * Real.sqrt r)) 0 :=
        ((((((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))).sub
          continuousAt_const).mul continuousAt_const).add
          (continuousAt_const.mul Real.continuous_sqrt.continuousAt)).const_mul T)
      simpa using hc.continuousWithinAt.tendsto
    intro δ hδ
    obtain ⟨r₀, hr₀, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hzero_lim δ hδ
    refine ⟨r₀, hr₀, fun r hr hrd => ?_⟩
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp [G, hδ]
    have hG_diff : |G r - ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2| ≤
        T * (((1 - r) ^ (-α) - 1) * K ^ 2 + 2 * K * M * Real.sqrt r) := by
      simp only [G, not_le.mpr hr_pos, ↓reduceIte]
      have hint_bd : IntegrableOn (fun t => (classicalBoundaryDeriv hsol t) ^ 2)
          (timeIoo T) volume := by
        have heq : Set.EqOn (fun t => (classicalBoundaryDeriv hsol t) ^ 2)
            (fun t => (boundaryDerivOfL2 α (A t)) ^ 2) (Set.Icc 0 T) := fun t ht => by
          obtain ⟨hUt_dom, _, _⟩ := hU'_spec t ht.1
          obtain ⟨hu_dom, _, _⟩ := mem_waveGenerator_domain_iff.mp hUt_dom
          dsimp only; rw [classicalBoundaryDeriv_eq_of_mem hsol ht.1 hu_dom,
            boundaryDeriv_eq_ofL2, hA_eq t ht hu_dom]
        exact (((((boundaryDerivOfL2 α).continuous.comp_continuousOn hA_cont).pow 2).congr
          heq).integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [show (1 / r) * H r - ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2 =
          ∫ t in timeIoo T, ((1 / r) * (∫ x in Set.Ioo (1 - r) 1,
            ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) - (classicalBoundaryDeriv hsol t) ^ 2) by
        rw [integral_sub ((hint_H r hr).const_mul (1 / r)) hint_bd, integral_const_mul],
        ← setIntegral_const_timeIoo hT]
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
        ((((hint_H r hr).const_mul (1 / r)).sub hint_bd).norm) (integrableOn_const_Ioo _)
        measurableSet_Ioo fun t ht => ?_)
      have ht_icc := Set.Ioo_subset_Icc_self ht
      obtain ⟨hUt_dom, _, _⟩ := hU'_spec t ht.1.le
      obtain ⟨hu_dom, _, _⟩ := mem_waveGenerator_domain_iff.mp hUt_dom
      have hbd_eq : classicalBoundaryDeriv hsol t = fluxRep α (A t) 1 := by
        rw [classicalBoundaryDeriv_eq_of_mem hsol ht.1.le hu_dom, boundaryDeriv_eq_ofL2,
          ← hA_eq t ht_icc hu_dom, boundaryDerivOfL2_apply]
      have hsub_r : Set.Ioo (1 - r) 1 ⊆ Set.Ioo (1 - ε₀) 1 :=
        Set.Ioo_subset_Ioo_left (by linarith [hr.2])
      have h1 : (1 / r) * (∫ x in Set.Ioo (1 - r) 1, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) -
          (classicalBoundaryDeriv hsol t) ^ 2 = (1 / r) * ∫ x in Set.Ioo (1 - r) 1,
            (((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 - (fluxRep α (A t) 1) ^ 2) := by
        rw [hbd_eq, integral_sub (integrableOn_sq_l2Unit _
              (hsub_r.trans (Set.Ioo_subset_Ioo_left h1ε.le))) (integrableOn_const_Ioo _),
          setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith)]
        field_simp [hr_pos.ne']; ring
      rw [h1, abs_mul, abs_of_pos (one_div_pos.mpr hr_pos)]
      have h2 : |∫ x in Set.Ioo (1 - r) 1,
          (((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 - (fluxRep α (A t) 1) ^ 2)| ≤
          ∫ _x in Set.Ioo (1 - r) 1,
            (((1 - r) ^ (-α) - 1) * K ^ 2 + 2 * K * M * Real.sqrt r) := by
        refine abs_integral_le_integral_abs.trans (integral_mono_ae
          (((integrableOn_sq_l2Unit _ (hsub_r.trans (Set.Ioo_subset_Ioo_left h1ε.le))).sub
            (integrableOn_const_Ioo _)).norm) (integrableOn_const_Ioo _) ?_)
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_r (hw2_ae t ht_icc),
          ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
        rw [hx]
        have h1r : 0 < 1 - r := by linarith [hr.2]
        have hxr1 : 1 ≤ x ^ (-α) := by
          simpa using Real.rpow_le_rpow_of_nonpos (lt_trans h1r hxIoo.1) hxIoo.2.le (by linarith)
        have hxr2 : x ^ (-α) ≤ (1 - r) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos h1r hxIoo.1.le (by linarith)
        have hFb := hF_bd t ht_icc x (Set.Ioo_subset_Icc_self (hsub_r hxIoo))
        have hF1 := (hF_bd t ht_icc 1 ⟨by linarith, le_rfl⟩).1
        have hsq_diff : |(fluxRep α (A t) x) ^ 2 - (fluxRep α (A t) 1) ^ 2| ≤
            2 * K * M * Real.sqrt r := by
          rw [sq_sub_sq, abs_mul]
          have hsum_le : |fluxRep α (A t) x + fluxRep α (A t) 1| ≤ 2 * K :=
            (abs_add_le _ _).trans (by linarith [hFb.1, hF1])
          have hrt_le : Real.sqrt (1 - x) ≤ Real.sqrt r := Real.sqrt_le_sqrt (by linarith [hxIoo.1])
          exact (mul_le_mul hsum_le (hFb.2.trans (mul_le_mul_of_nonneg_right hrt_le hM0))
            (abs_nonneg _) (by positivity)).trans_eq (by ring)
        rw [show x ^ (-α) * (fluxRep α (A t) x) ^ 2 - (fluxRep α (A t) 1) ^ 2 =
          (x ^ (-α) - 1) * (fluxRep α (A t) x) ^ 2 +
            ((fluxRep α (A t) x) ^ 2 - (fluxRep α (A t) 1) ^ 2) by ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ hsq_diff)
        rw [abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _))]
        have hsqF : (fluxRep α (A t) x) ^ 2 ≤ K ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hFb.1 2
        exact mul_le_mul (by linarith) hsqF (sq_nonneg _) (by linarith)
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)] at h2
      exact (mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr hr_pos.le)).trans_eq
        (by field_simp [hr_pos.ne']; ring)
    have hlim_r := hlim hr hrd; rw [Real.dist_eq, sub_zero] at hlim_r
    rw [Real.dist_eq]; exact lt_of_le_of_lt hG_diff (lt_of_le_of_lt (le_abs_self _) hlim_r)
  · have hc : ContinuousWithinAt (fun r => (1 / r) * H r) (Set.Icc 0 ε₀) ε :=
      (continuousWithinAt_const.div continuousWithinAt_id hε_pos.ne').mul (hH_cont ε hε)
    refine hc.congr_of_eventuallyEq ?_ (by simp only [G, not_le.mpr hε_pos, ↓reduceIte])
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hε_pos)] with r hr
    simp only [G, not_le.mpr hr, ↓reduceIte]

/-- Fubini estimate for the `x ^ α * u²` integral on `(a, 1 - δ₀)` via the maximum of the
boundary-layer average functional `G`. -/
private lemma classical_thm2_3_I2_le {α T a δ₀ M_lip G_max : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (_hT : 0 < T) (ha0 : 0 < a) (hδ₀_pos : 0 < δ₀) (h1δ_gt : a < 1 - δ₀) (hM_lip : 0 ≤ M_lip)
    {U : ℝ → WaveState α hα0 hα2} (hU_cont : ContinuousOn U (Set.Icc 0 T))
    (hIoo_w2_le : ∀ t ∈ Set.Icc 0 T, ∀ {x₁ x₂ : ℝ}, a ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 1 →
      ∫ x in Set.Ioo x₁ x₂, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 ≤ M_lip * (x₂ - x₁))
    (hmax : ∀ x ∈ Set.Ioo a (1 - δ₀),
      (1 / (1 - x)) * ∫ t in timeIoo T, ∫ s in Set.Ioo x 1,
        ((WithLp.fst (U t)).toH1.wDeriv s) ^ 2 ≤ G_max) :
    ∫ t in timeIoo T, ∫ x in Set.Ioo a (1 - δ₀), x ^ α * ((WithLp.fst (U t)).toH1.rep x) ^ 2 ≤
      (((1 - a) ^ 3 - δ₀ ^ 3) / 3) * G_max := by
  have ha1 : a < 1 := by linarith
  have hw_cont := continuousOn_wDeriv_fst hU_cont
  let Φ : ℝ × ℝ → ℝ := fun p => (1 - p.2) * ∫ s in Set.Ioo p.2 1,
    ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T ×ˢ Set.Icc a (1 - δ₀)) := by
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
    set B := max B₀ 0 + 1; have hB0 : 0 < B := by positivity
    have hBle : ∀ t ∈ Set.Icc 0 T, ‖(WithLp.fst (U t)).toH1.wDeriv‖ ≤ B := fun t ht =>
      (hB₀ t ht).trans (by linarith [le_max_left B₀ 0])
    refine Metric.continuousOn_iff.mpr fun p hp ε hε => ?_
    set Lx := M_lip + B ^ 2 + 1
    obtain ⟨δ₁, hδ₁, hw_mod⟩ := Metric.continuousOn_iff.mp hw_cont p.1 hp.1 (ε / (6 * B))
      (by positivity)
    refine ⟨min δ₁ (ε / (3 * Lx)), lt_min hδ₁ (by positivity), fun q hq hqd => ?_⟩
    have hqt : dist q.1 p.1 < δ₁ := (le_max_left _ _).trans_lt (hqd.trans_le (min_le_left _ _))
    have hqx : |q.2 - p.2| < ε / (3 * Lx) := by
      rw [← Real.dist_eq]; exact (le_max_right _ _).trans_lt (hqd.trans_le (min_le_right _ _))
    have h1 : |(∫ s in Set.Ioo q.2 1, ((WithLp.fst (U q.1)).toH1.wDeriv s) ^ 2) -
        (∫ s in Set.Ioo q.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2)| ≤
        2 * B * ‖(WithLp.fst (U q.1)).toH1.wDeriv - (WithLp.fst (U p.1)).toH1.wDeriv‖ := by
      have hq2_pos : 0 < q.2 := lt_of_lt_of_le ha0 hq.2.1
      rw [← integral_sub (integrableOn_sq_l2Unit _ (Set.Ioo_subset_Ioo_left hq2_pos.le))
          (integrableOn_sq_l2Unit _ (Set.Ioo_subset_Ioo_left hq2_pos.le))]
      have habs := abs_integral_mul_cont_Ioo_le hq2_pos (continuousOn_const (c := (1 : ℝ)))
        zero_le_one (fun _ _ => by norm_num)
        ((WithLp.fst (U q.1)).toH1.wDeriv - (WithLp.fst (U p.1)).toH1.wDeriv)
        ((WithLp.fst (U q.1)).toH1.wDeriv + (WithLp.fst (U p.1)).toH1.wDeriv)
      rw [show (∫ s in Set.Ioo q.2 1, (((WithLp.fst (U q.1)).toH1.wDeriv s) ^ 2 -
          ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2)) =
          ∫ s in Set.Ioo q.2 1,
            ((WithLp.fst (U q.1)).toH1.wDeriv - (WithLp.fst (U p.1)).toH1.wDeriv) s *
            (1 * ((WithLp.fst (U q.1)).toH1.wDeriv + (WithLp.fst (U p.1)).toH1.wDeriv) s) by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hq2_pos.le)
          (Lp.coeFn_sub (WithLp.fst (U q.1)).toH1.wDeriv (WithLp.fst (U p.1)).toH1.wDeriv),
          ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hq2_pos.le)
            (Lp.coeFn_add (WithLp.fst (U q.1)).toH1.wDeriv (WithLp.fst (U p.1)).toH1.wDeriv)]
          with s hs1 hs2; rw [hs1, hs2, Pi.sub_apply, Pi.add_apply]; ring]
      have hadd : ‖(WithLp.fst (U q.1)).toH1.wDeriv + (WithLp.fst (U p.1)).toH1.wDeriv‖ ≤ 2 * B :=
        (norm_add_le _ _).trans (by linarith [hBle q.1 hq.1, hBle p.1 hp.1])
      rw [one_mul] at habs
      exact habs.trans (by nlinarith [norm_nonneg ((WithLp.fst (U q.1)).toH1.wDeriv -
        (WithLp.fst (U p.1)).toH1.wDeriv)])
    have h2 : |(∫ s in Set.Ioo q.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2) -
        (∫ s in Set.Ioo p.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2)| ≤
        M_lip * |q.2 - p.2| := by
      rcases le_total q.2 p.2 with h | h
      · rw [integral_sq_Ioo_sub _ (by linarith [hq.2.1]) h (by linarith [hp.2.2]),
          abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), ← abs_neg, neg_sub,
          abs_of_nonneg (sub_nonneg.mpr h)]
        exact hIoo_w2_le p.1 hp.1 hq.2.1 h (by linarith [hp.2.2])
      · rw [← abs_neg, neg_sub,
          integral_sq_Ioo_sub _ (by linarith [hp.2.1]) h (by linarith [hq.2.2]),
          abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), abs_of_nonneg (sub_nonneg.mpr h)]
        exact hIoo_w2_le p.1 hp.1 hp.2.1 h (by linarith [hq.2.2])
    have h3 : |∫ s in Set.Ioo p.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2| ≤ B ^ 2 := by
      rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact (integral_sq_Ioo_le_norm_sq _ (Set.Ioo_subset_Ioo_left (by linarith [hp.2.1]))).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hBle p.1 hp.1) 2)
    have h1q : |1 - q.2| ≤ 1 := by rw [abs_of_nonneg (by linarith [hq.2.2])]; linarith [hq.2.1]
    have hw_dist : ‖(WithLp.fst (U q.1)).toH1.wDeriv - (WithLp.fst (U p.1)).toH1.wDeriv‖ <
        ε / (6 * B) := by simpa [dist_eq_norm] using hw_mod q.1 hq.1 hqt
    rw [Real.dist_eq, show Φ q - Φ p = (1 - q.2) * ((∫ s in Set.Ioo q.2 1,
        ((WithLp.fst (U q.1)).toH1.wDeriv s) ^ 2) -
        (∫ s in Set.Ioo q.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2)) +
        (1 - q.2) * ((∫ s in Set.Ioo q.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2) -
          (∫ s in Set.Ioo p.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2)) -
        (q.2 - p.2) * (∫ s in Set.Ioo p.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2) by
      dsimp only [Φ]; ring]
    have htri : |(1 - q.2) * ((∫ s in Set.Ioo q.2 1,
        ((WithLp.fst (U q.1)).toH1.wDeriv s) ^ 2) -
        (∫ s in Set.Ioo q.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2)) +
        (1 - q.2) * ((∫ s in Set.Ioo q.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2) -
          (∫ s in Set.Ioo p.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2)) -
        (q.2 - p.2) * (∫ s in Set.Ioo p.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2)| ≤
        |(1 - q.2) * ((∫ s in Set.Ioo q.2 1, ((WithLp.fst (U q.1)).toH1.wDeriv s) ^ 2) -
          (∫ s in Set.Ioo q.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2))| +
        |(1 - q.2) * ((∫ s in Set.Ioo q.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2) -
          (∫ s in Set.Ioo p.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2))| +
        |(q.2 - p.2) * (∫ s in Set.Ioo p.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2)| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    simp only [abs_mul] at htri
    have ht1 : |1 - q.2| * |(∫ s in Set.Ioo q.2 1, ((WithLp.fst (U q.1)).toH1.wDeriv s) ^ 2) -
        (∫ s in Set.Ioo q.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2)| < ε / 3 :=
      (mul_le_mul h1q h1 (abs_nonneg _) zero_le_one).trans_lt (by
        have : 1 * (2 * B * (ε / (6 * B))) = ε / 3 := by field_simp [hB0.ne']; ring
        nlinarith)
    have ht2 : |1 - q.2| * |(∫ s in Set.Ioo q.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2) -
        (∫ s in Set.Ioo p.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2)| ≤
        M_lip * |q.2 - p.2| := (mul_le_mul h1q h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have ht3 : |q.2 - p.2| * |∫ s in Set.Ioo p.2 1, ((WithLp.fst (U p.1)).toH1.wDeriv s) ^ 2| ≤
        B ^ 2 * |q.2 - p.2| := by nlinarith [abs_nonneg (q.2 - p.2)]
    have hLx : (M_lip + B ^ 2) * |q.2 - p.2| < ε / 3 := by
      calc (M_lip + B ^ 2) * |q.2 - p.2|
          ≤ Lx * |q.2 - p.2| :=
            mul_le_mul_of_nonneg_right (by dsimp only [Lx]; linarith) (abs_nonneg _)
        _ < Lx * (ε / (3 * Lx)) := mul_lt_mul_of_pos_left hqx (by positivity)
        _ = ε / 3 := by field_simp [show Lx ≠ 0 by positivity]
    linarith
  have hΦ_int : Integrable Φ
      ((volume.restrict (timeIoo T)).prod (volume.restrict (Set.Ioo a (1 - δ₀)))) := by
    rw [Measure.prod_restrict]
    exact (hΦ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hmono_t : ∫ t in timeIoo T, ∫ x in Set.Ioo a (1 - δ₀),
      x ^ α * ((WithLp.fst (U t)).toH1.rep x) ^ 2 ≤
      ∫ t in timeIoo T, ∫ x in Set.Ioo a (1 - δ₀), Φ (t, x) := by
    refine setIntegral_mono_on (integrableOn_time_Ioo_rpow_rep_sq ha0 (by linarith) hU_cont)
      hΦ_int.integral_prod_left measurableSet_Ioo fun t ht => ?_
    have hrep_int : IntegrableOn (fun x => x ^ α * ((WithLp.fst (U t)).toH1.rep x) ^ 2)
        (Set.Ioo a (1 - δ₀)) volume :=
      (((continuousOn_rpow_Icc ha0).mul ((Set.uIcc_of_le ha1.le ▸
        (rep_ac_on_pos ha0 ha1 (WithLp.fst (U t)).toH1).continuousOn).pow
          2)).integrableOn_compact isCompact_Icc).mono_set
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by linarith)))
    have hΦt_int : IntegrableOn (fun x => Φ (t, x)) (Set.Ioo a (1 - δ₀)) volume :=
      ((hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx => ⟨Set.Ioo_subset_Icc_self ht, hx⟩).integrableOn_compact
        isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    exact setIntegral_mono_on hrep_int hΦt_int measurableSet_Ioo fun x hx =>
      rpow_mul_rep_sq_le hα0 _ (Set.Ioo_subset_Ioo ha0.le (by linarith) hx)
  have hswap := MeasureTheory.integral_integral_swap (f := fun t x => Φ (t, x)) hΦ_int
  refine hmono_t.trans (hswap ▸ ?_)
  have hpoly : ∫ x in Set.Ioo a (1 - δ₀), (1 - x) ^ 2 * G_max =
      (((1 - a) ^ 3 - δ₀ ^ 3) / 3) * G_max := by
    rw [integral_mul_const, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le h1δ_gt.le]
    have hd : ∀ x ∈ Set.uIcc a (1 - δ₀),
        HasDerivAt (fun y : ℝ => -((1 - y) ^ 3 / 3)) ((1 - x) ^ 2) x := fun x _ =>
      ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 3).div_const 3).neg.congr_deriv
        (by dsimp only [Pi.sub_apply, id_eq]; ring)
    have hint_p : IntervalIntegrable (fun x : ℝ => (1 - x) ^ 2) volume a (1 - δ₀) :=
      ((continuous_const.sub continuous_id).pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_p]
    ring
  rw [← hpoly]
  refine setIntegral_mono_on hΦ_int.integral_prod_right
    ((((continuousOn_const.sub continuousOn_id).pow 2).mul
      continuousOn_const).integrableOn_compact isCompact_Icc |>.mono_set
      Set.Ioo_subset_Icc_self) measurableSet_Ioo fun x hx => ?_
  have h1x_pos : 0 < 1 - x := by linarith [hx.2]
  dsimp only [Φ]
  rw [integral_const_mul]
  calc (1 - x) * ∫ t in timeIoo T, ∫ s in Set.Ioo x 1, ((WithLp.fst (U t)).toH1.wDeriv s) ^ 2
      = (1 - x) ^ 2 * ((1 / (1 - x)) * ∫ t in timeIoo T, ∫ s in Set.Ioo x 1,
          ((WithLp.fst (U t)).toH1.wDeriv s) ^ 2) := by field_simp [h1x_pos.ne']
    _ ≤ (1 - x) ^ 2 * G_max := mul_le_mul_of_nonneg_left (hmax x hx) (sq_nonneg _)

/-- Upper bound on the eight right-hand-side terms of identity (2.11) applied to `rhoKappa δ₀ γ`. -/
private lemma classical_thm2_3_rhs_bound {α ε₀ T C₁ δ₀ γ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1) (hT : 0 < T) (hδ₀_pos : 0 < δ₀) (hγ0 : 0 < γ)
    (hγδ : γ < δ₀) (hκε : δ₀ + γ ≤ ε₀)
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit} (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U)
    (hbd_L2 : ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2 ≤
      C₁ * ((∫ t in timeIoo T, ‖f t‖) ^ 2 +
        (1 / 2) * (‖WithLp.snd (U 0)‖ ^ 2 + ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2))) :
    let a := 1 - (δ₀ + γ)
    (∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2 * rhoKappa δ₀ γ 1) +
      (∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
        α * x ^ (-1 : ℝ) * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * rhoKappa δ₀ γ x) +
      (∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
        2 * f t x * (x ^ (-(α / 2)) * (WithLp.fst (U t)).toH1.wDeriv x) * rhoKappa δ₀ γ x) -
      (∫ x in Set.Ioo a 1,
        2 * WithLp.snd (U T) x * (x ^ (-(α / 2)) * (WithLp.fst (U T)).toH1.wDeriv x) *
          rhoKappa δ₀ γ x) +
      (∫ x in Set.Ioo a 1,
        2 * WithLp.snd (U 0) x * (x ^ (-(α / 2)) * (WithLp.fst (U 0)).toH1.wDeriv x) *
          rhoKappa δ₀ γ x) +
      (∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
        f t x * (WithLp.fst (U t)).toH1.rep x * rhoKappaDeriv δ₀ γ x) -
      (∫ x in Set.Ioo a 1,
        WithLp.snd (U T) x * (WithLp.fst (U T)).toH1.rep x * rhoKappaDeriv δ₀ γ x) +
      (∫ x in Set.Ioo a 1,
        WithLp.snd (U 0) x * (WithLp.fst (U 0)).toH1.rep x * rhoKappaDeriv δ₀ γ x) ≤
      ((3 / 2) * C₁ + 6 * α * T / (1 - ε₀) + 25 * (1 - ε₀) ^ (-(α / 2))) *
        ((∫ t in timeIoo T, ‖f t‖) ^ 2 +
          (1 / 2) * (‖WithLp.snd (U 0)‖ ^ 2 + ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2)) := by
  intro a
  set κ := δ₀ + γ
  set E₀ := (∫ t in timeIoo T, ‖f t‖) ^ 2 +
    (1 / 2) * (‖WithLp.snd (U 0)‖ ^ 2 + ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2)
  have h1ε : 0 < 1 - ε₀ := by linarith
  have hκ0 : 0 < κ := by dsimp only [κ]; linarith
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have ha1 : a < 1 := by dsimp only [a]; linarith
  have hsub_a : Set.Ioo a 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  obtain ⟨_, hUt, hvw_t, hvw_0, _⟩ := classical_energy_quad_bounds hα0 hα2 hT hf_cont hsol
  have hU_cont : ContinuousOn U (Set.Icc 0 T) := hsol.continuousOn.mono fun _ h => h.1
  have hw_cont := continuousOn_wDeriv_fst hU_cont
  have hρ'_ac := rhoKappaDeriv_absolutelyContinuous hδ₀_pos hγ0 a
  have hρ'_cont : ContinuousOn (rhoKappaDeriv δ₀ γ) (Set.Icc a 1) :=
    Set.uIcc_of_le ha1.le ▸ hρ'_ac.continuousOn
  have hρ_cont : ContinuousOn (rhoKappa δ₀ γ) (Set.Icc a 1) :=
    Set.uIcc_of_le ha1.le ▸ (ac_of_hasDerivAt_continuousOn ha1.le
      (fun x _ => hasDerivAt_rhoKappa hδ₀_pos hγ0 x) hρ'_cont).continuousOn
  have hφ_cont : ContinuousOn (fun x : ℝ => 2 * x ^ (-(α / 2)) * rhoKappa δ₀ γ x) (Set.Icc a 1) :=
    (continuousOn_const.mul (continuousOn_rpow_Icc ha0)).mul hρ_cont
  have hMφ0 : (0 : ℝ) ≤ 3 * (1 - ε₀) ^ (-(α / 2)) := by positivity
  have hφ_bdd : ∀ x ∈ Set.Ioo a 1, |2 * x ^ (-(α / 2)) * rhoKappa δ₀ γ x| ≤
      3 * (1 - ε₀) ^ (-(α / 2)) := fun x hx => by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (Real.rpow_nonneg (lt_trans ha0 hx.1).le _)) (rhoKappa_nonneg hδ₀_pos hγ0 x))]
    have h1 := Real.rpow_le_rpow_of_nonpos (z := -(α / 2)) h1ε
      (show 1 - ε₀ ≤ x by dsimp only [a] at hx; linarith [hx.1]) (by linarith)
    have h2 := rhoKappa_le_three_halves hδ₀_pos hγ0 hγδ hx.2.le
    nlinarith [Real.rpow_pos_of_pos (lt_trans ha0 hx.1) (-(α / 2))]
  have hmul_le : ∀ g h : L2Unit, |∫ x in Set.Ioo a 1,
      2 * g x * (x ^ (-(α / 2)) * h x) * rhoKappa δ₀ γ x| ≤
      3 * (1 - ε₀) ^ (-(α / 2)) * ‖g‖ * ‖h‖ := fun g h => by
    have h1 := abs_integral_mul_cont_Ioo_le ha0 hφ_cont hMφ0 hφ_bdd g h
    rwa [show (∫ x in Set.Ioo a 1, g x * (2 * x ^ (-(α / 2)) * rhoKappa δ₀ γ x * h x)) =
      ∫ x in Set.Ioo a 1, 2 * g x * (x ^ (-(α / 2)) * h x) * rhoKappa δ₀ γ x from
      setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring] at h1
  have hρ'_le : ∀ x ∈ Set.Ioo (1 - κ) 1, |rhoKappaDeriv δ₀ γ x| ≤ 2 / κ := fun x _ => by
    rw [abs_of_nonneg (rhoKappaDeriv_nonneg hδ₀_pos hγ0 x)]
    exact rhoKappaDeriv_le_two_div_kappa hδ₀_pos hγ0 hγδ x
  have hrhs1 : ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2 * rhoKappa δ₀ γ 1 ≤
      (3 / 2) * C₁ * E₀ := by
    rw [integral_mul_const]
    have hbd' : ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2 ≤ C₁ * E₀ := hbd_L2
    have hnn : 0 ≤ ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    nlinarith [rhoKappa_le_three_halves hδ₀_pos hγ0 hγδ le_rfl]
  have hrhs2 : ∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
      α * x ^ (-1 : ℝ) * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * rhoKappa δ₀ γ x ≤
      (6 * α * T / (1 - ε₀)) * E₀ := by
    have hα_c : ContinuousOn (fun x : ℝ => α * x ^ (-1 : ℝ) * rhoKappa δ₀ γ x) (Set.Icc a 1) :=
      (continuousOn_const.mul (continuousOn_rpow_Icc ha0)).mul hρ_cont
    rw [show (6 * α * T / (1 - ε₀)) * E₀ = ∫ _t in timeIoo T, (6 * α / (1 - ε₀) * E₀) by
      rw [setIntegral_const_timeIoo hT]; ring]
    refine setIntegral_mono_on
      ((integrableOn_time_mulCont ha0 hα_c hw_cont hw_cont).congr_fun
        (fun _ _ => setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring) measurableSet_Ioo)
      (integrableOn_const_Ioo _) measurableSet_Ioo fun t ht => ?_
    have hle_x : ∫ x in Set.Ioo a 1, α * x ^ (-1 : ℝ) * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 *
        rhoKappa δ₀ γ x ≤ ∫ x in Set.Ioo a 1,
          (3 * α / (2 * (1 - ε₀))) * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 :=
      setIntegral_mono_on
        ((integrableOn_mul_cont_Ioo hα_c (integrableOn_sq_l2Unit _ hsub_a)).congr_fun
          (fun _ _ => by ring) measurableSet_Ioo)
        ((integrableOn_sq_l2Unit _ hsub_a).const_mul _) measurableSet_Ioo fun x hx => by
          have h1 : x ^ (-1 : ℝ) ≤ (1 - ε₀)⁻¹ := by
            rw [Real.rpow_neg_one]; exact inv_anti₀ h1ε (by dsimp only [a] at hx; linarith [hx.1])
          have h3 : α * x ^ (-1 : ℝ) * rhoKappa δ₀ γ x ≤ 3 * α / (2 * (1 - ε₀)) := by
            have : α * x ^ (-1 : ℝ) ≤ α * (1 - ε₀)⁻¹ := mul_le_mul_of_nonneg_left h1 hα0.le
            have : α * (1 - ε₀)⁻¹ * (3 / 2) = 3 * α / (2 * (1 - ε₀)) := by
              field_simp [h1ε.ne']
            nlinarith [rhoKappa_nonneg hδ₀_pos hγ0 x,
              rhoKappa_le_three_halves hδ₀_pos hγ0 hγδ hx.2.le,
              mul_nonneg hα0.le (Real.rpow_nonneg (lt_trans ha0 hx.1).le (-1 : ℝ))]
          nlinarith [sq_nonneg ((WithLp.fst (U t)).toH1.wDeriv x)]
    rw [integral_const_mul] at hle_x
    have hUt_w : ‖(WithLp.fst (U t)).toH1.wDeriv‖ ^ 2 ≤ 4 * E₀ := by
      have := hUt t (Set.Ioo_subset_Icc_self ht)
      dsimp only [E₀] at *; linarith [sq_nonneg ‖WithLp.snd (U t)‖]
    exact (hle_x.trans (mul_le_mul_of_nonneg_left
      ((integral_sq_Ioo_le_norm_sq _ hsub_a).trans hUt_w) (by positivity))).trans_eq
      (by field_simp [h1ε.ne']; ring)
  have hrhs3 : ∫ t in timeIoo T, ∫ x in Set.Ioo a 1, 2 * f t x *
      (x ^ (-(α / 2)) * (WithLp.fst (U t)).toH1.wDeriv x) * rhoKappa δ₀ γ x ≤
      6 * (1 - ε₀) ^ (-(α / 2)) * E₀ := by
    have hint_r3 : IntegrableOn (fun t => ∫ x in Set.Ioo a 1, 2 * f t x *
        (x ^ (-(α / 2)) * (WithLp.fst (U t)).toH1.wDeriv x) * rhoKappa δ₀ γ x)
        (timeIoo T) volume :=
      (integrableOn_time_mulCont ha0 hφ_cont hf_cont hw_cont).congr_fun
        (fun _ _ => setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring) measurableSet_Ioo
    have h1 := le_of_abs_le (abs_integral_time_f_le hα0 hα2 hT hMφ0 hf_cont hsol hint_r3
      fun t _ => hmul_le _ _)
    exact h1.trans_eq (by dsimp only [E₀]; ring)
  have hrhs4 : -(∫ x in Set.Ioo a 1, 2 * WithLp.snd (U T) x *
      (x ^ (-(α / 2)) * (WithLp.fst (U T)).toH1.wDeriv x) * rhoKappa δ₀ γ x) ≤
      6 * (1 - ε₀) ^ (-(α / 2)) * E₀ := by
    have h1 := (abs_le.mp (hmul_le (WithLp.snd (U T)) (WithLp.fst (U T)).toH1.wDeriv)).1
    have h2 : 3 * (1 - ε₀) ^ (-(α / 2)) * (‖WithLp.snd (U T)‖ * ‖(WithLp.fst (U T)).toH1.wDeriv‖) ≤
        3 * (1 - ε₀) ^ (-(α / 2)) * (2 * E₀) :=
      mul_le_mul_of_nonneg_left (hvw_t T ⟨hT.le, le_rfl⟩) hMφ0
    linarith [mul_assoc (3 * (1 - ε₀) ^ (-(α / 2))) ‖WithLp.snd (U T)‖
      ‖(WithLp.fst (U T)).toH1.wDeriv‖]
  have hrhs5 : ∫ x in Set.Ioo a 1, 2 * WithLp.snd (U 0) x *
      (x ^ (-(α / 2)) * (WithLp.fst (U 0)).toH1.wDeriv x) * rhoKappa δ₀ γ x ≤
      3 * (1 - ε₀) ^ (-(α / 2)) * E₀ :=
    (le_of_abs_le (hmul_le (WithLp.snd (U 0)) (WithLp.fst (U 0)).toH1.wDeriv)).trans (by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hvw_0 hMφ0).trans_eq (by ring))
  have hM20 : (0 : ℝ) ≤ 2 * (1 - ε₀) ^ (-(α / 2)) := by positivity
  have hrhs6 : ∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
      f t x * (WithLp.fst (U t)).toH1.rep x * rhoKappaDeriv δ₀ γ x ≤
      4 * (1 - ε₀) ^ (-(α / 2)) * E₀ := by
    have hint_r6 : IntegrableOn (fun t => ∫ x in Set.Ioo a 1,
        f t x * (WithLp.fst (U t)).toH1.rep x * rhoKappaDeriv δ₀ γ x) (timeIoo T) volume :=
      (integrableOn_time_mulCont ha0 hρ'_cont hf_cont (continuousOn_val_fst hU_cont)).congr_fun
        (fun t _ => integral_congr_ae (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_a
            (WithLp.fst (U t)).toH1.rep_ae_eq_val] with x hx; rw [hx])) measurableSet_Ioo
    have h1 := le_of_abs_le (abs_integral_time_f_le hα0 hα2 hT hM20 hf_cont hsol hint_r6
      fun t _ => abs_integral_mul_rep_rho'_le hα0 hε₀0 hε₀1 hκ0 hκε hρ'_cont hρ'_le _ _)
    exact h1.trans_eq (by dsimp only [E₀]; ring)
  have hrhs7 : -(∫ x in Set.Ioo a 1,
      WithLp.snd (U T) x * (WithLp.fst (U T)).toH1.rep x * rhoKappaDeriv δ₀ γ x) ≤
      4 * (1 - ε₀) ^ (-(α / 2)) * E₀ := by
    have h1 := (abs_le.mp (abs_integral_mul_rep_rho'_le hα0 hε₀0 hε₀1 hκ0 hκε hρ'_cont hρ'_le
      (WithLp.snd (U T)) (WithLp.fst (U T)).toH1)).1
    have h2 : 2 * (1 - ε₀) ^ (-(α / 2)) * (‖WithLp.snd (U T)‖ * ‖(WithLp.fst (U T)).toH1.wDeriv‖) ≤
        2 * (1 - ε₀) ^ (-(α / 2)) * (2 * E₀) :=
      mul_le_mul_of_nonneg_left (hvw_t T ⟨hT.le, le_rfl⟩) hM20
    linarith [mul_assoc (2 * (1 - ε₀) ^ (-(α / 2))) ‖WithLp.snd (U T)‖
      ‖(WithLp.fst (U T)).toH1.wDeriv‖]
  have hrhs8 : ∫ x in Set.Ioo a 1,
      WithLp.snd (U 0) x * (WithLp.fst (U 0)).toH1.rep x * rhoKappaDeriv δ₀ γ x ≤
      2 * (1 - ε₀) ^ (-(α / 2)) * E₀ :=
    (le_of_abs_le (abs_integral_mul_rep_rho'_le hα0 hε₀0 hε₀1 hκ0 hκε hρ'_cont hρ'_le
      (WithLp.snd (U 0)) (WithLp.fst (U 0)).toH1)).trans (by
        rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hvw_0 hM20).trans_eq (by ring))
  change _ ≤ ((3 / 2) * C₁ + 6 * α * T / (1 - ε₀) + 25 * (1 - ε₀) ^ (-(α / 2))) * E₀
  linarith

/-- Young's-inequality bound on the `ρ''` cross term in identity (2.11). -/
private lemma classical_thm2_3_lhs2_le {α T δ₀ γ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hδ₀_pos : 0 < δ₀) (hγ0 : 0 < γ) (ha0 : 0 < 1 - (δ₀ + γ))
    {U : ℝ → WaveState α hα0 hα2} (hU_cont : ContinuousOn U (Set.Icc 0 T)) :
    let a := 1 - (δ₀ + γ);
    -(∫ t in timeIoo T, ∫ x in Set.Ioo a 1, x ^ (α / 2) *
        (WithLp.fst (U t)).toH1.wDeriv x * (WithLp.fst (U t)).toH1.rep x *
        rhoKappaDeriv2 δ₀ γ x) ≤
      (3 / (4 * γ)) * (∫ t in timeIoo T, ∫ x in Set.Ioo a (1 - δ₀),
          ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) +
        (1 / (3 * δ₀ ^ 2 * γ)) * (∫ t in timeIoo T, ∫ x in Set.Ioo a (1 - δ₀),
          x ^ α * ((WithLp.fst (U t)).toH1.rep x) ^ 2) := by
  intro a
  have ha1 : a < 1 := by dsimp only [a]; linarith
  have h1δ_gt : a < 1 - δ₀ := by dsimp only [a]; linarith
  have hsub_a : Set.Ioo a 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  have hw_cont := continuousOn_wDeriv_fst hU_cont
  have hpt : ∀ t ∈ timeIoo T, -(∫ x in Set.Ioo a 1, x ^ (α / 2) *
      (WithLp.fst (U t)).toH1.wDeriv x * (WithLp.fst (U t)).toH1.rep x *
      rhoKappaDeriv2 δ₀ γ x) ≤
      (3 / (4 * γ)) * (∫ x in Set.Ioo a (1 - δ₀), ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) +
      (1 / (3 * δ₀ ^ 2 * γ)) * (∫ x in Set.Ioo a (1 - δ₀),
        x ^ α * ((WithLp.fst (U t)).toH1.rep x) ^ 2) := fun t _ => by
    have hrestrict : ∫ x in Set.Ioo a 1, x ^ (α / 2) * (WithLp.fst (U t)).toH1.wDeriv x *
        (WithLp.fst (U t)).toH1.rep x * rhoKappaDeriv2 δ₀ γ x =
        ∫ x in Set.Ioo a (1 - δ₀), x ^ (α / 2) * (WithLp.fst (U t)).toH1.wDeriv x *
          (WithLp.fst (U t)).toH1.rep x * (1 / (δ₀ * γ)) := by
      rw [show Set.Ioo a (1 - δ₀) = Set.Ioo a 1 ∩ Set.Ioo a (1 - δ₀) from
          (Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right (by linarith))).symm,
        ← setIntegral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (by simp : volume {1 - δ₀} = 0)),
        ae_restrict_mem measurableSet_Ioo] with x hne hx
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgt_a : ¬ x ≤ 1 - (δ₀ + γ) := not_le.mpr (by dsimp only [a] at hx; exact hx.1)
        simp only [Set.indicator_of_mem (show x ∈ Set.Ioo a (1 - δ₀) from ⟨hx.1, hlt⟩),
          rhoKappaDeriv2_def, hgt_a, hlt, ↓reduceIte]
      · simp only [Set.indicator_of_notMem (show x ∉ Set.Ioo a (1 - δ₀) from
          fun h => not_lt.mpr hgt.le h.2), rhoKappaDeriv2_eq_zero_of_gt hγ0 hgt.le, mul_zero]
    have hu_int : IntegrableOn (fun x => x ^ α * ((WithLp.fst (U t)).toH1.rep x) ^ 2)
        (Set.Ioo a (1 - δ₀)) volume :=
      (((continuousOn_rpow_Icc ha0).mul ((Set.uIcc_of_le ha1.le ▸
        (rep_ac_on_pos ha0 ha1 (WithLp.fst (U t)).toH1).continuousOn).pow
          2)).integrableOn_compact isCompact_Icc).mono_set
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by linarith)))
    have hw_int : IntegrableOn (fun x => ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2)
        (Set.Ioo a (1 - δ₀)) volume :=
      integrableOn_sq_l2Unit _ (Set.Ioo_subset_Ioo ha0.le (by linarith))
    have hu_c : ContinuousOn (fun x => x ^ (α / 2) * (WithLp.fst (U t)).toH1.rep x *
        (1 / (δ₀ * γ))) (Set.Icc a 1) :=
      ((continuousOn_rpow_Icc ha0).mul (Set.uIcc_of_le ha1.le ▸
        (rep_ac_on_pos ha0 ha1 (WithLp.fst (U t)).toH1).continuousOn)).mul continuousOn_const
    have hl_int : IntegrableOn (fun x => x ^ (α / 2) * (WithLp.fst (U t)).toH1.wDeriv x *
        (WithLp.fst (U t)).toH1.rep x * (1 / (δ₀ * γ))) (Set.Ioo a (1 - δ₀)) volume :=
      ((integrableOn_mul_cont_Ioo hu_c (integrableOn_l2Unit_Ioo _ hsub_a)).congr_fun
        (fun _ _ => by ring) measurableSet_Ioo).mono_set (Set.Ioo_subset_Ioo_right (by linarith))
    rw [hrestrict, ← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hw_int.const_mul _) (hu_int.const_mul _)]
    refine setIntegral_mono_on hl_int.neg ((hw_int.const_mul _).add (hu_int.const_mul _))
      measurableSet_Ioo fun x hx => ?_
    have hpow : (x ^ (α / 2)) ^ 2 = x ^ α := by
      rw [sq, ← Real.rpow_add (lt_trans ha0 hx.1)]; congr 1; ring
    have hmul : -(x ^ (α / 2) * (WithLp.fst (U t)).toH1.wDeriv x *
        (WithLp.fst (U t)).toH1.rep x * (1 / (δ₀ * γ))) * (12 * δ₀ ^ 2 * γ) ≤
        ((3 / (4 * γ)) * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 +
          (1 / (3 * δ₀ ^ 2 * γ)) * (x ^ α * ((WithLp.fst (U t)).toH1.rep x) ^ 2)) *
          (12 * δ₀ ^ 2 * γ) := by
      have h1 : -(x ^ (α / 2) * (WithLp.fst (U t)).toH1.wDeriv x *
          (WithLp.fst (U t)).toH1.rep x * (1 / (δ₀ * γ))) * (12 * δ₀ ^ 2 * γ) =
          -12 * δ₀ * x ^ (α / 2) * (WithLp.fst (U t)).toH1.wDeriv x *
            (WithLp.fst (U t)).toH1.rep x := by field_simp [hδ₀_pos.ne', hγ0.ne']
      have h2 : ((3 / (4 * γ)) * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 +
          (1 / (3 * δ₀ ^ 2 * γ)) * (x ^ α * ((WithLp.fst (U t)).toH1.rep x) ^ 2)) *
          (12 * δ₀ ^ 2 * γ) = 9 * δ₀ ^ 2 * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 +
          4 * (x ^ (α / 2)) ^ 2 * ((WithLp.fst (U t)).toH1.rep x) ^ 2 := by
        rw [hpow]; field_simp [hδ₀_pos.ne', hγ0.ne']; ring
      rw [h1, h2]
      nlinarith [sq_nonneg (3 * δ₀ * (WithLp.fst (U t)).toH1.wDeriv x +
        2 * x ^ (α / 2) * (WithLp.fst (U t)).toH1.rep x)]
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hint_lhs2 : IntegrableOn (fun t => ∫ x in Set.Ioo a 1, x ^ (α / 2) *
      (WithLp.fst (U t)).toH1.wDeriv x * (WithLp.fst (U t)).toH1.rep x *
      rhoKappaDeriv2 δ₀ γ x) (timeIoo T) volume := by
    have hvalE := continuousOn_val_fst hU_cont
    have hL2_m : AEStronglyMeasurable (fun x => x ^ (α / 2) * rhoKappaDeriv2 δ₀ γ x)
        (volume.restrict (Set.Ioo a 1)) :=
      (((continuousOn_rpow_Icc ha0).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo).mul ((aestronglyMeasurable_deriv _ _).congr
          (deriv_rhoKappaDeriv_ae hδ₀_pos hγ0 a))
    have hL2_ae : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1),
        |x ^ (α / 2) * rhoKappaDeriv2 δ₀ γ x| ≤ 1 / (δ₀ * γ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (lt_trans ha0 hx.1).le _),
        abs_of_nonneg (rhoKappaDeriv2_nonneg hδ₀_pos hγ0 x)]
      exact (mul_le_mul (Real.rpow_le_one (lt_trans ha0 hx.1).le hx.2.le (by positivity))
        (rhoKappaDeriv2_le hδ₀_pos hγ0 x) (rhoKappaDeriv2_nonneg hδ₀_pos hγ0 x)
        zero_le_one).trans_eq (one_mul _)
    let L2 := mulIndicatorL2 ha0 (fun x => x ^ (α / 2) * rhoKappaDeriv2 δ₀ γ x) hL2_m
      (by positivity) hL2_ae
    have hL2 := inner_mulIndicatorL2 ha0 (fun x => x ^ (α / 2) * rhoKappaDeriv2 δ₀ γ x) hL2_m
      (by positivity) hL2_ae
    rw [show (fun t => ∫ x in Set.Ioo a 1, x ^ (α / 2) * (WithLp.fst (U t)).toH1.wDeriv x *
        (WithLp.fst (U t)).toH1.rep x * rhoKappaDeriv2 δ₀ γ x) =
        fun t => ⟪(WithLp.fst (U t)).toH1.wDeriv, L2 ((WithLp.fst (U t)).toH1.val)⟫_ℝ by
      ext t; rw [hL2]; refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_a
        (WithLp.fst (U t)).toH1.rep_ae_eq_val] with x hx; rw [← hx]; ring]
    exact ((hw_cont.inner (L2.continuous.comp_continuousOn hvalE)).integrableOn_compact
      isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint_w_ab : IntegrableOn (fun t => ∫ x in Set.Ioo a (1 - δ₀),
      ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) (timeIoo T) volume := by
    have h1 : IntegrableOn (fun t => ∫ x in Set.Ioo a 1, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2)
        (timeIoo T) volume :=
      (integrableOn_time_mulCont ha0 (continuousOn_const (c := (1 : ℝ)))
        hw_cont hw_cont).congr_fun
        (fun _ _ => setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring) measurableSet_Ioo
    have h2 : IntegrableOn (fun t => ∫ x in Set.Ioo (1 - δ₀) 1,
        ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) (timeIoo T) volume :=
      (integrableOn_time_mulCont (by linarith : 0 < 1 - δ₀)
        (continuousOn_const (c := (1 : ℝ))) hw_cont hw_cont).congr_fun
        (fun _ _ => setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring) measurableSet_Ioo
    exact (h1.sub h2).congr_fun (fun t _ => integral_sq_Ioo_sub _ ha0.le h1δ_gt.le (by linarith))
      measurableSet_Ioo
  have hint_u_ab := integrableOn_time_Ioo_rpow_rep_sq (b := 1 - δ₀) ha0 (by linarith) hU_cont
  have htot := setIntegral_mono_on hint_lhs2.neg
    ((hint_w_ab.const_mul _).add (hint_u_ab.const_mul _)) measurableSet_Ioo hpt
  dsimp only [Pi.neg_apply, Pi.add_apply] at htot
  rw [integral_neg, integral_add (hint_w_ab.const_mul _) (hint_u_ab.const_mul _),
    integral_const_mul, integral_const_mul] at htot
  exact htot

/-- Classical Theorem 2.3 (`arXiv:2209.02108`, lines 617-849): uniform boundary-layer
energy estimate for classical trajectories of the degenerate wave equation. -/
theorem classical_thm2_3 {α ε₀ T : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1) (hT : 0 < T) :
    ∃ C > 0, ∀ {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit},
      ContinuousOn f (Set.Icc 0 T) →
      TauCeti.Semigroups.IsInhomogeneousClassicalSolution
        (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U →
      ∀ ε ∈ Set.Ioc 0 ε₀,
        (1 / ε) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
            ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 ≤
          C * ((∫ t in timeIoo T, ‖f t‖) ^ 2 +
            ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2 + ‖WithLp.snd (U 0)‖ ^ 2) := by
  obtain ⟨C₁, hC₁, hbd_L2⟩ := classical_boundaryDeriv_L2_le hα0 hα2 hT
  have h1ε : 0 < 1 - ε₀ := by linarith
  refine ⟨3 * C₁ + 8 * T / ε₀ + 12 * α * T / (1 - ε₀) + 50 * (1 - ε₀) ^ (-(α / 2)),
    by positivity, fun {U f} hf_cont hsol => ?_⟩
  set C := 3 * C₁ + 8 * T / ε₀ + 12 * α * T / (1 - ε₀) + 50 * (1 - ε₀) ^ (-(α / 2))
  set E₀ := (∫ s in timeIoo T, ‖f s‖) ^ 2 +
    (1 / 2) * (‖WithLp.snd (U 0)‖ ^ 2 + ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2)
  obtain ⟨hE0, hUt, _, _, _⟩ := classical_energy_quad_bounds hα0 hα2 hT hf_cont hsol
  have hU_cont : ContinuousOn U (Set.Icc 0 T) := hsol.continuousOn.mono fun _ h => h.1
  have hw_cont := continuousOn_wDeriv_fst hU_cont
  let H : ℝ → ℝ := fun ε => ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
    ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2
  let G : ℝ → ℝ := fun ε => if ε ≤ 0 then ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2
    else (1 / ε) * H ε
  have hint_H : ∀ ε ∈ Set.Icc 0 ε₀, IntegrableOn (fun t => ∫ x in Set.Ioo (1 - ε) 1,
      ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) (timeIoo T) volume := fun ε hε =>
    (integrableOn_time_mulCont (by linarith [hε.2]) (continuousOn_const (c := (1 : ℝ)))
      hw_cont hw_cont).congr_fun
      (fun _ _ => setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring) measurableSet_Ioo
  obtain ⟨M_lip, hM_lip, hIoo_w2_le, hG_cont⟩ :=
    classical_thm2_3_G_cont hα0 hα2 hε₀0 hε₀1 hT hf_cont hsol
  obtain ⟨δ₀, hδ₀_mem, hδ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hε₀0.le) hG_cont
  have hG_max : G δ₀ ≤ C * E₀ := by
    by_cases hδ₀0 : δ₀ = 0
    · rw [hδ₀0, show G 0 = ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2 by
        simp only [G, le_rfl, ↓reduceIte]]
      have h1 : ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2 ≤ C₁ * E₀ :=
        hbd_L2 hf_cont hsol
      have hC1 : C₁ ≤ C := by
        dsimp only [C]
        have : (0 : ℝ) ≤ 8 * T / ε₀ + 12 * α * T / (1 - ε₀) + 50 * (1 - ε₀) ^ (-(α / 2)) := by
          positivity
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hC1 hE0)
    have hδ₀_pos : 0 < δ₀ := lt_of_le_of_ne hδ₀_mem.1 (Ne.symm hδ₀0)
    by_cases hδ₀_big : ε₀ / 2 ≤ δ₀
    · rw [show G δ₀ = (1 / δ₀) * H δ₀ by simp only [G, not_le.mpr hδ₀_pos, ↓reduceIte]]
      have hH_le : H δ₀ ≤ 4 * T * E₀ := by
        rw [show 4 * T * E₀ = ∫ _t in timeIoo T, (4 * E₀ : ℝ) by
          rw [setIntegral_const_timeIoo hT]; ring]
        refine setIntegral_mono_on (hint_H δ₀ hδ₀_mem) (integrableOn_const_Ioo _)
          measurableSet_Ioo fun t ht =>
            (integral_sq_Ioo_le_norm_sq _ (Set.Ioo_subset_Ioo_left (by linarith [hδ₀_mem.2]))).trans
              (by dsimp only [E₀]; linarith [hUt t (Set.Ioo_subset_Icc_self ht),
                sq_nonneg ‖WithLp.snd (U t)‖])
      have hinv : 1 / δ₀ ≤ 2 / ε₀ := by
        rw [one_div, show 2 / ε₀ = (ε₀ / 2)⁻¹ by field_simp]; exact inv_anti₀ (by linarith) hδ₀_big
      have h1 : (1 / δ₀) * H δ₀ ≤ (8 * T / ε₀) * E₀ :=
        (mul_le_mul hinv hH_le (setIntegral_nonneg measurableSet_Ioo fun _ _ =>
          integral_nonneg fun _ => sq_nonneg _) (by positivity)).trans_eq (by ring)
      have hC2 : 8 * T / ε₀ ≤ C := by
        dsimp only [C]
        have : (0 : ℝ) ≤ 3 * C₁ + 12 * α * T / (1 - ε₀) + 50 * (1 - ε₀) ^ (-(α / 2)) := by
          positivity
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hC2 hE0)
    push Not at hδ₀_big
    set γ := δ₀ / 2; set κ := δ₀ + γ; set a := 1 - κ
    have hγ0 : 0 < γ := by positivity
    have hγδ : γ < δ₀ := by dsimp only [γ]; linarith
    have hκ0 : 0 < κ := by dsimp only [κ]; linarith
    have hκε : κ ≤ ε₀ := by dsimp only [κ, γ]; linarith
    have ha0 : 0 < a := by dsimp only [a]; linarith
    have ha1 : a < 1 := by dsimp only [a]; linarith
    have h1δ_gt : a < 1 - δ₀ := by dsimp only [a, κ]; linarith
    have hsub_a : Set.Ioo a 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
    have hρ'_ac := rhoKappaDeriv_absolutelyContinuous hδ₀_pos hγ0 a
    have hρ'_cont : ContinuousOn (rhoKappaDeriv δ₀ γ) (Set.Icc a 1) :=
      Set.uIcc_of_le ha1.le ▸ hρ'_ac.continuousOn
    have hid := classical_multiplier_identity_2_11 hα0 hα2 ha0 ha1 hT
      (fun x hx => rhoKappa_eq_zero_of_le (by dsimp only [a, κ] at hx; linarith))
      (fun x hx => rhoKappaDeriv_eq_zero_of_le (by dsimp only [a, κ] at hx; linarith))
      (hasDerivAt_rhoKappa hδ₀_pos hγ0) hρ'_ac (deriv_rhoKappaDeriv_ae hδ₀_pos hγ0 a)
      ⟨1 / (δ₀ * γ), fun x _ => by
        rw [abs_of_nonneg (rhoKappaDeriv2_nonneg hδ₀_pos hγ0 x)]
        exact rhoKappaDeriv2_le hδ₀_pos hγ0 x⟩ hf_cont hsol
    have hlhs1 : 2 * G δ₀ ≤ ∫ t in timeIoo T, ∫ x in Set.Ioo a 1,
        2 * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * rhoKappaDeriv δ₀ γ x := by
      rw [show G δ₀ = (1 / δ₀) * H δ₀ by simp only [G, not_le.mpr hδ₀_pos, ↓reduceIte],
        show 2 * ((1 / δ₀) * H δ₀) = ∫ t in timeIoo T,
          (2 / δ₀) * ∫ x in Set.Ioo (1 - δ₀) 1, ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 by
          rw [integral_const_mul]; ring]
      refine setIntegral_mono_on ((hint_H δ₀ hδ₀_mem).const_mul (2 / δ₀))
        (((integrableOn_sq_mul_rho' ha0 hρ'_cont hU_cont).2.const_mul 2).congr
          (ae_of_all _ fun _ => by
            dsimp only; rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring))
        measurableSet_Ioo fun t _ => ?_
      rw [← integral_const_mul]
      calc ∫ x in Set.Ioo (1 - δ₀) 1, (2 / δ₀) * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2
          = ∫ x in Set.Ioo (1 - δ₀) 1,
              2 * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * rhoKappaDeriv δ₀ γ x :=
            setIntegral_congr_fun measurableSet_Ioo fun x hx => by
              rw [rhoKappaDeriv_eq_inv_delta hγ0 hx.1.le]; ring
        _ ≤ ∫ x in Set.Ioo a 1,
              2 * ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 * rhoKappaDeriv δ₀ γ x :=
            setIntegral_mono_set
              (((integrableOn_mul_cont_Ioo hρ'_cont (integrableOn_sq_l2Unit _ hsub_a)).const_mul
                2).congr (ae_of_all _ fun _ => by ring))
              (ae_of_all _ fun x => mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
                (rhoKappaDeriv_nonneg hδ₀_pos hγ0 x))
              (Eventually.of_forall (Set.Ioo_subset_Ioo_left h1δ_gt.le))
    have hI1_le : (1 / γ) * ∫ t in timeIoo T, ∫ x in Set.Ioo a (1 - δ₀),
        ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 ≤ G δ₀ := by
      rw [show ∫ t in timeIoo T, ∫ x in Set.Ioo a (1 - δ₀),
          ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 = H κ - H δ₀ by
        rw [← integral_sub (hint_H κ ⟨hκ0.le, hκε⟩) (hint_H δ₀ hδ₀_mem)]
        exact setIntegral_congr_fun measurableSet_Ioo fun t _ =>
          (integral_sq_Ioo_sub _ ha0.le h1δ_gt.le (by linarith)).symm]
      have hGκ : G κ ≤ G δ₀ := hδ₀_max ⟨hκ0.le, hκε⟩
      have hHκ : H κ = κ * G κ := by
        simp only [G, not_le.mpr hκ0, ↓reduceIte]; field_simp [hκ0.ne']
      have hHδ : H δ₀ = δ₀ * G δ₀ := by
        simp only [G, not_le.mpr hδ₀_pos, ↓reduceIte]; field_simp [hδ₀_pos.ne']
      rw [hHκ, hHδ, one_div]
      calc γ⁻¹ * (κ * G κ - δ₀ * G δ₀) ≤ γ⁻¹ * (κ * G δ₀ - δ₀ * G δ₀) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hγ0.le)
        _ = G δ₀ := by field_simp [hγ0.ne']; dsimp only [κ]; ring
    have hI2_le : (1 / (3 * δ₀ ^ 2 * γ)) * ∫ t in timeIoo T, ∫ x in Set.Ioo a (1 - δ₀),
        x ^ α * ((WithLp.fst (U t)).toH1.rep x) ^ 2 ≤ (19 / 36) * G δ₀ := by
      have h2 := classical_thm2_3_I2_le (G_max := G δ₀) hα0 hα2 hT ha0 hδ₀_pos h1δ_gt hM_lip
        hU_cont (fun t ht {_ _} hx₁ hle hx₂ =>
          hIoo_w2_le t ht (by dsimp only [a] at hx₁; linarith) hle hx₂)
        (fun x hx => by
          have h1x : 0 < 1 - x := by linarith [hx.2]
          have hG1x : G (1 - x) ≤ G δ₀ := hδ₀_max ⟨h1x.le, by dsimp only [a] at hx; linarith [hx.1]⟩
          simpa only [G, H, not_le.mpr h1x, ↓reduceIte, sub_sub_cancel] using hG1x)
      calc (1 / (3 * δ₀ ^ 2 * γ)) * ∫ t in timeIoo T, ∫ x in Set.Ioo a (1 - δ₀),
            x ^ α * ((WithLp.fst (U t)).toH1.rep x) ^ 2
          ≤ (1 / (3 * δ₀ ^ 2 * γ)) * ((((1 - a) ^ 3 - δ₀ ^ 3) / 3) * G δ₀) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (19 / 36) * G δ₀ := by dsimp only [a, κ, γ]; field_simp [hδ₀_pos.ne']; ring
    have hlhs2 : -(∫ t in timeIoo T, ∫ x in Set.Ioo a 1, x ^ (α / 2) *
        (WithLp.fst (U t)).toH1.wDeriv x * (WithLp.fst (U t)).toH1.rep x *
        rhoKappaDeriv2 δ₀ γ x) ≤ (23 / 18) * G δ₀ := by
      have h2 := classical_thm2_3_lhs2_le hα0 hα2 hδ₀_pos hγ0 ha0 hU_cont
      have h1 : (3 / (4 * γ)) * ∫ t in timeIoo T, ∫ x in Set.Ioo a (1 - δ₀),
          ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 ≤ (3 / 4) * G δ₀ := by
        rw [show (3 / (4 * γ)) * ∫ t in timeIoo T, ∫ x in Set.Ioo a (1 - δ₀),
            ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2 = (3 / 4) * ((1 / γ) * ∫ t in timeIoo T,
              ∫ x in Set.Ioo a (1 - δ₀), ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2) by ring]
        linarith
      change _ ≤ _ at h2; linarith
    have hrhs := classical_thm2_3_rhs_bound hα0 hα2 hε₀0 hε₀1 hT hδ₀_pos hγ0 hγδ hκε hf_cont hsol
      (hbd_L2 hf_cont hsol)
    have hG_nn : 0 ≤ G δ₀ := by
      simp only [G, not_le.mpr hδ₀_pos, ↓reduceIte]
      exact mul_nonneg (one_div_nonneg.mpr hδ₀_pos.le)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    have hC_ge : 3 * C₁ + 12 * α * T / (1 - ε₀) + 50 * (1 - ε₀) ^ (-(α / 2)) ≤ C := by
      dsimp only [C]
      have : (0 : ℝ) ≤ 8 * T / ε₀ := by positivity
      linarith
    have hcomb : (13 / 18) * G δ₀ ≤
        ((3 / 2) * C₁ + 6 * α * T / (1 - ε₀) + 25 * (1 - ε₀) ^ (-(α / 2))) * E₀ := by
      change _ ≤ _ * E₀ at hrhs; linarith
    have hCE : (3 * C₁ + 12 * α * T / (1 - ε₀) + 50 * (1 - ε₀) ^ (-(α / 2))) * E₀ ≤ C * E₀ :=
      mul_le_mul_of_nonneg_right hC_ge hE0
    have hhalf : ((3 / 2) * C₁ + 6 * α * T / (1 - ε₀) + 25 * (1 - ε₀) ^ (-(α / 2))) * E₀ =
        (1 / 2) * ((3 * C₁ + 12 * α * T / (1 - ε₀) + 50 * (1 - ε₀) ^ (-(α / 2))) * E₀) := by ring
    linarith
  intro ε hε
  have hE_le : E₀ ≤ (∫ t in timeIoo T, ‖f t‖) ^ 2 +
      ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2 + ‖WithLp.snd (U 0)‖ ^ 2 := by
    dsimp only [E₀]; linarith [sq_nonneg ‖WithLp.snd (U 0)‖,
      sq_nonneg ‖(WithLp.fst (U 0)).toH1.wDeriv‖]
  have hGε : G ε ≤ G δ₀ := hδ₀_max ⟨hε.1.le, hε.2⟩
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  calc (1 / ε) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
        ((WithLp.fst (U t)).toH1.wDeriv x) ^ 2
      = G ε := by simp only [G, H, not_le.mpr hε.1, ↓reduceIte]
    _ ≤ C * E₀ := hGε.trans hG_max
    _ ≤ C * ((∫ t in timeIoo T, ‖f t‖) ^ 2 +
          ‖(WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2 + ‖WithLp.snd (U 0)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hE_le hC0

end Papers.arxiv_2209_02108
