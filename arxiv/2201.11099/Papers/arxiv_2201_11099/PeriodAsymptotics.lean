module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the behavior of
   multidimensional axisymmetric solutions of the repulsive Euler-Poisson equations",
   arXiv:2201.11099, https://arxiv.org/abs/2201.11099, DOI:
   https://doi.org/10.1016/j.physd.2022.133578. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2201_11099.Characteristics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Constant Periods (`d = 1, 4`), Small-Amplitude Asymptotics, and High-Amplitude Limit

Formalization of Lemma 4 (`\label{L4}`, `\eqref{T_per}`) and high-amplitude limit (`T → π * √d`
as `G_+ → (1 / d)⁻`) from Section 2 of Olga S. Rozanova (`arXiv:2201.11099v2`).
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2201_11099

public noncomputable section

/-! ### 1. Exact Energy Turning Points and `energyPeriod` -/

theorem existsUnique_newtonRootNeg {d : ℕ} (hd : 2 ≤ d) {E : ℝ} (hE : 0 < E) :
    ∃! s : ℝ, s ∈ Ioo 0 1 ∧ newtonPotential d s = E := by
  have hd1 := Nat.one_le_of_lt hd
  obtain ⟨a, ha, hge⟩ := (eventually_and.mpr ⟨Ioo_mem_nhdsGT zero_lt_one,
    (tendsto_newtonPotential_zero hd).eventually (eventually_ge_atTop E)⟩).exists
  obtain ⟨s, hm, heq⟩ := intermediate_value_Icc' ha.2.le ((continuousOn_newtonPotential hd1).mono
    fun _ hx ↦ ha.1.trans_le hx.1) ⟨by rw [newtonPotential_one]; exact hE.le, hge⟩
  have h1 : s < 1 := lt_of_le_of_ne hm.2 fun h ↦ by rw [h, newtonPotential_one] at heq; linarith
  exact ⟨s, ⟨⟨ha.1.trans_le hm.1, h1⟩, heq⟩, fun _ ⟨hs', hse⟩ ↦ (strictAntiOn_newtonPotential_Ioc
    hd1).injOn ⟨hs'.1, hs'.2.le⟩ ⟨ha.1.trans_le hm.1, h1.le⟩ (hse.trans heq.symm)⟩

theorem existsUnique_newtonRootPos {d : ℕ} (hd : 2 ≤ d) {E : ℝ} (hE : 0 < E) :
    ∃! s : ℝ, 1 < s ∧ newtonPotential d s = E := by
  have hd1 := Nat.one_le_of_lt hd
  obtain ⟨B, hB, hge⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    ((tendsto_newtonPotential_atTop hd).eventually (eventually_ge_atTop E))).exists
  obtain ⟨s, hm, heq⟩ := intermediate_value_Icc hB.le ((continuousOn_newtonPotential hd1).mono
    fun _ hx ↦ zero_lt_one.trans_le hx.1) ⟨by rw [newtonPotential_one]; exact hE.le, hge⟩
  have h1 : 1 < s := lt_of_le_of_ne hm.1 fun h ↦ by rw [← h, newtonPotential_one] at heq; linarith
  exact ⟨s, ⟨h1, heq⟩, fun _ ⟨hs', hse⟩ ↦
    (strictMonoOn_newtonPotential_Ici hd1).injOn hs'.le h1.le (hse.trans heq.symm)⟩

/-- Left turning point `s_- ∈ (0, 1)` solving `newtonPotential d s = E` (`1` if `E ≤ 0`). -/
def newtonRootNeg (d : ℕ) (E : ℝ) : ℝ := by
  classical exact if h : 2 ≤ d ∧ 0 < E then (existsUnique_newtonRootNeg h.1 h.2).choose else 1
theorem newtonRootNeg_def (d : ℕ) (E : ℝ) [Decidable (2 ≤ d ∧ 0 < E)] : newtonRootNeg d E =
    if h : 2 ≤ d ∧ 0 < E then (existsUnique_newtonRootNeg h.1 h.2).choose else 1 := by
  dsimp [newtonRootNeg]; convert rfl
/-- Right turning point `s_+ ∈ (1, ∞)` solving `newtonPotential d s = E` (`1` if `E ≤ 0`). -/
def newtonRootPos (d : ℕ) (E : ℝ) : ℝ := by
  classical exact if h : 2 ≤ d ∧ 0 < E then (existsUnique_newtonRootPos h.1 h.2).choose else 1
theorem newtonRootPos_def (d : ℕ) (E : ℝ) [Decidable (2 ≤ d ∧ 0 < E)] : newtonRootPos d E =
    if h : 2 ≤ d ∧ 0 < E then (existsUnique_newtonRootPos h.1 h.2).choose else 1 := by
  dsimp [newtonRootPos]; convert rfl
theorem newtonRootNeg_spec {d : ℕ} (hd : 2 ≤ d) {E : ℝ} (hE : 0 < E) :
    newtonRootNeg d E ∈ Ioo 0 1 ∧ newtonPotential d (newtonRootNeg d E) = E := by
  classical rw [newtonRootNeg_def, dite_eq_left ⟨hd, hE⟩]
  exact (existsUnique_newtonRootNeg hd hE).choose_spec.1
theorem newtonRootPos_spec {d : ℕ} (hd : 2 ≤ d) {E : ℝ} (hE : 0 < E) :
    1 < newtonRootPos d E ∧ newtonPotential d (newtonRootPos d E) = E := by
  classical rw [newtonRootPos_def, dite_eq_left ⟨hd, hE⟩]
  exact (existsUnique_newtonRootPos hd hE).choose_spec.1
theorem newtonRootNeg_eq_of_eq {d : ℕ} (hd : 2 ≤ d) {E s : ℝ} (hE : 0 < E)
    (hs : s ∈ Ioo 0 1) (hpot : newtonPotential d s = E) : newtonRootNeg d E = s := by
  classical rw [newtonRootNeg_def, dite_eq_left ⟨hd, hE⟩]
  exact ((existsUnique_newtonRootNeg hd hE).choose_spec.2 s ⟨hs, hpot⟩).symm
theorem newtonRootPos_eq_of_eq {d : ℕ} (hd : 2 ≤ d) {E s : ℝ} (hE : 0 < E)
    (hs : 1 < s) (hpot : newtonPotential d s = E) : newtonRootPos d E = s := by
  classical rw [newtonRootPos_def, dite_eq_left ⟨hd, hE⟩]
  exact ((existsUnique_newtonRootPos hd hE).choose_spec.2 s ⟨hs, hpot⟩).symm
theorem newtonCoord_charRootNeg {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / (d : ℝ))
    (hne : (G₀, F₀) ≠ (0, 0)) :
    newtonCoord d (charRootNeg d G₀ F₀) = newtonRootNeg d (charEnergy d G₀ F₀) := by
  have hd1 := Nat.one_le_of_lt hd; have hsp := charRootNeg_spec hd hG₀ hne
  have hlt := hsp.1.trans (div_pos zero_lt_one (Nat.cast_pos.mpr hd1))
  refine (newtonRootNeg_eq_of_eq hd (charEnergy_pos_of_ne_zero hd1 hG₀ hne)
    ⟨newtonCoord_pos hd1 hlt, (newtonCoord_lt_one_iff hd1 hlt).mpr hsp.1⟩ ?_).symm
  simpa [charEnergy_def] using hsp.2
theorem newtonCoord_charRootPos {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / (d : ℝ))
    (hne : (G₀, F₀) ≠ (0, 0)) :
    newtonCoord d (charRootPos d G₀ F₀) = newtonRootPos d (charEnergy d G₀ F₀) := by
  have hd1 := Nat.one_le_of_lt hd; have hsp := charRootPos_spec hd hG₀ hne
  refine (newtonRootPos_eq_of_eq hd (charEnergy_pos_of_ne_zero hd1 hG₀ hne)
    ((one_lt_newtonCoord_iff hd1 hsp.2.1).mpr hsp.1) ?_).symm
  simpa [charEnergy_def] using hsp.2.2
/-- Energy-parametrized oscillation period `T(E)` (`2 * π` for `E ≤ 0`). -/
def energyPeriod (d : ℕ) (E : ℝ) : ℝ := by
  classical exact if 0 < E then 2 * ∫ s in newtonRootNeg d E..newtonRootPos d E,
    (Real.sqrt (2 * E - 2 * newtonPotential d s))⁻¹ else 2 * Real.pi
theorem energyPeriod_def (d : ℕ) (E : ℝ) [Decidable (0 < E)] : energyPeriod d E =
    if 0 < E then 2 * ∫ s in newtonRootNeg d E..newtonRootPos d E,
      (Real.sqrt (2 * E - 2 * newtonPotential d s))⁻¹ else 2 * Real.pi := by
  dsimp [energyPeriod]; convert rfl
@[simp, grind =] theorem energyPeriod_zero (d : ℕ) : energyPeriod d 0 = 2 * Real.pi := by
  classical simp [energyPeriod_def]
theorem energyPeriod_of_pos {d : ℕ} {E : ℝ} (hE : 0 < E) : energyPeriod d E = 2 *
    ∫ s in newtonRootNeg d E..newtonRootPos d E,
      (Real.sqrt (2 * E - 2 * newtonPotential d s))⁻¹ := by
  classical rw [energyPeriod_def, ite_eq_left_iff.mpr fun h ↦ absurd hE h]
theorem charTrajectoryPeriod_eq_energyPeriod {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ}
    (hG₀ : G₀ < 1 / (d : ℝ)) :
    charTrajectoryPeriod d G₀ F₀ = energyPeriod d (charEnergy d G₀ F₀) := by
  classical by_cases hne : (G₀, F₀) = (0, 0)
  · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩
    rw [charTrajectoryPeriod_zero, charEnergy_zero, energyPeriod_zero]
  · rw [charTrajectoryPeriod_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hd, hG₀, hne⟩ h,
      energyPeriod_of_pos (charEnergy_pos_of_ne_zero (Nat.one_le_of_lt hd) hG₀ hne),
      newtonCoord_charRootNeg hd hG₀ hne, newtonCoord_charRootPos hd hG₀ hne]
theorem ampPeriod_eq_energyPeriod {d : ℕ} (hd : 2 ≤ d) {Gp : ℝ} (hGp : Gp < 1 / (d : ℝ)) :
    ampPeriod d Gp = energyPeriod d (charEnergy d Gp 0) := by
  rw [ampPeriod_def, charTrajectoryPeriod_eq_energyPeriod hd hGp]

/-! ### 2. Exact Constant Period `2 * π` for `d = 1` and `d = 4` (Lemma 4, Part 1) -/

private lemma harmonic_pair_deriv (c₀ a b t : ℝ) :
    HasDerivAt (fun τ ↦ c₀ + a * Real.cos τ + b * Real.sin τ) (-a * Real.sin t + b * Real.cos t) t
      ∧ HasDerivAt (fun τ ↦ -a * Real.sin τ + b * Real.cos τ)
        (c₀ - (c₀ + a * Real.cos t + b * Real.sin t)) t :=
  ⟨(((hasDerivAt_const t c₀).fun_add ((Real.hasDerivAt_cos t).const_mul a)).fun_add
      ((Real.hasDerivAt_sin t).const_mul b)).congr_deriv (by ring),
   (((Real.hasDerivAt_sin t).const_mul (-a)).fun_add
      ((Real.hasDerivAt_cos t).const_mul b)).congr_deriv (by ring)⟩

private lemma harmonic_ode_sol {w v : ℝ → ℝ} (c₀ : ℝ) (hw : ∀ t, HasDerivAt w (v t) t)
    (hv : ∀ t, HasDerivAt v (c₀ - w t) t) (t : ℝ) :
    w t = c₀ + (w 0 - c₀) * Real.cos t + v 0 * Real.sin t ∧
      v t = -(w 0 - c₀) * Real.sin t + v 0 * Real.cos t := by
  let we := fun τ ↦ c₀ + (w 0 - c₀) * Real.cos τ + v 0 * Real.sin τ
  let ve := fun τ ↦ -(w 0 - c₀) * Real.sin τ + v 0 * Real.cos τ
  have hW (τ : ℝ) : HasDerivAt (fun τ ↦ (w τ - we τ) ^ 2 + (v τ - ve τ) ^ 2) 0 τ :=
    ((((hw τ).fun_sub (harmonic_pair_deriv c₀ _ _ τ).1).pow 2).fun_add
      (((hv τ).fun_sub (harmonic_pair_deriv c₀ _ _ τ).2).pow 2)).congr_deriv (by ring)
  have ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp <|
    (is_const_of_deriv_eq_zero (fun τ ↦ (hW τ).differentiableAt)
      (fun τ ↦ (hW τ).deriv) t 0).trans (by simp [we, ve])
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩

private lemma harmonic_least_period {A B c₀ P : ℝ} (hAB : A ^ 2 + B ^ 2 ≠ 0) (hP : 0 < P)
    (hper : Function.Periodic (fun t ↦ c₀ + A * Real.cos t + B * Real.sin t) P) :
    2 * Real.pi ≤ P ∧ ∃ n : ℕ, 0 < n ∧ P = (n : ℝ) * (2 * Real.pi) := by
  have h0 : A * Real.cos P + B * Real.sin P = A := by simpa [add_assoc] using hper 0
  have hpi : -A * Real.sin P + B * Real.cos P = B := by
    have := hper (Real.pi / 2); simp only [add_comm _ P, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_two] at this; linarith
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff P).mp
    (mul_left_cancel₀ hAB (by linear_combination A * h0 + B * hpi))
  have hkpos : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by exact_mod_cast hkpos.le : (0 : ℤ) ≤ k)
  have h1 : 0 < n := by exact_mod_cast hkpos
  have : (1 : ℝ) ≤ n := by exact_mod_cast h1
  push_cast at hk; exact ⟨by nlinarith [Real.pi_pos], n, h1, hk.symm⟩

/-- Existence of a global `d = 1` characteristic solution for `G₀ < 1`, `F₀^2 + 2G₀ - 1 < 0`. -/
theorem exists_isCharSol_dim_one {G₀ F₀ : ℝ} (hG₀ : G₀ < 1) (hneg : F₀ ^ 2 + 2 * G₀ - 1 < 0) :
    ∃ G F : ℝ → ℝ, IsCharSol 1 G F ∧ G 0 = G₀ ∧ F 0 = F₀ := by
  let s₀ := (1 - G₀)⁻¹; let v₀ := F₀ * s₀; have hs₀ : 0 < s₀ := inv_pos.mpr (by linarith)
  let s := fun t ↦ 1 + (s₀ - 1) * Real.cos t + v₀ * Real.sin t
  let v := fun t ↦ -(s₀ - 1) * Real.sin t + v₀ * Real.cos t
  have hid : (s₀ - 1) ^ 2 + v₀ ^ 2 < 1 := by
    have : (s₀ - 1) ^ 2 + v₀ ^ 2 - 1 = (F₀ ^ 2 + 2 * G₀ - 1) / (1 - G₀) ^ 2 := by
      dsimp [s₀, v₀]; field_simp [(by linarith : 1 - G₀ ≠ 0)]; ring
    linarith [div_neg_of_neg_of_pos hneg (sq_pos_of_pos (by linarith : 0 < 1 - G₀))]
  have hs_pos (t : ℝ) : 0 < s t := by
    by_contra hle; dsimp [s] at hle
    nlinarith [sq_nonneg ((s₀ - 1) * Real.cos t + v₀ * Real.sin t),
      sq_nonneg ((s₀ - 1) * Real.sin t - v₀ * Real.cos t), Real.cos_sq_add_sin_sq t]
  obtain ⟨hsol, _⟩ := isCharSolOn_of_newton (d := 1) le_rfl (I := univ) (fun t _ ↦ hs_pos t)
    (fun t _ ↦ (harmonic_pair_deriv 1 (s₀ - 1) v₀ t).1.hasDerivWithinAt)
    (fun t _ ↦ ((harmonic_pair_deriv 1 (s₀ - 1) v₀ t).2.congr_deriv
      (by rw [newtonForceNeg_def]; norm_num [s])).hasDerivWithinAt)
  exact ⟨fun t ↦ invNewtonCoord 1 (s t), fun t ↦ v t / s t, (isCharSolOn_univ_iff 1 _ _).mp hsol,
    by simp [invNewtonCoord_def, s, s₀], by simp [s, v, s₀, v₀]; field_simp [hs₀.ne']⟩

private lemma dim_one_newton_data {G F : ℝ → ℝ} (hsol : IsCharSol 1 G F) (hG₀ : G 0 < 1) :
    let s := fun t ↦ newtonCoord 1 (G t); let v := fun t ↦ F t * s t
    (∀ t, G t < 1) ∧ (∀ t, 0 < s t) ∧ (∀ t, HasDerivAt s (v t) t) ∧
      (∀ t, HasDerivAt v (1 - s t) t) := by
  have hlt (t : ℝ) : G t < 1 := by simpa using (lt_inv_dim_iff_of_isCharSolOn (d := 1) le_rfl
    convex_univ (hsol.isCharSolOn univ) (mem_univ 0) (mem_univ t)).mpr (by simpa using hG₀)
  have hn := newton_of_isCharSolOn (d := 1) le_rfl (hsol.isCharSolOn univ)
    fun t _ ↦ by simpa using hlt t
  exact ⟨hlt, fun t ↦ (hn t trivial).1, fun t ↦ by simpa using (hn t trivial).2.1,
    fun t ↦ by simpa [newtonForceNeg_def] using (hn t trivial).2.2⟩

/-- **Lemma 4 (`\label{L4}`), `d = 1` periodicity**. -/
theorem periodic_isCharSol_dim_one {G F : ℝ → ℝ} (hsol : IsCharSol 1 G F) (hG₀ : G 0 < 1)
    (_hneg : F 0 ^ 2 + 2 * G 0 - 1 < 0) :
    Function.Periodic (fun t ↦ (G t, F t)) (2 * Real.pi) := by
  obtain ⟨hlt, hs_pos, hs_d, hv_d⟩ := dim_one_newton_data hsol hG₀
  set s := fun t ↦ newtonCoord 1 (G t); set v := fun t ↦ F t * s t; intro t
  have htp := harmonic_ode_sol 1 hs_d hv_d (t + 2 * Real.pi)
  have ht := harmonic_ode_sol 1 hs_d hv_d t; rw [Real.cos_add_two_pi, Real.sin_add_two_pi] at htp
  have hs_eq : s (t + 2 * Real.pi) = s t := htp.1.trans ht.1.symm
  exact Prod.ext ((strictMonoOn_newtonCoord le_rfl).injOn (by simpa using hlt _)
    (by simpa using hlt t) hs_eq)
    (mul_right_cancel₀ (hs_pos t).ne' (by simpa [v, hs_eq] using htp.2.trans ht.2.symm))

/-- **Lemma 4 (`\label{L4}`), `d = 1` least period**. -/
theorem least_period_isCharSol_dim_one {G F : ℝ → ℝ} (hsol : IsCharSol 1 G F) (hG₀ : G 0 < 1)
    (hne : (G 0, F 0) ≠ (0, 0)) {P : ℝ} (hP : 0 < P)
    (hper : Function.Periodic (fun t ↦ (G t, F t)) P) :
    2 * Real.pi ≤ P ∧ ∃ n : ℕ, 0 < n ∧ P = (n : ℝ) * (2 * Real.pi) := by
  obtain ⟨_, _, hs_d, hv_d⟩ := dim_one_newton_data hsol hG₀
  set s := fun t ↦ newtonCoord 1 (G t); set v := fun t ↦ F t * s t
  have hs_per : Function.Periodic s P := fun t ↦ by
    have hG := congrArg Prod.fst (hper t); dsimp [s] at hG ⊢; rw [hG]
  rw [show s = fun t ↦ 1 + (s 0 - 1) * Real.cos t + v 0 * Real.sin t from
    funext fun t ↦ (harmonic_ode_sol 1 hs_d hv_d t).1] at hs_per
  have hAB : (s 0 - 1) ^ 2 + v 0 ^ 2 ≠ 0 := fun h0 ↦ by
    have hs1 : s 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0)]))
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (s 0 - 1)])
    have hG0 : G 0 = 0 := by
      simpa [s, invNewtonCoord_newtonCoord le_rfl (by simpa using hG₀), invNewtonCoord_one] using
        congrArg (invNewtonCoord 1) hs1
    dsimp [v] at hv0; rw [hs1, mul_one] at hv0; exact hne (Prod.ext hG0 hv0)
  exact harmonic_least_period hAB hP hs_per

private lemma dim_four_quad_ode {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / 4) :
    let E := charEnergy 4 G₀ F₀; let s := fun t ↦ newtonCoord 4 (charTraj 4 G₀ F₀ t).1
    let v := fun t ↦ (charTraj 4 G₀ F₀ t).2 * s t
    let A := s 0 ^ 2 - (4 * E + 1); let B := 2 * s 0 * v 0
    (∀ t, s t ^ 2 = (4 * E + 1) + A * Real.cos t + B * Real.sin t) ∧
      (∀ t, 2 * s t * v t = -A * Real.sin t + B * Real.cos t) ∧
      A ^ 2 + B ^ 2 = 16 * E ^ 2 + 8 * E := by
  set E := charEnergy 4 G₀ F₀; set s := fun t ↦ newtonCoord 4 (charTraj 4 G₀ F₀ t).1
  set v := fun t ↦ (charTraj 4 G₀ F₀ t).2 * s t
  have hn := newton_of_isCharSolOn (by decide : 1 ≤ 4)
    ((isCharSol_charTraj (by decide : 2 ≤ 4) (F₀ := F₀) hG₀).isCharSolOn univ)
    fun t _ ↦ charTraj_fst_lt (by decide) hG₀ t
  have hE (t : ℝ) : 2 * v t ^ 2 = 4 * E + 1 - s t ^ 2 / 2 - (s t ^ 2)⁻¹ / 2 := by
    have ht := charEnergy_charTraj (by decide : 2 ≤ 4) (F₀ := F₀) hG₀ t
    rw [charEnergy_def, newtonPotential_of_ne_two (by decide)] at ht
    norm_num [show (2 - (4 : ℤ) : ℤ) = -2 by rfl] at ht; linarith
  have hu_d (t : ℝ) : HasDerivAt (fun t ↦ s t ^ 2) (2 * s t * v t) t :=
    ((by simpa using (hn t trivial).2.1 : HasDerivAt s (v t) t).pow 2).congr_deriv (by ring)
  have hu'_d (t : ℝ) : HasDerivAt (fun t ↦ 2 * s t * v t) ((4 * E + 1) - s t ^ 2) t := by
    refine (((by simpa using (hn t trivial).2.1 : HasDerivAt s (v t) t).const_mul 2).mul
      (by simpa using (hn t trivial).2.2 : HasDerivAt v (-newtonForceNeg 4 (s t)) t)).congr_deriv ?_
    rw [newtonForceNeg_def, show (1 - ((4 : ℕ) : ℤ)) = -3 by rfl, zpow_neg]; norm_cast
    have : 2 * s t * (-((s t - (s t ^ 3)⁻¹) / (4 : ℝ))) = -(s t ^ 2 - (s t ^ 2)⁻¹) / 2 := by
      field_simp [(hn t trivial).1.ne']; ring
    linarith [hE t]
  exact ⟨fun t ↦ (harmonic_ode_sol _ hu_d hu'_d t).1,
    fun t ↦ (harmonic_ode_sol _ hu_d hu'_d t).2, by
    rw [show (2 * s 0 * v 0) ^ 2 = 2 * s 0 ^ 2 * (2 * v 0 ^ 2) by ring, hE 0]
    linear_combination -(mul_inv_cancel₀ (pow_ne_zero 2 (hn 0 trivial).1.ne'))⟩

/-- **Lemma 4 (`\label{L4}`), `d = 4` periodicity**. -/
theorem periodic_charTraj_dim_four {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / 4) :
    Function.Periodic (charTraj 4 G₀ F₀) (2 * Real.pi) := by
  have hlt : G₀ < 1 / ((4 : ℕ) : ℝ) := by simpa using hG₀
  obtain ⟨hu, hu', _⟩ := dim_four_quad_ode hG₀
  set s := fun t ↦ newtonCoord 4 (charTraj 4 G₀ F₀ t).1
  set v := fun t ↦ (charTraj 4 G₀ F₀ t).2 * s t
  have hs_pos (t : ℝ) : 0 < s t := newtonCoord_pos (by decide) (charTraj_fst_lt (by decide) hlt t)
  intro t
  have hs_eq : s (t + 2 * Real.pi) = s t := by
    have := congrArg Real.sqrt ((hu (t + 2 * Real.pi)).trans
      (by rw [Real.cos_add_two_pi, Real.sin_add_two_pi, ← hu t]))
    rwa [Real.sqrt_sq (hs_pos _).le, Real.sqrt_sq (hs_pos t).le] at this
  have hu'_eq := (hu' (t + 2 * Real.pi)).trans
    (by rw [Real.cos_add_two_pi, Real.sin_add_two_pi, ← hu' t])
  rw [hs_eq] at hu'_eq
  exact Prod.ext ((strictMonoOn_newtonCoord (by decide : 1 ≤ 4)).injOn
    (charTraj_fst_lt (by decide) hlt _) (charTraj_fst_lt (by decide) hlt t) hs_eq)
    (mul_right_cancel₀ (hs_pos t).ne' (by
      simpa [v, hs_eq] using mul_left_cancel₀ (mul_ne_zero two_ne_zero (hs_pos t).ne') hu'_eq))

/-- **Lemma 4 (`\label{L4}`), `d = 4` exact trajectory period**. -/
theorem charTrajectoryPeriod_dim_four {G₀ F₀ : ℝ} (hG₀ : G₀ < 1 / 4) :
    charTrajectoryPeriod 4 G₀ F₀ = 2 * Real.pi := by
  have hlt : G₀ < 1 / ((4 : ℕ) : ℝ) := by simpa using hG₀
  by_cases hne : (G₀, F₀) = (0, 0)
  · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩; exact charTrajectoryPeriod_zero 4
  · obtain ⟨hu, _, hamp⟩ := dim_four_quad_ode hG₀; set E := charEnergy 4 G₀ F₀
    set s0 := newtonCoord 4 (charTraj 4 G₀ F₀ 0).1; set v0 := (charTraj 4 G₀ F₀ 0).2 * s0
    have hu_per : Function.Periodic (fun t ↦ 4 * E + 1 + (s0 ^ 2 - (4 * E + 1)) * Real.cos t +
        (2 * s0 * v0) * Real.sin t) (charTrajectoryPeriod 4 G₀ F₀) := fun t ↦ by
      have h1 := hu (t + charTrajectoryPeriod 4 G₀ F₀); have h2 := hu t; dsimp only at h1 h2 ⊢
      rw [← h1, ← h2, periodic_charTraj (by decide : 2 ≤ 4) (F₀ := F₀) hlt t]
    have hE_pos := charEnergy_pos_of_ne_zero (by decide) hlt hne
    have hAB : (s0 ^ 2 - (4 * E + 1)) ^ 2 + (2 * s0 * v0) ^ 2 ≠ 0 := by rw [hamp]; positivity
    linarith [(least_period_charTraj (by decide) hlt hne (by positivity)
        (periodic_charTraj_dim_four (F₀ := F₀) hG₀)).1,
      (harmonic_least_period hAB
        (charTrajectoryPeriod_pos (by decide : 2 ≤ 4) (F₀ := F₀) hlt) hu_per).1]

/-- **Lemma 4 (`\label{L4}`), `d = 4` energy period**. -/
theorem energyPeriod_dim_four (E : ℝ) : energyPeriod 4 E = 2 * Real.pi := by
  by_cases hE : 0 < E
  · have hs_pos := zero_lt_one.trans (newtonRootPos_spec (by decide : 2 ≤ 4) hE).1
    let Gp := invNewtonCoord 4 (newtonRootPos 4 E)
    have hGp : Gp < 1 / 4 := by simpa using invNewtonCoord_lt_inv_dim (by decide : 1 ≤ 4) hs_pos
    have hE_eq : charEnergy 4 Gp 0 = E := by
      simpa [Gp, charEnergy_def, newtonCoord_invNewtonCoord (by decide : 1 ≤ 4) hs_pos] using
        (newtonRootPos_spec (by decide : 2 ≤ 4) hE).2
    rw [← hE_eq, ← charTrajectoryPeriod_eq_energyPeriod (by decide) (by simpa using hGp)]
    exact charTrajectoryPeriod_dim_four hGp
  · classical rw [energyPeriod_def, ite_eq_right_iff.mpr fun h ↦ absurd h hE]

/-- **Lemma 4 (`\label{L4}`), `d = 4` amplitude period**. -/
theorem ampPeriod_dim_four {Gp : ℝ} (hGp : Gp < 1 / 4) : ampPeriod 4 Gp = 2 * Real.pi := by
  rw [ampPeriod_def, charTrajectoryPeriod_dim_four hGp]

/-! ### 3. Analytic Potential Normalization `potShape`, Smooth Coordinate `potXi`/`potPsi` -/

/-- Analytic shape factor `h_d(s)` satisfying `2 * newtonPotential d s = (s - 1) ^ 2 * h_d(s)`. -/
def potShape (d : ℕ) (s : ℝ) : ℝ := (2 / (d : ℝ)) * ∫ u in (0 : ℝ)..1,
  (1 - u) * (1 + ((d : ℝ) - 1) * (1 + u * (s - 1)) ^ (-(d : ℤ)))
theorem potShape_def (d : ℕ) (s : ℝ) : potShape d s = (2 / (d : ℝ)) * ∫ u in (0 : ℝ)..1,
    (1 - u) * (1 + ((d : ℝ) - 1) * (1 + u * (s - 1)) ^ (-(d : ℤ))) := by rfl
private lemma potShape_arg_pos {s u : ℝ} (hs : 0 < s) (hu : u ∈ Icc 0 1) :
    0 < 1 + u * (s - 1) := by
  rw [show 1 + u * (s - 1) = (1 - u) + u * s by ring]
  rcases eq_or_lt_of_le hu.1 with rfl | h <;> nlinarith [hu.2]
private lemma continuousOn_potShape_integrand (d : ℕ) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun u ↦ (1 - u) * (1 + ((d : ℝ) - 1) * (1 + u * (s - 1)) ^ (-(d : ℤ))))
      (Icc 0 1) :=
  (continuousOn_const.sub continuousOn_id).mul (continuousOn_const.add
    (continuousOn_const.mul (ContinuousOn.zpow₀ (by fun_prop) _ fun _ hu ↦
      Or.inl (potShape_arg_pos hs hu).ne')))
private lemma integral_one_sub : ∫ u in (0 : ℝ)..1, (1 - u) = 1 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const (Continuous.intervalIntegrable
    (by fun_prop) 0 1), intervalIntegral.integral_const, integral_id]; norm_num
@[simp, grind =] theorem potShape_one {d : ℕ} (hd : 1 ≤ d) : potShape d 1 = 1 := by
  have h : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [potShape_def, show ∫ u in (0 : ℝ)..1, (1 - u) * (1 + ((d : ℝ) - 1) * (1 + u * (1 - 1)) ^
      (-(d : ℤ))) = (d : ℝ) * ∫ u in (0 : ℝ)..1, (1 - u) by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp; ring, integral_one_sub]
  field_simp [h]

theorem two_mul_newtonPotential_eq_potShape {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    2 * newtonPotential d s = (s - 1) ^ 2 * potShape d s := by
  let g (u : ℝ) := 1 + u * (s - 1)
  let H (u : ℝ) := 2 * newtonPotential d (g u) + (1 - u) * (s - 1) * (2 * newtonForceNeg d (g u))
  let f (u : ℝ) := (s - 1) ^ 2 * ((2 / (d : ℝ)) *
    ((1 - u) * (1 + ((d : ℝ) - 1) * g u ^ (-(d : ℤ)))))
  have hHd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt H (f u) u := fun u hu ↦ by
    have hg := potShape_arg_pos hs (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hu)
    have hgd : HasDerivAt g (s - 1) u :=
      ((hasDerivAt_const u 1).add ((hasDerivAt_id u).mul_const (s - 1))).congr_deriv (by ring)
    have hV2 : HasDerivAt (fun x ↦ 2 * newtonForceNeg d x)
        ((2 / (d : ℝ)) * (1 + ((d : ℝ) - 1) * g u ^ (-(d : ℤ)))) (g u) := by
      rw [show (fun x ↦ 2 * newtonForceNeg d x) = fun x ↦ (2 / (d : ℝ)) * (x - x ^ (1 - (d : ℤ)))
        from funext fun x ↦ by rw [newtonForceNeg_def]; ring]
      exact (((hasDerivAt_id _).sub (hasDerivAt_zpow _ _ (Or.inl hg.ne'))).const_mul _).congr_deriv
        (by rw [show (1 - (d : ℤ) - 1 : ℤ) = -(d : ℤ) by omega]; push_cast; ring)
    exact ((((hasDerivAt_newtonPotential hd hg).const_mul 2).comp u hgd).fun_add
      ((((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).mul_const (s - 1)).fun_mul
        (hV2.comp u hgd))).congr_deriv (by dsimp [Function.comp_def, f]; ring)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hHd
    ((continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_potShape_integrand d hs))).intervalIntegrable_of_Icc zero_le_one)
  rw [show H 1 = 2 * newtonPotential d s by simp [H, g],
    show H 0 = 0 by simp [H, g], sub_zero] at hi
  rw [← hi, potShape_def, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem potShape_pos {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) : 0 < potShape d s := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hle : ∫ u in (0 : ℝ)..1, (1 - u) ≤
      ∫ u in (0 : ℝ)..1, (1 - u) * (1 + ((d : ℝ) - 1) * (1 + u * (s - 1)) ^ (-(d : ℤ))) :=
    intervalIntegral.integral_mono_on zero_le_one ((continuous_const.sub
      continuous_id).intervalIntegrable _ _)
      ((continuousOn_potShape_integrand d hs).intervalIntegrable_of_Icc zero_le_one)
      fun u hu ↦ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
        (by exact_mod_cast hd)) (zpow_nonneg (potShape_arg_pos hs hu).le _)))
        (sub_nonneg.mpr hu.2)).trans_eq' (mul_one _)
  rw [integral_one_sub] at hle; rw [potShape_def]
  exact mul_pos (div_pos two_pos hd_pos) (lt_of_lt_of_le (by norm_num) hle)

theorem contDiffOn_potShape (d : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (potShape d) (Ioi 0) := by
  let F : ℝ → ℝ → ℝ := fun s u ↦ (1 - u) * (1 + ((d : ℝ) - 1) * ((1 + u * (s - 1)) ^ d)⁻¹)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F.uncurry (Ioi 0 ×ˢ Icc 0 1) := (contDiffOn_const.sub
    contDiffOn_snd).mul (contDiffOn_const.add (contDiffOn_const.mul (((contDiffOn_const.add
    (contDiffOn_snd.mul (contDiffOn_fst.sub contDiffOn_const))).pow d).inv fun _ hp ↦
      pow_ne_zero d (potShape_arg_pos hp.1 hp.2).ne')))
  rw [show potShape d = fun s ↦ (2 / (d : ℝ)) * ∫ u in Ioc (0 : ℝ) 1, F s u from funext fun s ↦ by
    rw [potShape_def, intervalIntegral.integral_of_le zero_le_one]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp [F, zpow_neg]]
  exact contDiffOn_const.mul (hF.parametric_integral isOpen_Ioi isCompact_Icc
    Ioc_subset_Icc_self measure_Ioc_lt_top.ne)

/-- Signed smooth coordinate `ξ_d(s) = (s - 1) * √(h_d(s))` on `(0, ∞)`. -/
def potXi (d : ℕ) (s : ℝ) : ℝ := (s - 1) * Real.sqrt (potShape d s)
theorem potXi_def (d : ℕ) (s : ℝ) : potXi d s = (s - 1) * Real.sqrt (potShape d s) := by rfl
@[simp, grind =] theorem potXi_one (d : ℕ) : potXi d 1 = 0 := by simp [potXi_def]
theorem potXi_sq {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    potXi d s ^ 2 = 2 * newtonPotential d s := by
  rw [potXi_def, mul_pow, Real.sq_sqrt (potShape_pos hd hs).le,
    two_mul_newtonPotential_eq_potShape hd hs]
private lemma potXi_eq_neg_sqrt {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    potXi d s = -Real.sqrt (2 * newtonPotential d s) := by
  rw [← potXi_sq hd hs0, Real.sqrt_sq_eq_abs, abs_of_nonpos]
  · ring
  · rw [potXi_def]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs1) (Real.sqrt_nonneg _)
private lemma potXi_eq_sqrt {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs1 : 1 ≤ s) :
    potXi d s = Real.sqrt (2 * newtonPotential d s) := by
  rw [← potXi_sq hd (zero_lt_one.trans_le hs1), Real.sqrt_sq]
  rw [potXi_def]; exact mul_nonneg (sub_nonneg.mpr hs1) (Real.sqrt_nonneg _)
theorem contDiffOn_potXi {d : ℕ} (hd : 1 ≤ d) : ContDiffOn ℝ (⊤ : ℕ∞) (potXi d) (Ioi 0) :=
  (contDiffOn_id.sub contDiffOn_const).mul
    ((contDiffOn_potShape d).sqrt fun _ hs ↦ (potShape_pos hd hs).ne')
theorem hasDerivAt_potXi_one {d : ℕ} (hd : 1 ≤ d) : HasDerivAt (potXi d) 1 1 := by
  have hc := ((contDiffOn_potShape d).sqrt
    fun _ hs ↦ (potShape_pos hd hs).ne').continuousOn.continuousAt (Ioi_mem_nhds zero_lt_one)
  have hmul : (fun s : ℝ ↦ slope (potXi d) 1 s) =ᶠ[𝓝[≠] 1] (fun s ↦ Real.sqrt (potShape d s)) :=
    eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by
      simp [slope_def_field, potXi_def, sub_ne_zero.mpr hs]
  rw [hasDerivAt_iff_tendsto_slope, tendsto_congr' hmul]
  simpa [potShape_one hd] using hc.tendsto.mono_left nhdsWithin_le_nhds

theorem potXi_deriv_pos {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) : 0 < deriv (potXi d) s := by
  rcases eq_or_ne s 1 with rfl | hne
  · rw [(hasDerivAt_potXi_one hd).deriv]; exact zero_lt_one
  · have hdiff :=
      ((contDiffOn_potXi hd).differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hs)
    have h1 := (hdiff.hasDerivAt.pow 2).unique (((hasDerivAt_newtonPotential hd hs).const_mul
      2).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hs) fun _ hx ↦ potXi_sq hd hx))
    have hrel : potXi d s * deriv (potXi d) s = newtonForceNeg d s := by dsimp at h1; linarith
    have hsqrt := Real.sqrt_pos.mpr (potShape_pos hd hs)
    rcases lt_or_gt_of_ne hne with hlt1 | hgt1
    · have : potXi d s < 0 := by rw [potXi_def]; exact mul_neg_of_neg_of_pos (by linarith) hsqrt
      nlinarith [newtonForceNeg_neg_of_lt_one hd hs hlt1]
    · have : 0 < potXi d s := by rw [potXi_def]; exact mul_pos (by linarith) hsqrt
      nlinarith [newtonForceNeg_pos_of_one_lt hd hgt1]
theorem strictMonoOn_potXi {d : ℕ} (hd : 1 ≤ d) : StrictMonoOn (potXi d) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (contDiffOn_potXi hd).continuousOn
    fun _ hs ↦ potXi_deriv_pos hd (interior_subset hs)

theorem tendsto_potXi_zero {d : ℕ} (hd : 2 ≤ d) : Tendsto (potXi d) (𝓝[>] 0) atBot :=
  tendsto_atBot.mpr fun B ↦ by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (tendsto_atTop.mp (tendsto_newtonPotential_zero hd)) ((-min B 0 + 1) ^ 2 / 2)] with s hs hp
    rw [potXi_eq_neg_sqrt (Nat.one_le_of_lt hd) hs.1 hs.2.le]
    linarith [Real.le_sqrt_of_sq_le (by linarith : (-min B 0 + 1) ^ 2 ≤ 2 * newtonPotential d s),
      min_le_left B 0]
theorem tendsto_potXi_atTop {d : ℕ} (hd : 2 ≤ d) : Tendsto (potXi d) atTop atTop :=
  tendsto_atTop.mpr fun B ↦ by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_atTop.mp (tendsto_newtonPotential_atTop hd)) ((max B 0 + 1) ^ 2 / 2)] with s hs hp
    rw [potXi_eq_sqrt (Nat.one_le_of_lt hd) hs.le]
    linarith [Real.le_sqrt_of_sq_le (by linarith : (max B 0 + 1) ^ 2 ≤ 2 * newtonPotential d s),
      le_max_left B 0]

theorem existsUnique_potXi_eq {d : ℕ} (hd : 2 ≤ d) (x : ℝ) : ∃! s : ℝ, 0 < s ∧ potXi d s = x := by
  have hd1 := Nat.one_le_of_lt hd
  obtain ⟨s₁, hs₁, hle⟩ := (eventually_and.mpr ⟨Ioo_mem_nhdsGT zero_lt_one,
    (tendsto_potXi_zero hd).eventually (eventually_le_atBot x)⟩).exists
  obtain ⟨s₂, hs₂, hge⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    ((tendsto_potXi_atTop hd).eventually (eventually_ge_atTop x))).exists
  obtain ⟨s, hm, heq⟩ := intermediate_value_Icc (hs₁.2.le.trans hs₂.le)
    ((contDiffOn_potXi hd1).continuousOn.mono fun _ hx ↦ hs₁.1.trans_le hx.1)
    (show x ∈ Icc (potXi d s₁) (potXi d s₂) from ⟨hle, hge⟩)
  exact ⟨s, ⟨hs₁.1.trans_le hm.1, heq⟩, fun _ ⟨hs', hs'e⟩ ↦
    (strictMonoOn_potXi hd1).injOn hs' (hs₁.1.trans_le hm.1) (hs'e.trans heq.symm)⟩

/-- Smooth inverse `ψ_d : ℝ → (0, ∞)` of `potXi d` for `2 ≤ d` (`1` otherwise). -/
def potPsi (d : ℕ) (x : ℝ) : ℝ := if hd : 2 ≤ d then (existsUnique_potXi_eq hd x).choose else 1
theorem potPsi_def (d : ℕ) (x : ℝ) :
    potPsi d x = if hd : 2 ≤ d then (existsUnique_potXi_eq hd x).choose else 1 := by rfl
theorem potPsi_pos {d : ℕ} (hd : 2 ≤ d) (x : ℝ) : 0 < potPsi d x := by
  rw [potPsi_def, dite_eq_left hd]; exact (existsUnique_potXi_eq hd x).choose_spec.1.1
theorem potXi_potPsi {d : ℕ} (hd : 2 ≤ d) (x : ℝ) : potXi d (potPsi d x) = x := by
  rw [potPsi_def, dite_eq_left hd]; exact (existsUnique_potXi_eq hd x).choose_spec.1.2
theorem potPsi_potXi {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) : potPsi d (potXi d s) = s := by
  rw [potPsi_def, dite_eq_left hd]
  exact ((existsUnique_potXi_eq hd (potXi d s)).choose_spec.2 s ⟨hs, rfl⟩).symm
@[simp, grind =] theorem potPsi_zero {d : ℕ} (hd : 2 ≤ d) : potPsi d 0 = 1 := by
  simpa using potPsi_potXi hd zero_lt_one
theorem two_mul_newtonPotential_potPsi {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    2 * newtonPotential d (potPsi d x) = x ^ 2 := by
  rw [← potXi_sq (Nat.one_le_of_lt hd) (potPsi_pos hd x), potXi_potPsi hd x]
theorem strictMono_potPsi {d : ℕ} (hd : 2 ≤ d) : StrictMono (potPsi d) := fun x₁ x₂ hlt ↦
  ((strictMonoOn_potXi (Nat.one_le_of_lt hd)).lt_iff_lt (potPsi_pos hd x₁)
    (potPsi_pos hd x₂)).mp (by rwa [potXi_potPsi hd x₁, potXi_potPsi hd x₂])

theorem contDiff_potPsi {d : ℕ} (hd : 2 ≤ d) : ContDiff ℝ (⊤ : ℕ∞) (potPsi d) := by
  have hd1 := Nat.one_le_of_lt hd; rw [contDiff_iff_contDiffAt]; intro x₀
  have hs₀ := potPsi_pos hd x₀; have hxi := (contDiffOn_potXi hd1).contDiffAt (Ioi_mem_nhds hs₀)
  let f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (potXi_deriv_pos hd1 hs₀).ne')
  have hf' : HasFDerivAt (potXi d) (f' : ℝ →L[ℝ] ℝ) (potPsi d x₀) :=
    (hxi.differentiableAt (by simp)).hasDerivAt
  have hs := hxi.hasStrictFDerivAt hf' (by simp); let g := hxi.localInverse hf' (by simp)
  have hc := hs.localInverse_continuousAt; have hr := hs.eventually_right_inverse
  have hi := hxi.localInverse_apply_image hf' (by simp)
  have hg := hxi.to_localInverse hf' (by simp)
  rw [potXi_potPsi hd x₀] at hc hr hi hg
  exact hg.congr_of_eventuallyEq (by
    filter_upwards [hr, hc.eventually (Ioi_mem_nhds (hi.symm ▸ hs₀))] with y hy1 hy2
    exact (existsUnique_potXi_eq hd y).unique ⟨potPsi_pos hd y, potXi_potPsi hd y⟩ ⟨hy2, hy1⟩)

theorem deriv_potPsi_pos {d : ℕ} (hd : 2 ≤ d) (x : ℝ) : 0 < deriv (potPsi d) x := by
  have hd1 := Nat.one_le_of_lt hd
  have h1 : deriv (potXi d) (potPsi d x) * deriv (potPsi d) x = 1 :=
    (((((contDiffOn_potXi hd1).differentiableOn (by simp)).differentiableAt
      (Ioi_mem_nhds (potPsi_pos hd x))).hasDerivAt.comp x
      ((contDiff_potPsi hd).differentiable (by simp) x).hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (potXi_potPsi hd y).symm)).unique (hasDerivAt_id x)
  nlinarith [potXi_deriv_pos hd1 (potPsi_pos hd x)]
theorem potPsi_neg_sqrt {d : ℕ} (hd : 2 ≤ d) {E : ℝ} (hE : 0 < E) :
    potPsi d (-Real.sqrt (2 * E)) = newtonRootNeg d E := by
  have hlt1 : potPsi d (-Real.sqrt (2 * E)) < 1 := potPsi_zero hd ▸
    strictMono_potPsi hd (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith)))
  have h2 := two_mul_newtonPotential_potPsi hd (-Real.sqrt (2 * E))
  rw [neg_sq, Real.sq_sqrt (by linarith)] at h2
  exact (newtonRootNeg_eq_of_eq hd hE ⟨potPsi_pos hd _, hlt1⟩ (by linarith)).symm
theorem potPsi_pos_sqrt {d : ℕ} (hd : 2 ≤ d) {E : ℝ} (hE : 0 < E) :
    potPsi d (Real.sqrt (2 * E)) = newtonRootPos d E := by
  have hgt1 : 1 < potPsi d (Real.sqrt (2 * E)) := potPsi_zero hd ▸
    strictMono_potPsi hd (Real.sqrt_pos.mpr (by linarith))
  have h2 := two_mul_newtonPotential_potPsi hd (Real.sqrt (2 * E))
  rw [Real.sq_sqrt (by linarith)] at h2
  exact (newtonRootPos_eq_of_eq hd hE hgt1 (by linarith)).symm

/-- **Trigonometric quadrature identity**: for `2 ≤ d` and `0 < E`, the period equals
`2 * ∫ θ in (-π / 2)..(π / 2), (potPsi d)'(√(2 E) * sin θ)`. -/
theorem energyPeriod_eq_integral_sin {d : ℕ} (hd : 2 ≤ d) {E : ℝ} (hE : 0 < E) :
    energyPeriod d E = 2 * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      deriv (potPsi d) (Real.sqrt (2 * E) * Real.sin θ) := by
  rw [energyPeriod_of_pos hE, ← potPsi_neg_sqrt hd hE, ← potPsi_pos_sqrt hd hE]
  congr 1; set R := Real.sqrt (2 * E); have hR : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR2 : R ^ 2 = 2 * E := Real.sq_sqrt (by linarith)
  have hpi : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := -R) (b := R)
    (g := fun s ↦ (Real.sqrt (2 * E - 2 * newtonPotential d s))⁻¹)
    (contDiff_potPsi hd).continuous.continuousOn
    (fun x _ ↦ ((contDiff_potPsi hd).differentiable (by simp) x).hasDerivAt)
    (fun x _ ↦ (deriv_potPsi_pos hd x).le), intervalIntegral.integral_congr
    (g := fun x ↦ (Real.sqrt (R ^ 2 - x ^ 2))⁻¹ * deriv (potPsi d) x) fun x _ ↦ by
      dsimp [Function.comp_def]; rw [two_mul_newtonPotential_potPsi hd x, hR2]]
  let f (θ : ℝ) := R * Real.sin θ
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := -Real.pi / 2)
    (b := Real.pi / 2) (f := f) (f' := fun θ ↦ R * Real.cos θ)
    (g := fun x ↦ (Real.sqrt (R ^ 2 - x ^ 2))⁻¹ * deriv (potPsi d) x)
    (continuousOn_const.mul Real.continuous_sin.continuousOn)
    (fun θ _ ↦ ((Real.hasDerivAt_sin θ).const_mul R).congr_deriv (by ring)) fun θ hθ ↦ by
      rw [min_eq_left hpi, max_eq_right hpi, neg_div] at hθ
      exact mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩)
  rw [show f (-Real.pi / 2) = -R by simp [f, neg_div],
    show f (Real.pi / 2) = R by simp [f]] at hsub
  rw [← hsub]; refine intervalIntegral.integral_congr_uIoo fun θ hθ ↦ ?_
  rw [uIoo_of_le hpi, neg_div] at hθ; have hcos := Real.cos_pos_of_mem_Ioo hθ
  have hsq : R ^ 2 - (R * Real.sin θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.cos_sq']; ring
  dsimp [Function.comp_def, f]; rw [hsq, Real.sqrt_sq (mul_nonneg hR.le hcos.le)]
  field_simp [hR.ne', hcos.ne']

/-! ### 4. Small-Amplitude Asymptotics (`\eqref{T_per}`, Lemma 4, Part 2) -/

private lemma deriv_potPsi_mul_force {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    newtonForceNeg d (potPsi d x) * deriv (potPsi d) x = x := by
  have h1 := ((((hasDerivAt_newtonPotential (by omega) (potPsi_pos hd x)).const_mul 2).comp x
    ((contDiff_potPsi hd).differentiable (by simp) x).hasDerivAt).congr_of_eventuallyEq
    (.of_forall fun y ↦ (two_mul_newtonPotential_potPsi hd y).symm)).unique (hasDerivAt_pow 2 x)
  dsimp at h1; linarith

/-- Exact Taylor derivatives of `potPsi d` at `0` for `2 ≤ d`. -/
theorem potPsi_taylor_derivs {d : ℕ} (hd : 2 ≤ d) :
    potPsi d 0 = 1 ∧ deriv (potPsi d) 0 = 1 ∧
      deriv^[2] (potPsi d) 0 = ((d : ℝ) - 1) / 3 ∧
      deriv^[3] (potPsi d) 0 = ((d : ℝ) - 1) * ((d : ℝ) - 4) / 6 := by
  have hd1 := Nat.one_le_of_lt hd; have hdn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ψ := potPsi d; let c := (2 : ℝ) / d; let m := (d : ℝ) - 1
  have D (k : ℕ) (x : ℝ) : HasDerivAt (deriv^[k] ψ) (deriv^[k + 1] ψ x) x :=
    Function.iterate_succ_apply' deriv k ψ ▸
      (((contDiff_potPsi hd).iterate_deriv k).differentiable (by simp) x).hasDerivAt
  have hd0 (x : ℝ) : HasDerivAt ψ (deriv ψ x) x := by simpa using D 0 x
  have uq {f g : ℝ → ℝ} {y a b : ℝ} (h : ∀ x, g x = f x) (hf : HasDerivAt f a y)
      (hg : HasDerivAt g b y) : a = b := (hf.congr_of_eventuallyEq (.of_forall h)).unique hg
  have hψ0 : ψ 0 = 1 := potPsi_zero hd
  have hψ1 : deriv ψ 0 = 1 := by
    have hx : HasDerivAt (potXi d) 1 (ψ 0) := hψ0 ▸ hasDerivAt_potXi_one hd1
    linarith [uq (fun y ↦ (potXi_potPsi hd y).symm) (hx.comp 0 (hd0 0)) (hasDerivAt_id 0)]
  let V₁ (s : ℝ) := c * s - c * s ^ (1 - (d : ℤ)); let V₂ (s : ℝ) := c + c * m * s ^ (-(d : ℤ))
  let V₃ (s : ℝ) := -2 * m * s ^ (-(d : ℤ) - 1)
  let V₄ (s : ℝ) := 2 * m * ((d : ℝ) + 1) * s ^ (-(d : ℤ) - 2)
  have zp (a : ℝ) (k : ℤ) {s : ℝ} (hs : 0 < s) :
      HasDerivAt (fun s : ℝ ↦ a * s ^ k) (a * (k : ℝ) * s ^ (k - 1)) s :=
    ((hasDerivAt_zpow k s (Or.inl hs.ne')).const_mul a).congr_deriv (by ring)
  have hV1 {s : ℝ} (hs : 0 < s) : HasDerivAt V₁ (V₂ s) s :=
    (((hasDerivAt_id s).const_mul c).sub (zp c _ hs)).congr_deriv (by
      rw [show (1 - (d : ℤ) - 1 : ℤ) = -(d : ℤ) by omega]; push_cast; dsimp [V₂]; ring)
  have hV2 {s : ℝ} (hs : 0 < s) : HasDerivAt V₂ (V₃ s) s := ((hasDerivAt_const s _).add
    (zp _ _ hs)).congr_deriv (by dsimp [V₃, c, m]; push_cast; field_simp [hdn]; ring)
  have hV3 {s : ℝ} (hs : 0 < s) : HasDerivAt V₃ (V₄ s) s := (zp _ _ hs).congr_deriv
    (by dsimp [V₄]; rw [show -(d : ℤ) - 1 - 1 = -(d : ℤ) - 2 by omega]; push_cast; ring)
  have C (g g' : ℝ → ℝ) (hg : ∀ {s}, 0 < s → HasDerivAt g (g' s) s) (x : ℝ) :
      HasDerivAt (fun y ↦ g (ψ y)) (g' (ψ x) * deriv ψ x) x :=
    (hg (potPsi_pos hd x)).comp x (hd0 x)
  have hF1 (x : ℝ) : V₁ (ψ x) * deriv ψ x = 2 * x := by
    rw [← show 2 * newtonForceNeg d (ψ x) = V₁ (ψ x) by
        rw [newtonForceNeg_def]; dsimp [V₁, c]; ring,
      mul_assoc, deriv_potPsi_mul_force hd x]
  have hF2 (x : ℝ) : V₂ (ψ x) * deriv ψ x ^ 2 + V₁ (ψ x) * deriv^[2] ψ x = 2 :=
    uq (fun y ↦ (hF1 y).symm) (((C V₁ V₂ hV1 x).fun_mul (D 1 x)).congr_deriv (by
      dsimp [Function.comp_def]; ring)) (((hasDerivAt_id x).const_mul 2).congr_deriv (by ring))
  have hF3 (x : ℝ) : V₃ (ψ x) * deriv ψ x ^ 3 + 3 * V₂ (ψ x) * deriv ψ x * deriv^[2] ψ x +
      V₁ (ψ x) * deriv^[3] ψ x = 0 := uq (fun y ↦ (hF2 y).symm)
    ((((C V₂ V₃ hV2 x).fun_mul ((D 1 x).pow 2)).fun_add ((C V₁ V₂ hV1 x).fun_mul
      (D 2 x))).congr_deriv (by dsimp [Function.comp_def, Pi.pow_apply]; ring))
    (hasDerivAt_const x 2)
  have h4 := uq (fun y ↦ (hF3 y).symm)
    ((((C V₃ V₄ hV3 0).fun_mul ((D 1 0).pow 3)).fun_add ((((C V₂ V₃ hV2 0).const_mul 3).fun_mul
      (D 1 0)).fun_mul (D 2 0))).fun_add ((C V₁ V₂ hV1 0).fun_mul (D 3 0))) (hasDerivAt_const 0 0)
  have h3 := hF3 0; dsimp [Function.comp_def, Pi.pow_apply, V₁, V₂, V₃, V₄, c, m] at h3 h4
  rw [hψ0, hψ1] at h3 h4
  simp only [one_zpow, mul_one, one_pow, sub_self, zero_mul, add_zero] at h3 h4
  rw [show (2 / (d : ℝ)) + (2 / (d : ℝ)) * ((d : ℝ) - 1) = 2 by field_simp [hdn]; ring] at h3 h4
  have hψ2 : deriv (deriv ψ) 0 = ((d : ℝ) - 1) / 3 := by linarith
  rw [hψ2] at h4; refine ⟨hψ0, hψ1, hψ2, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h4 ⊢; linarith

/-- Right derivative `(energyPeriod d)'(0⁺) = (π / 6) * (d - 1) * (d - 4)`. -/
theorem hasDerivWithinAt_energyPeriod_zero {d : ℕ} (hd : 2 ≤ d) :
    HasDerivWithinAt (energyPeriod d) ((Real.pi / 6) * ((d : ℝ) - 1) * ((d : ℝ) - 4))
      (Ici 0) 0 := by
  set L := (Real.pi / 6) * ((d : ℝ) - 1) * ((d : ℝ) - 4)
  let c₁ := ((d : ℝ) - 1) / 3; let c₂ := ((d : ℝ) - 1) * ((d : ℝ) - 4) / 12
  let Φ := deriv (potPsi d); let P (x : ℝ) := 1 + c₁ * x + c₂ * x ^ 2
  obtain ⟨_, hΦ0, hΦ1, hΦ2⟩ := potPsi_taylor_derivs hd
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hΦ1 hΦ2
  have hΦ_cd : ContDiff ℝ 2 Φ := ((contDiff_potPsi hd).iterate_deriv 1).of_le (by simp)
  have ho : (fun x ↦ Φ x - P x) =o[𝓝 0] fun x ↦ x ^ 2 := by
    have ht (x : ℝ) : taylorWithinEval Φ 2 univ 0 x = P x := by
      simp [taylor_within_apply, iteratedDeriv_eq_iterate, Φ, P, hΦ0, hΦ1, hΦ2, c₁, c₂]; ring
    simpa only [sub_zero, ht] using taylor_isLittleO_univ (x₀ := 0) hΦ_cd
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨r, hr, hbd⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp ho) (show 0 < ε / (8 * Real.pi) by positivity))
  refine eventually_nhdsWithin_iff.mpr
    (Metric.eventually_nhds_iff.mpr ⟨r ^ 2 / 2, by positivity, fun E hEd hEm ↦ ?_⟩)
  have hE : 0 < E := lt_of_le_of_ne hEm.1 (Ne.symm hEm.2); set R := Real.sqrt (2 * E)
  have hEr : R < r := (Real.sqrt_lt' hr).mpr <| by
    have : E < r ^ 2 / 2 := by simpa [Real.dist_eq, abs_of_pos hE] using hEd
    linarith
  have hR2 : R ^ 2 = 2 * E := Real.sq_sqrt (by linarith)
  have hi (f : ℝ → ℝ) (hf : Continuous f) :
      IntervalIntegrable f volume (-Real.pi / 2) (Real.pi / 2) := hf.intervalIntegrable _ _
  have hpoly : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), P (R * Real.sin θ) =
      Real.pi + (L / 2) * E := by
    have hs1 : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.sin θ = 0 := by
      rw [integral_sin, neg_div, Real.cos_neg, sub_self]
    have hs2 : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.sin θ ^ 2 = Real.pi / 2 := by
      rw [integral_sin_sq, neg_div, Real.cos_neg, Real.cos_pi_div_two]; simp
    rw [show (fun θ ↦ P (R * Real.sin θ)) = fun θ ↦ 1 + (c₁ * R) * Real.sin θ +
        (c₂ * R ^ 2) * Real.sin θ ^ 2 from funext fun _ ↦ by dsimp [P]; ring,
      intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const_mul,
      hs1, mul_zero, add_zero, intervalIntegral.integral_const_mul, hs2, hR2]; dsimp [L, c₂]; ring
  have hrem := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi / 2)
    (b := Real.pi / 2) (f := fun θ ↦ Φ (R * Real.sin θ) - P (R * Real.sin θ))
    (C := (ε / (8 * Real.pi)) * (2 * E)) fun θ _ ↦ by
    have h1 := hbd (show dist (R * Real.sin θ) 0 < r by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one θ)).trans_lt hEr)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (R * Real.sin θ))] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [mul_pow, hR2]; exact mul_le_of_le_one_right (by linarith) (Real.sin_sq_le_one θ)
  rw [Real.norm_eq_abs, show Real.pi / 2 - -Real.pi / 2 = Real.pi by ring,
    abs_of_pos Real.pi_pos] at hrem
  have heq : energyPeriod d E - 2 * Real.pi - L * E =
      2 * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Φ (R * Real.sin θ) - P (R * Real.sin θ)) := by
    have hsub := intervalIntegral.integral_sub
      (hi (fun θ ↦ Φ (R * Real.sin θ))
        (hΦ_cd.continuous.comp (continuous_const.mul Real.continuous_sin)))
      (hi (fun θ ↦ P (R * Real.sin θ)) (by fun_prop))
    rw [hsub, mul_sub, ← energyPeriod_eq_integral_sin hd hE, hpoly]; ring
  rw [Real.dist_eq, slope_def_field, sub_zero, energyPeriod_zero, show (energyPeriod d E -
      2 * Real.pi) / E - L = (energyPeriod d E - 2 * Real.pi - L * E) / E by field_simp [hE.ne'],
    abs_div, abs_of_pos hE, div_lt_iff₀ hE, heq, abs_mul, abs_of_pos two_pos]
  linarith [mul_pos hε hE, (by field_simp [Real.pi_pos.ne']; ring :
    2 * (((ε / (8 * Real.pi)) * (2 * E)) * Real.pi) = (ε / 2) * E)]

private lemma isLittleO_sq_iff {f : ℝ → ℝ} :
    f =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) ↔ Tendsto (fun ε ↦ f ε / ε ^ 2) (𝓝[>] 0) (𝓝 0) :=
  Asymptotics.isLittleO_iff_tendsto' <| eventually_of_mem self_mem_nhdsWithin
    fun _ hε h0 ↦ absurd (sq_eq_zero_iff.mp h0) hε.ne'
private lemma eventually_Ioo_of_nhdsGT {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] 0, p x) :
    ∃ δ > 0, ∀ x ∈ Ioo 0 δ, p x :=
  let ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  ⟨δ, hδ, fun _ hx ↦ h (by simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2) hx.1⟩

theorem two_mul_charEnergy_asymptotic {d : ℕ} (hd : 2 ≤ d) :
    (fun ε ↦ 2 * charEnergy d ε 0 - ε ^ 2) =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  have hd1 := Nat.one_le_of_lt hd; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hnc_d : HasDerivAt (newtonCoord d) 1 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ 1 - (d : ℝ) * ε) (-(d : ℝ)) 0 :=
      ((hasDerivAt_const 0 1).sub ((hasDerivAt_id 0).const_mul (d : ℝ))).congr_deriv (by ring)
    refine ((h1.rpow_const (p := -1 / (d : ℝ)) (Or.inl (by norm_num))).congr_deriv
      ?_).congr_of_eventuallyEq (.of_forall fun ε ↦ by rw [newtonCoord_def])
    rw [mul_zero, sub_zero, Real.one_rpow, mul_one]; field_simp [hd_pos.ne']
  have hpot : Tendsto (fun ε ↦ potShape d (newtonCoord d ε)) (𝓝[≠] 0) (𝓝 1) := by
    have hps := (contDiffOn_potShape d).continuousOn.continuousAt (Ioi_mem_nhds zero_lt_one)
    rw [← newtonCoord_zero d] at hps
    simpa only [Function.comp_def, newtonCoord_zero, potShape_one hd1] using
      (hps.comp hnc_d.continuousAt).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hev : (fun ε ↦ (2 * charEnergy d ε 0 - ε ^ 2) / ε ^ 2) =ᶠ[𝓝[>] 0]
      (fun ε ↦ slope (newtonCoord d) 0 ε ^ 2 * potShape d (newtonCoord d ε) - 1) := by
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hd_pos)] with ε hε
    rw [charEnergy_def, zero_mul, zero_pow two_ne_zero, mul_zero, zero_add,
      two_mul_newtonPotential_eq_potShape hd1 (newtonCoord_pos hd1 hε.2), slope_def_field,
      sub_zero, newtonCoord_zero]; field_simp [hε.1.ne']
  rw [isLittleO_sq_iff, tendsto_congr' hev]
  have hm := nhdsWithin_mono (0 : ℝ)
    fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ show _ ∈ ({0} : Set ℝ)ᶜ from hx.ne'
  simpa using (((hasDerivAt_iff_tendsto_slope.mp hnc_d).mono_left hm).pow 2 |>.mul
    (hpot.mono_left hm)).sub_const 1

private lemma tendsto_ampPeriod_sub_div_sq {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun ε ↦ (ampPeriod d ε - 2 * Real.pi) / ε ^ 2) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * (((d : ℝ) - 1) * ((d : ℝ) - 4) / 24))) := by
  have hd1 := Nat.one_le_of_lt hd; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hE_ratio : Tendsto (fun ε ↦ charEnergy d ε 0 / ε ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    rw [← tendsto_congr' (show (fun ε ↦ (1 / 2 : ℝ) * ((2 * charEnergy d ε 0 - ε ^ 2) / ε ^ 2 +
        1)) =ᶠ[𝓝[>] 0] fun ε ↦ charEnergy d ε 0 / ε ^ 2 by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); field_simp [hε.ne']; ring)]
    simpa using ((isLittleO_sq_iff.mp (two_mul_charEnergy_asymptotic hd)).add_const 1).const_mul _
  have hE_tend : Tendsto (fun ε ↦ charEnergy d ε 0) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc := ((continuousOn_charEnergy hd1).comp (f := fun ε : ℝ ↦ (ε, (0 : ℝ)))
        (Continuous.continuousOn (by fun_prop)) fun _ hε ↦ hε).continuousAt
        (Iio_mem_nhds (one_div_pos.mpr hd_pos))
      simpa only [Function.comp_def, charEnergy_zero] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)),
      eventually_of_mem (Ioo_mem_nhdsGT (one_div_pos.mpr hd_pos)) fun _ hε ↦
        charEnergy_pos_of_ne_zero hd1 (F₀ := 0) hε.2 fun h ↦ hε.1.ne' (congrArg Prod.fst h)⟩
  have hderiv := (hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_energyPeriod_zero hd)).mono_left (nhdsWithin_mono 0 fun x
    (hx : x ∈ Ioi (0 : ℝ)) ↦ show x ∈ Ici (0 : ℝ) \ {0} from ⟨hx.le, hx.ne'⟩)
  have hmul : Tendsto (fun ε ↦ slope (energyPeriod d) 0 (charEnergy d ε 0) *
      (charEnergy d ε 0 / ε ^ 2)) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * (((d : ℝ) - 1) * ((d : ℝ) - 4) / 24))) := by
    rw [show (2 * Real.pi * (((d : ℝ) - 1) * ((d : ℝ) - 4) / 24)) =
      ((Real.pi / 6) * ((d : ℝ) - 1) * ((d : ℝ) - 4)) * (1 / 2) by ring]
    exact (hderiv.comp hE_tend).mul hE_ratio
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hd_pos)] with ε hε
  have hEp := charEnergy_pos_of_ne_zero hd1 (F₀ := 0) hε.2 fun h ↦ hε.1.ne' (congrArg Prod.fst h)
  rw [ampPeriod_eq_energyPeriod hd hε.2, slope_def_field, sub_zero, energyPeriod_zero]
  field_simp [hEp.ne', hε.1.ne']

/-- **Lemma 4 (`\label{L4}`), `\eqref{T_per}`**: small-amplitude period asymptotics. -/
theorem ampPeriod_asymptotic {d : ℕ} (hd : 2 ≤ d) :
    (fun ε ↦ ampPeriod d ε -
      2 * Real.pi * (1 + ((d : ℝ) - 1) * ((d : ℝ) - 4) / 24 * ε ^ 2)) =o[𝓝[>] 0]
      (fun ε ↦ ε ^ 2) := by
  let c := ((d : ℝ) - 1) * ((d : ℝ) - 4) / 24
  rw [isLittleO_sq_iff, tendsto_congr' (show (fun ε ↦ (ampPeriod d ε -
      2 * Real.pi * (1 + c * ε ^ 2)) / ε ^ 2) =ᶠ[𝓝[>] 0]
      fun ε ↦ (ampPeriod d ε - 2 * Real.pi) / ε ^ 2 - 2 * Real.pi * c by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); field_simp [hε.ne']; ring)]
  simpa [c] using (tendsto_ampPeriod_sub_div_sq hd).sub_const (2 * Real.pi * c)

/-- For `d = 2` or `d = 3`, `ampPeriod d ε < 2 * π` for sufficiently small positive `ε`. -/
theorem ampPeriod_lt_two_pi_of_dim_two_three {d : ℕ} (hd : d = 2 ∨ d = 3) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ampPeriod d ε < 2 * Real.pi := by
  have hc : 2 * Real.pi * (((d : ℝ) - 1) * ((d : ℝ) - 4) / 24) < 0 := by
    rcases hd with rfl | rfl <;> norm_num <;> positivity
  obtain ⟨δ, hδ, h⟩ := eventually_Ioo_of_nhdsGT
    ((tendsto_ampPeriod_sub_div_sq (by omega : 2 ≤ d)).eventually (Iio_mem_nhds hc))
  exact ⟨δ, hδ, fun ε hε ↦ by_contra fun hle ↦
    absurd (h ε hε) (not_lt.mpr (div_nonneg (by linarith) (sq_nonneg _)))⟩
/-- For `5 ≤ d`, `2 * π < ampPeriod d ε` for sufficiently small positive `ε`. -/
theorem two_pi_lt_ampPeriod_of_five_le {d : ℕ} (hd : 5 ≤ d) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, 2 * Real.pi < ampPeriod d ε := by
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < 2 * Real.pi * (((d : ℝ) - 1) * ((d : ℝ) - 4) / 24) :=
    mul_pos (by positivity) (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num))
  obtain ⟨δ, hδ, h⟩ := eventually_Ioo_of_nhdsGT
    ((tendsto_ampPeriod_sub_div_sq (by omega : 2 ≤ d)).eventually (Ioi_mem_nhds hc))
  exact ⟨δ, hδ, fun ε hε ↦ by_contra fun hle ↦
    absurd (h ε hε) (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))⟩
/-- For `2 ≤ d` and `d ≠ 4`, `energyPeriod d E ≠ 2 * π` for sufficiently small `E > 0`. -/
theorem energyPeriod_ne_two_pi_small {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4) :
    ∃ δ > 0, ∀ E ∈ Ioo 0 δ, energyPeriod d E ≠ 2 * Real.pi := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : (Real.pi / 6) * ((d : ℝ) - 1) * ((d : ℝ) - 4) ≠ 0 := mul_ne_zero (mul_ne_zero
    (by positivity) (by linarith)) fun h ↦ hd4 (by exact_mod_cast (by linarith : (d : ℝ) = 4))
  have hderiv := (hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_energyPeriod_zero hd)).mono_left (nhdsWithin_mono 0 fun x
    (hx : x ∈ Ioi (0 : ℝ)) ↦ show x ∈ Ici (0 : ℝ) \ {0} from ⟨hx.le, hx.ne'⟩)
  obtain ⟨δ, hδ, h⟩ := eventually_Ioo_of_nhdsGT (hderiv.eventually (isOpen_ne.mem_nhds hL))
  exact ⟨δ, hδ, fun E hE heq ↦ by simpa [slope_def_field, energyPeriod_zero, heq] using h E hE⟩

/-! ### 5. High-Amplitude Boundary Limit (`T(G_+) → π * √d`, Remark line 444) -/

private lemma tendsto_potPsi_atBot {d : ℕ} (hd : 2 ≤ d) : Tendsto (potPsi d) atBot (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ by
    filter_upwards [eventually_lt_atBot (potXi d (ε / 2))] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_pos (potPsi_pos hd x)]
    exact ((strictMono_potPsi hd hx).trans_eq (potPsi_potXi hd (by positivity))).trans_le
      (by linarith), .of_forall (potPsi_pos hd)⟩
private lemma tendsto_potPsi_atTop {d : ℕ} (hd : 2 ≤ d) : Tendsto (potPsi d) atTop atTop :=
  tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (potXi d (max B 1))).mono fun _ hx ↦
    (le_max_left B 1).trans ((potPsi_potXi hd (lt_of_lt_of_le zero_lt_one
      (le_max_right B 1))).symm.trans_le ((strictMono_potPsi hd).monotone hx))

private lemma tendsto_deriv_potPsi_atBot {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (deriv (potPsi d)) atBot (𝓝 0) := by
  have hd1 := Nat.one_le_of_lt hd; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hzp {x : ℝ} : x ^ (1 - (d : ℤ)) = (x ^ (d - 1))⁻¹ := by
    rw [show (1 - (d : ℤ) : ℤ) = -((d - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hbd : ∀ x < (0 : ℝ), 0 ≤ deriv (potPsi d) x ∧
      deriv (potPsi d) x ≤ Real.sqrt (2 / (-newtonForceNeg d (potPsi d x))) := fun x hx ↦ by
    set s := potPsi d x; have hs0 := potPsi_pos hd x
    have hs1 : s < 1 := potPsi_zero hd ▸ strictMono_potPsi hd hx
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (newtonPotential d) (newtonForceNeg d)
      hs1 ((continuousOn_newtonPotential hd1).mono fun _ h ↦ hs0.trans_le h.1)
      fun _ h ↦ hasDerivAt_newtonPotential hd1 (hs0.trans h.1)
    have hneg_s := neg_pos.mpr (newtonForceNeg_neg_of_lt_one hd1 hs0 hs1)
    have hmono : newtonForceNeg d s ≤ newtonForceNeg d ξ := by
      rw [newtonForceNeg_def, newtonForceNeg_def, div_le_div_iff_of_pos_right hd_pos, hzp, hzp]
      linarith [hξ.1, inv_anti₀ (pow_pos hs0 _) (pow_le_pow_left₀ hs0.le hξ.1.le (d - 1))]
    have hV : 2 * newtonPotential d s ≤ 2 * (-newtonForceNeg d s) := by
      have h1 := (div_eq_iff (sub_pos.mpr hs1).ne').mp hslope.symm; rw [newtonPotential_one] at h1
      nlinarith [hξ.2, neg_pos.mpr (newtonForceNeg_neg_of_lt_one hd1 (hs0.trans hξ.1) hξ.2)]
    have hmul : deriv (potPsi d) x ^ 2 * (-newtonForceNeg d s) ^ 2 = 2 * newtonPotential d s := by
      rw [← mul_pow, mul_comm _ (-newtonForceNeg d s), neg_mul, neg_sq,
        deriv_potPsi_mul_force hd x, two_mul_newtonPotential_potPsi hd x]
    exact ⟨(deriv_potPsi_pos hd x).le, Real.le_sqrt_of_sq_le <| (le_div_iff₀ hneg_s).mpr <|
      le_of_mul_le_mul_right (by rw [mul_assoc, ← sq, hmul]; exact hV) hneg_s⟩
  have hpow0 : Tendsto (fun s : ℝ ↦ (s ^ (d - 1))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [zero_pow (by omega : d - 1 ≠ 0)] using ((continuousAt_pow 0 (d - 1) :
        ContinuousAt (fun x : ℝ ↦ x ^ (d - 1)) 0).tendsto.mono_left nhdsWithin_le_nhds),
      eventually_of_mem self_mem_nhdsWithin fun _ (hs : 0 < _) ↦ pow_pos hs _⟩)
  have harg : Tendsto (fun s ↦ 2 / (-newtonForceNeg d s)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop (((hpow0.atTop_add
      (continuousAt_neg.tendsto.mono_left nhdsWithin_le_nhds)).atTop_mul_const
      (inv_pos.mpr hd_pos)).congr fun _ ↦ by rw [newtonForceNeg_def, hzp]; ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((by simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp harg : Tendsto (fun s ↦ Real.sqrt (2 /
      (-newtonForceNeg d s))) (𝓝[>] 0) (𝓝 0)).comp (tendsto_potPsi_atBot hd))
    (eventually_of_mem (Iio_mem_atBot 0) fun x hx ↦ (hbd x hx).1)
    (eventually_of_mem (Iio_mem_atBot 0) fun x hx ↦ (hbd x hx).2)

private lemma tendsto_deriv_potPsi_atTop {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (deriv (potPsi d)) atTop (𝓝 (Real.sqrt d)) := by
  have hd1 := Nat.one_le_of_lt hd; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hpow_inv {k : ℕ} (hk : k ≠ 0) : Tendsto (fun s : ℝ ↦ (s ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk)
  have hV_lim : Tendsto (fun s ↦ 2 * newtonPotential d s / s ^ 2) atTop (𝓝 (1 / (d : ℝ))) := by
    by_cases hd2 : d = 2
    · subst hd2
      convert (((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub ((hpow_inv two_ne_zero).const_mul
        (1 / 2))).sub (by simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2))
        |>.tendsto_div_nhds_zero)).congr' (show (fun s ↦ (1 / 2 - (1 / 2 : ℝ) * (s ^ 2)⁻¹) -
          Real.log s / s ^ 2) =ᶠ[atTop] fun s ↦ 2 * newtonPotential 2 s / s ^ 2 by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        rw [newtonPotential_two]; field_simp [hs.ne']; ring) using 2; norm_num
    · have hd2_ne : (d : ℝ) - 2 ≠ 0 := by exact_mod_cast show (d : ℤ) - 2 ≠ 0 by omega
      have ht : Tendsto (fun s : ℝ ↦ (1 - (s ^ 2)⁻¹) / (d : ℝ) +
          (2 / ((d : ℝ) * ((d : ℝ) - 2))) * ((s ^ d)⁻¹ - (s ^ 2)⁻¹)) atTop (𝓝 (1 / (d : ℝ))) := by
        convert (((tendsto_const_nhds.sub (hpow_inv two_ne_zero)).div_const (d : ℝ)).add
          (((hpow_inv (by omega : d ≠ 0)).sub (hpow_inv two_ne_zero)).const_mul _)) using 2
        ring
      refine ht.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [newtonPotential_of_ne_two hd2, zpow_sub₀ hs.ne', zpow_ofNat, zpow_natCast]
      field_simp [hs.ne', hd_pos.ne', hd2_ne]
  have hF_lim : Tendsto (fun s ↦ newtonForceNeg d s / s) atTop (𝓝 (1 / (d : ℝ))) := by
    refine (by convert (tendsto_const_nhds.sub (hpow_inv (by omega : d ≠ 0))).div_const (d : ℝ)
      using 2; ring : Tendsto (fun s : ℝ ↦ (1 - (s ^ d)⁻¹) / (d : ℝ)) atTop
      (𝓝 (1 / (d : ℝ)))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [newtonForceNeg_def, zpow_sub₀ hs.ne', zpow_one, zpow_natCast]; field_simp [hs.ne']
  rw [← tendsto_congr' (show (fun x ↦ Real.sqrt (2 * newtonPotential d (potPsi d x) /
      potPsi d x ^ 2) / (newtonForceNeg d (potPsi d x) / potPsi d x)) =ᶠ[atTop]
      deriv (potPsi d) by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    set s := potPsi d x; have hs1 : 1 < s := potPsi_zero hd ▸ strictMono_potPsi hd hx
    have hs0 := zero_lt_one.trans hs1; have hf := newtonForceNeg_pos_of_one_lt hd1 hs1
    have hde : deriv (potPsi d) x = Real.sqrt (2 * newtonPotential d s) / newtonForceNeg d s :=
      eq_div_of_mul_eq hf.ne' (by rw [mul_comm, deriv_potPsi_mul_force hd x,
        ← Real.sqrt_sq hx.le, two_mul_newtonPotential_potPsi hd x])
    rw [hde, Real.sqrt_div (mul_nonneg zero_le_two (newtonPotential_nonneg hd1 hs0)),
      Real.sqrt_sq hs0.le]; field_simp [hs0.ne', hf.ne'])]
  have hlim := ((Real.continuous_sqrt.continuousAt.tendsto.comp hV_lim).div hF_lim
    (one_div_ne_zero hd_pos.ne')).comp (tendsto_potPsi_atTop hd)
  rwa [show Real.sqrt (1 / (d : ℝ)) / (1 / (d : ℝ)) = Real.sqrt d by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [(Real.sqrt_pos.mpr hd_pos).ne']; rw [Real.sq_sqrt hd_pos.le]] at hlim

private lemma bdd_norm_deriv_potPsi {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ x : ℝ, ‖deriv (potPsi d) x‖ ≤ C := by
  obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp
    ((Metric.tendsto_nhds.mp (tendsto_deriv_potPsi_atBot hd)) 1 zero_lt_one)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (tendsto_deriv_potPsi_atTop hd)) 1 zero_lt_one)
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := min M₁ M₂) (b := max M₁ M₂)).bddAbove_image
    ((contDiff_potPsi hd).iterate_deriv 1).continuous.norm.continuousOn
  refine ⟨max C₀ (Real.sqrt d + 1), fun x ↦ ?_⟩
  rcases le_total x (min M₁ M₂) with hxa | hxa
  · have h1 := hM₁ x (hxa.trans (min_le_left _ _))
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs] at h1
    exact h1.le.trans ((by linarith [Real.sqrt_nonneg d] : (1 : ℝ) ≤ _).trans (le_max_right _ _))
  · rcases le_total x (max M₁ M₂) with hxb | hxb
    · exact (hC₀ ⟨x, ⟨hxa, hxb⟩, rfl⟩).trans (le_max_left _ _)
    · have h2 := hM₂ x ((le_max_right M₁ M₂).trans hxb); rw [Real.dist_eq, abs_lt] at h2
      rw [Real.norm_eq_abs, abs_of_pos (deriv_potPsi_pos hd x)]
      exact (by linarith : deriv (potPsi d) x ≤ Real.sqrt d + 1).trans (le_max_right _ _)

/-- High-amplitude limit of the energy-parametrized period: `energyPeriod d E → π * √d` as
`E → +∞` for all `2 ≤ d`. -/
theorem tendsto_energyPeriod_atTop {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (energyPeriod d) atTop (𝓝 (Real.pi * Real.sqrt d)) := by
  obtain ⟨C, hC⟩ := bdd_norm_deriv_potPsi hd
  let F (E θ : ℝ) := deriv (potPsi d) (Real.sqrt (2 * E) * Real.sin θ)
  let L (θ : ℝ) := if θ < 0 then 0 else Real.sqrt d
  have hpi : -Real.pi / 2 ≤ 0 ∧ (0 : ℝ) ≤ Real.pi / 2 := by constructor <;> linarith [Real.pi_pos]
  have hR_top : Tendsto (fun E : ℝ ↦ Real.sqrt (2 * E)) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop ((max B 0) ^ 2 / 2)).mono fun _ _ ↦
      (le_max_left B 0).trans (Real.le_sqrt_of_sq_le (by linarith))
  have h1 : ∀ θ ∈ uIoo (-Real.pi / 2) 0, L θ = 0 := fun _ h ↦
    ite_eq_left_iff.mpr fun h0 ↦ absurd ((uIoo_of_le hpi.1).symm ▸ h).2 h0
  have h2 : ∀ θ ∈ uIoo (0 : ℝ) (Real.pi / 2), L θ = Real.sqrt d := fun _ h ↦
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_lt.mpr ((uIoo_of_le hpi.2).symm ▸ h).1.le)
  have hL_val : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), L θ = (Real.pi / 2) * Real.sqrt d := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_const.intervalIntegrable _ _).congr_uIoo fun θ h ↦ (h1 θ h).symm)
        ((continuous_const.intervalIntegrable _ _).congr_uIoo fun θ h ↦ (h2 θ h).symm),
      intervalIntegral.integral_congr_uIoo h1, intervalIntegral.integral_zero, zero_add,
      intervalIntegral.integral_congr_uIoo h2, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  have hF_dct : Tendsto (fun E ↦ ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F E θ) atTop
      (𝓝 (∫ θ in (-Real.pi / 2)..(Real.pi / 2), L θ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
      (.of_forall fun E ↦ (((contDiff_potPsi hd).iterate_deriv 1).continuous.comp
        (continuous_const.mul Real.continuous_sin)).aestronglyMeasurable)
      (.of_forall fun _ ↦ .of_forall fun θ _ ↦ hC _) (continuous_const.intervalIntegrable _ _) ?_
    refine ae_iff.mpr (by simp) |>.mono fun θ (hθ0 : θ ≠ 0) hθ_mem ↦ ?_
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ_mem
    rcases lt_or_gt_of_ne hθ0 with hneg | hpos
    · have hsin : Real.sin θ < 0 := neg_pos.mp <| Real.sin_neg θ ▸
        Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [hθ_mem.1, Real.pi_pos])
      simpa only [Function.comp_def, F, L, ite_eq_left_iff.mpr fun h ↦ absurd hneg h] using
        (tendsto_deriv_potPsi_atBot hd).comp (hR_top.atTop_mul_const_of_neg hsin)
    · have hsin := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hθ_mem.2, Real.pi_pos])
      simpa only [Function.comp_def, F, L, ite_eq_right_iff.mpr fun h ↦
        absurd h (not_lt.mpr hpos.le)] using
        (tendsto_deriv_potPsi_atTop hd).comp (hR_top.atTop_mul_const hsin)
  rw [tendsto_congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE; exact
    energyPeriod_eq_integral_sin hd hE : energyPeriod d =ᶠ[atTop] _), hL_val] at *
  simpa only [F, show 2 * ((Real.pi / 2) * Real.sqrt d) = Real.pi * Real.sqrt d by ring] using
    hF_dct.const_mul 2

/-- **High-amplitude boundary limit (Remark, line 444)**: for `2 ≤ d`,
`ampPeriod d G_+ → π * √d` as `G_+ → (1 / d)⁻`. -/
theorem tendsto_ampPeriod_inv_dim {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (ampPeriod d) (𝓝[<] (1 / (d : ℝ))) (𝓝 (Real.pi * Real.sqrt d)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1_sub : Tendsto (fun Gp : ℝ ↦ 1 - (d : ℝ) * Gp) (𝓝[<] (1 / (d : ℝ))) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [one_div, mul_inv_cancel₀ hd_pos.ne'] using
        ((by fun_prop : Continuous fun Gp : ℝ ↦ 1 - (d : ℝ) * Gp).continuousAt
          (x := 1 / (d : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun Gp (hGp : Gp < 1 / (d : ℝ)) ↦
        sub_pos.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hd_pos).mp hGp)⟩
  have hnc : Tendsto (newtonCoord d) (𝓝[<] (1 / (d : ℝ))) atTop := by
    rw [show newtonCoord d = fun Gp ↦ (1 - (d : ℝ) * Gp) ^ (-1 / (d : ℝ)) from
      funext (newtonCoord_def d)]
    exact (tendsto_rpow_neg_nhdsGT_zero
      (by rw [neg_div]; exact neg_lt_zero.mpr (one_div_pos.mpr hd_pos))).comp h1_sub
  have hE : Tendsto (fun Gp ↦ charEnergy d Gp 0) (𝓝[<] (1 / (d : ℝ))) atTop := by
    simpa only [Function.comp_def, charEnergy_def, zero_mul, zero_pow two_ne_zero, mul_zero,
      zero_add] using (tendsto_newtonPotential_atTop hd).comp hnc
  rw [tendsto_congr' (eventually_of_mem self_mem_nhdsWithin fun _ hGp ↦
    ampPeriod_eq_energyPeriod hd hGp)]
  exact (tendsto_energyPeriod_atTop hd).comp hE

end

end Papers.arxiv_2201_11099
