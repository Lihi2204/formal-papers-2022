module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Anil Alan,
   Adam K. Kiss, Aaron D. Ames, and Gábor Orosz, "Input-to-State Safety with Input Delay in
   Longitudinal Vehicle Control", arXiv:2205.14567 (v2), https://arxiv.org/abs/2205.14567.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2205_14567.DelayFreeSafety
public import Papers.arxiv_2205_14567.DelayedInputToStateSafety
public import Papers.arxiv_2205_14567.DelaySafety
public import Papers.arxiv_2205_14567.InputToStateSafety
public import Papers.arxiv_2205_14567.Preliminaries
public import Papers.arxiv_2205_14567.TunableGainTISSf
public import Papers.arxiv_2205_14567.VehicleControl

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Actuator-Lag CAT Dynamics, Approximate Predictor, and Table 1 Witness

Formalization of Section 4.3 (Eqs. `(31)–(32)`, lines 631–678) and the Table 1 parameter regime
of `arXiv:2205.14567v2` (*Input-to-State Safety with Input Delay in Longitudinal Vehicle Control*):

1. **Unmodeled First-Order Actuator Lag (`lagTruckField`, `lagTruck_projects_to_disturbed_truck`,
   `lagTruck_disturbance_bound`)**:
   4-state longitudinal dynamics $z = [D, v, v_{\rm L}, a]^\top \in \mathbb{R}^4$ with actuator
   lag $\dot{a}(t) = \xi^{-1}(-a(t) + u(t-\tau))$, exact projection onto the 3-state disturbed
   delayed CAT system with $d(t) = a(t) - u(t-\tau)$, and quantitative invariant bound
   $|a(t)| \le \max\{|a(0)|, U\}$.
2. **Frozen-Acceleration Approximate Predictor (`frozenPredictorFlow`,
   `frozenPredictorFlow_eq_add_intervalIntegral`,
   `frozenPredictorFlow_truck_eq_add_intervalIntegral`)**:
   predictor $\hat{\Psi}(\vartheta, t, x, u_t)$ assuming zero disturbance and frozen lead
   acceleration $f(t+s, \cdot) \approx f(t, \cdot)$.
3. **TISSf CAT Controllers and Table 1 Joint Witness (`truckTissfDelayFreeCtrl`,
   `safety_truck_tissf_delayFree`, `safety_truck_tissf_delay_ideal`,
   `safety_truck_tissf_delay_approx`, `table1_truck_joint_nonvacuity`)**:
   robust safety guarantees for the delay-free TISSf design, ideal predictor-feedback TISSf
   controller, and frozen-acceleration predictor-feedback TISSf controller, together with a
   concrete Table 1 highway cruising witness jointly inhabiting all main definitions and theorems.

## Main declarations

- `Papers.arxiv_2205_14567.lagTruckField`,
  `Papers.arxiv_2205_14567.lagTruck_projects_to_disturbed_truck`,
  `Papers.arxiv_2205_14567.lagTruck_disturbance_bound`.
- `Papers.arxiv_2205_14567.frozenPredictorFlow`,
  `Papers.arxiv_2205_14567.frozenPredictorFlow_eq_add_intervalIntegral`,
  `Papers.arxiv_2205_14567.frozenPredictorFlow_truck_eq_add_intervalIntegral`.
- `Papers.arxiv_2205_14567.truckTissfDelayFreeCtrl`,
  `Papers.arxiv_2205_14567.isTISSfCBFWith_truck`,
  `Papers.arxiv_2205_14567.isDelayTISSfCBFWith_truck`,
  `Papers.arxiv_2205_14567.safety_truck_tissf_delayFree`,
  `Papers.arxiv_2205_14567.safety_truck_tissf_delay_ideal`,
  `Papers.arxiv_2205_14567.safety_truck_tissf_delay_approx`,
  `Papers.arxiv_2205_14567.table1_truck_joint_nonvacuity`.

## Source correspondence

- `tds2022.tex`:
  Section 3.3 Table 1 and Section 4.3 (Eqs. `(31)–(32)`, lines 631–678).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_14567

section TruckTISSfAndTable1

attribute [local instance] Measure.Subtype.measureSpace

private lemma state3_ext {x y : State 3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by ext i; fin_cases i <;> assumption

private lemma state4_ext {x y : State 4} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) : x = y := by ext i; fin_cases i <;> assumption

private lemma input1_ext {u v : Input 1} (h0 : u 0 = v 0) : u = v := by
  ext i; fin_cases i; exact h0

private lemma abs_apply_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma mkState3_decomp (a b c : ℝ) :
    mkState3 a b c = a • mkState3 1 0 0 + b • mkState3 0 1 0 + c • mkState3 0 0 1 := by
  apply state3_ext <;> simp

/-- 4-state actuator-lag CAT vector field on $z = [D, v, v_{\rm L}, a]^\top \in \mathbb{R}^4$:
$\dot{D} = v_{\rm L} - v$, $\dot{v} = a$, $\dot{v}_{\rm L} = a_{\rm L}(t)$,
$\dot{a} = \xi^{-1}(-a + u(t - \tau)_0)$. -/
noncomputable def lagTruckField (ξ τ : ℝ) (aL : ℝ → ℝ) (u : ℝ → Input 1) (t : ℝ) (z : State 4) :
    State 4 :=
  mkState4 (z 2 - z 1) (z 3) (aL t) (ξ⁻¹ * (-z 3 + u (t - τ) 0))

theorem lagTruckField_def (ξ τ : ℝ) (aL : ℝ → ℝ) (u : ℝ → Input 1) (t : ℝ) (z : State 4) :
    lagTruckField ξ τ aL u t z =
      mkState4 (z 2 - z 1) (z 3) (aL t) (ξ⁻¹ * (-z 3 + u (t - τ) 0)) := by rfl

@[simp, grind =]
theorem lagTruckField_apply_zero (ξ τ : ℝ) (aL : ℝ → ℝ) (u : ℝ → Input 1) (t : ℝ) (z : State 4) :
    lagTruckField ξ τ aL u t z 0 = z 2 - z 1 := by rfl

@[simp, grind =]
theorem lagTruckField_apply_one (ξ τ : ℝ) (aL : ℝ → ℝ) (u : ℝ → Input 1) (t : ℝ) (z : State 4) :
    lagTruckField ξ τ aL u t z 1 = z 3 := by rfl

@[simp, grind =]
theorem lagTruckField_apply_two (ξ τ : ℝ) (aL : ℝ → ℝ) (u : ℝ → Input 1) (t : ℝ) (z : State 4) :
    lagTruckField ξ τ aL u t z 2 = aL t := by rfl

@[simp, grind =]
theorem lagTruckField_apply_three (ξ τ : ℝ) (aL : ℝ → ℝ) (u : ℝ → Input 1) (t : ℝ) (z : State 4) :
    lagTruckField ξ τ aL u t z 3 = ξ⁻¹ * (-z 3 + u (t - τ) 0) := by rfl

private lemma intervalIntegrable_proj4 (i : Fin 4) {g : ℝ → State 4} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s ↦ g s i) volume a b :=
  ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg.1,
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg.2⟩

private lemma intervalIntegrable_proj4_smul (i : Fin 4) {g : ℝ → State 4} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (v : State 3) :
    IntervalIntegrable (fun s ↦ g s i • v) volume a b :=
  ⟨((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg.1).smul_const v,
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg.2).smul_const v⟩

private lemma lagTruck_coord_integral {ξ τ : ℝ} {aL : ℝ → ℝ} {u : ℝ → Input 1} {z : ℝ → State 4}
    (hz : IsCaratheodorySol (lagTruckField ξ τ aL u) z) (i : Fin 4) {t : ℝ} (ht : 0 ≤ t)
    (hi : IntervalIntegrable (fun s ↦ lagTruckField ξ τ aL u s (z s)) volume 0 t) :
    z t i = z 0 i + ∫ s in (0 : ℝ)..t, lagTruckField ξ τ aL u s (z s) i := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hi
  have h0 := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) (hz.eq_add_intervalIntegral ht)
  rw [map_add, ← hp] at h0
  exact h0

private lemma lagTruck_coord_sub_integral {ξ τ : ℝ} {aL : ℝ → ℝ} {u : ℝ → Input 1}
    {z : ℝ → State 4} (hz : IsCaratheodorySol (lagTruckField ξ τ aL u) z) (i : Fin 4)
    (hint : ∀ t ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ lagTruckField ξ τ aL u s (z s)) volume 0 t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    z b i - z a i = ∫ s in a..b, lagTruckField ξ τ aL u s (z s) i := by
  have hb : 0 ≤ b := ha.trans hab
  rw [lagTruck_coord_integral hz i ha (hint a ha), lagTruck_coord_integral hz i hb (hint b hb)]
  have hi3a := intervalIntegrable_proj4 i (hint a ha)
  have hi3b := intervalIntegrable_proj4 i (hint b hb)
  have hsub_int : (∫ s in (0 : ℝ)..b, lagTruckField ξ τ aL u s (z s) i) -
      (∫ s in (0 : ℝ)..a, lagTruckField ξ τ aL u s (z s) i) =
      ∫ s in a..b, lagTruckField ξ τ aL u s (z s) i :=
    sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals hi3a
      (hi3b.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le ha hab)))).symm
  linarith

/-- **4-State Unmodeled First-Order Lag Projection**:
Any 4-state Carathéodory trajectory $z(t) = [D(t), v(t), v_{\rm L}(t), a(t)]^\top$ solving
$\dot{D} = v_{\rm L} - v$, $\dot{v} = a$, $\dot{v}_{\rm L} = a_{\rm L}(t)$,
$\dot{a} = \xi^{-1}(-a + u(t - \tau))$ projects via
$x(t) = [D(t), v(t), v_{\rm L}(t)]^\top$ to an exact Carathéodory solution of the 3-state
disturbed delayed CAT dynamics with input disturbance $d(t) = a(t) - u(t - \tau)$. -/
theorem lagTruck_projects_to_disturbed_truck {ξ τ : ℝ} (aL : ℝ → ℝ)
    {u : ℝ → Input 1} {z : ℝ → State 4}
    (hz : IsCaratheodorySol (lagTruckField ξ τ aL u) z)
    (hint : ∀ t ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ lagTruckField ξ τ aL u s (z s)) volume 0 t) :
    let x : ℝ → State 3 := fun t ↦ mkState3 (z t 0) (z t 1) (z t 2)
    let d : ℝ → Input 1 := fun t ↦ mkInput1 (z t 3 - u (t - τ) 0)
    IsCaratheodorySol (fun t w ↦ truckDrift aL t w + truckInputMatrix t w (u (t - τ) + d t)) x := by
  intro x d
  have hproj_cont : ∀ j : Fin 4, ContinuousOn (fun t ↦ z t j) (Ici 0) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hz.continuousOn
  have hx_cont : ContinuousOn x (Ici 0) := by
    have heq : x = fun t ↦ z t 0 • mkState3 1 0 0 + z t 1 • mkState3 0 1 0 +
        z t 2 • mkState3 0 0 1 := funext fun t ↦ mkState3_decomp (z t 0) (z t 1) (z t 2)
    rw [heq]
    exact (((hproj_cont 0).smul continuousOn_const).add
      ((hproj_cont 1).smul continuousOn_const)).add ((hproj_cont 2).smul continuousOn_const)
  have hint_rhs : ∀ t ≥ (0 : ℝ), IntervalIntegrable
      (fun s ↦ truckDrift aL s (x s) + truckInputMatrix s (x s) (u (s - τ) + d s))
      volume 0 t := by
    intro t ht
    have hi0 := intervalIntegrable_proj4_smul 0 (hint t ht) (mkState3 1 0 0)
    have hi1 := intervalIntegrable_proj4_smul 1 (hint t ht) (mkState3 0 1 0)
    have hi2 := intervalIntegrable_proj4_smul 2 (hint t ht) (mkState3 0 0 1)
    have heq : (fun s ↦ truckDrift aL s (x s) + truckInputMatrix s (x s) (u (s - τ) + d s)) =
        fun s ↦ (z s 2 - z s 1) • mkState3 1 0 0 + z s 3 • mkState3 0 1 0 +
          aL s • mkState3 0 0 1 := by
      funext s; rw [← mkState3_decomp]; apply state3_ext <;> simp [x, d]
    rw [heq]; exact (hi0.add hi1).add hi2
  refine isCaratheodorySol_iff.mpr ⟨hx_cont, fun t ht ↦ ?_⟩
  have hproj_int : ∀ (i : Fin 3) (j : Fin 4), (∀ s, x s i = z s j) →
      (∀ s, lagTruckField ξ τ aL u s (z s) j =
        (truckDrift aL s (x s) + truckInputMatrix s (x s) (u (s - τ) + d s)) i) →
      (x t) i = (x 0) i + EuclideanSpace.proj (𝕜 := ℝ) i
        (∫ s in (0 : ℝ)..t,
          truckDrift aL s (x s) + truckInputMatrix s (x s) (u (s - τ) + d s)) := by
    intro i j hx_eq hcoord
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm (hint_rhs t ht),
      hx_eq t, hx_eq 0, lagTruck_coord_integral hz j ht (hint t ht)]
    exact congrArg (z 0 j + ·) (intervalIntegral.integral_congr fun s _ ↦ hcoord s)
  apply state3_ext
  · exact hproj_int 0 0 (fun _ ↦ rfl) (fun s ↦ by simp [x, d])
  · exact hproj_int 1 1 (fun _ ↦ rfl) (fun s ↦ by simp [x, d])
  · exact hproj_int 2 2 (fun _ ↦ rfl) (fun s ↦ by simp [x, d])

/-- **First-Order Lag Disturbance Boundedness and Measurability**:
For $\xi > 0$ and a bounded measurable delayed control $\|u(t - \tau)\| \le U$ on $[0, \infty)$,
the acceleration state $a(t) = z(t)_3$ of any 4-state lag trajectory satisfies
$|a(t)| \le \max\{|a(0)|, U\}$, and the induced disturbance $d(t) = [a(t) - u(t - \tau)_0]^\top$ is
Bochner-measurable on $[0, \infty)$ with $\|d(t)\| \le \max\{|a(0)|, U\} + U$. -/
theorem lagTruck_disturbance_bound {ξ τ U : ℝ} (hξ : 0 < ξ) (hU : 0 ≤ U) (aL : ℝ → ℝ)
    {u : ℝ → Input 1} {z : ℝ → State 4}
    (hz : IsCaratheodorySol (lagTruckField ξ τ aL u) z)
    (hint : ∀ t ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ lagTruckField ξ τ aL u s (z s)) volume 0 t)
    (hu_meas : AEStronglyMeasurable (fun t ↦ u (t - τ)) (volume.restrict (Ici 0)))
    (hu_bd : ∀ t ≥ (0 : ℝ), ‖u (t - τ)‖ ≤ U) :
    let d : ℝ → Input 1 := fun t ↦ mkInput1 (z t 3 - u (t - τ) 0)
    AEStronglyMeasurable d (volume.restrict (Ici 0)) ∧
      (∀ t ≥ (0 : ℝ), |z t 3| ≤ max |z 0 3| U) ∧
      (∀ t ≥ (0 : ℝ), ‖d t‖ ≤ max |z 0 3| U + U) := by
  intro d
  let M : ℝ := max |z 0 3| U
  have hM_nn : 0 ≤ M := le_trans hU (le_max_right _ _)
  have hc3 : ContinuousOn (fun t ↦ z t 3) (Ici 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp_continuousOn hz.continuousOn
  have hm3 : AEStronglyMeasurable (fun t ↦ z t 3) (volume.restrict (Ici 0)) :=
    hc3.aestronglyMeasurable measurableSet_Ici
  have hmu0 : AEStronglyMeasurable (fun t ↦ u (t - τ) 0) (volume.restrict (Ici 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_aestronglyMeasurable hu_meas
  have hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)) := by
    have heq : d = fun t ↦ (z t 3 - u (t - τ) 0) • mkInput1 1 := by
      funext t; apply input1_ext; simp [d]
    rw [heq]; exact (hm3.sub hmu0).smul_const (mkInput1 1)
  have hu0_bd : ∀ s ≥ (0 : ℝ), |u (s - τ) 0| ≤ U := fun s hs ↦
    (abs_apply_le_norm (u (s - τ)) 0).trans (hu_bd s hs)
  have h_upper : ∀ t ≥ (0 : ℝ), z t 3 ≤ M := by
    intro t ht
    have hftc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
        (M - z b 3) - (M - z a 3) =
          ∫ s in a..b, (-(ξ⁻¹ * (M - z s 3)) + ξ⁻¹ * (M - u (s - τ) 0)) := by
      intro a b ha hab _
      have heq_int : (fun r ↦ -(ξ⁻¹ * (M - z r 3)) + ξ⁻¹ * (M - u (r - τ) 0)) =
          fun r ↦ -(lagTruckField ξ τ aL u r (z r) 3) := funext fun r ↦ by
        rw [lagTruckField_apply_three]; ring
      rw [heq_int, intervalIntegral.integral_neg, ← lagTruck_coord_sub_integral hz 3 hint ha hab]
      ring
    have h0_nn : 0 ≤ M - z 0 3 := sub_nonneg.mpr ((le_abs_self (z 0 3)).trans (le_max_left _ _))
    have hphi_nn := nonneg_of_last_exit_integral_nonneg
      ((continuousOn_const.sub hc3).mono Icc_subset_Ici_self) h0_nn hftc
      (fun s hs hneg ↦ by
        have h1 : 0 ≤ -(ξ⁻¹ * (M - z s 3)) :=
          neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hξ.le) hneg.le)
        have h2 : 0 ≤ ξ⁻¹ * (M - u (s - τ) 0) := mul_nonneg (inv_nonneg.mpr hξ.le)
          (sub_nonneg.mpr ((le_abs_self _).trans ((hu0_bd s hs.1).trans (le_max_right _ _))))
        linarith) t ⟨ht, le_rfl⟩
    change 0 ≤ M - z t 3 at hphi_nn
    linarith
  have h_lower : ∀ t ≥ (0 : ℝ), -M ≤ z t 3 := by
    intro t ht
    have hftc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
        (M + z b 3) - (M + z a 3) =
          ∫ s in a..b, (-(ξ⁻¹ * (M + z s 3)) + ξ⁻¹ * (M + u (s - τ) 0)) := by
      intro a b ha hab _
      have heq_int : (fun r ↦ -(ξ⁻¹ * (M + z r 3)) + ξ⁻¹ * (M + u (r - τ) 0)) =
          fun r ↦ lagTruckField ξ τ aL u r (z r) 3 := funext fun r ↦ by
        rw [lagTruckField_apply_three]; ring
      rw [heq_int, ← lagTruck_coord_sub_integral hz 3 hint ha hab]
      ring
    have h0_nn : 0 ≤ M + z 0 3 := by
      linarith [neg_abs_le (z 0 3), (le_max_left |z 0 3| U : |z 0 3| ≤ M)]
    have hpsi_nn := nonneg_of_last_exit_integral_nonneg
      ((continuousOn_const.add hc3).mono Icc_subset_Ici_self) h0_nn hftc
      (fun s hs hneg ↦ by
        have h1 : 0 ≤ -(ξ⁻¹ * (M + z s 3)) :=
          neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hξ.le) hneg.le)
        have hub : -U ≤ u (s - τ) 0 := by linarith [neg_abs_le (u (s - τ) 0), hu0_bd s hs.1]
        have hM_U : U ≤ M := le_max_right _ _
        have h2 : 0 ≤ ξ⁻¹ * (M + u (s - τ) 0) := mul_nonneg (inv_nonneg.mpr hξ.le) (by linarith)
        linarith) t ⟨ht, le_rfl⟩
    change 0 ≤ M + z t 3 at hpsi_nn
    linarith
  have habs_bd : ∀ t ≥ (0 : ℝ), |z t 3| ≤ M := fun t ht ↦ abs_le.mpr ⟨h_lower t ht, h_upper t ht⟩
  refine ⟨hd_meas, habs_bd, fun t ht ↦ ?_⟩
  have hnorm_d : ‖d t‖ = |z t 3 - u (t - τ) 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [d, Real.sqrt_sq_eq_abs]
  rw [hnorm_d]
  exact (abs_sub _ _).trans (add_le_add (habs_bd t ht) (hu0_bd t ht))

/-- Frozen-acceleration approximate predictor $\hat{\Psi}(\vartheta, t, x, u_t)$ assuming zero
disturbance and constant lead-vehicle acceleration $f(t + s, \cdot) \approx f(t, \cdot)$. -/
noncomputable def frozenPredictorFlow {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (τ ϑ t : ℝ) (x : State n) (η : InputHistory τ m) : State n :=
  predictorFlow (fun _ z ↦ f t z) (fun _ z ↦ g t z) τ ϑ t x η

theorem frozenPredictorFlow_def {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (τ ϑ t : ℝ) (x : State n) (η : InputHistory τ m) :
    frozenPredictorFlow f g τ ϑ t x η =
      predictorFlow (fun _ z ↦ f t z) (fun _ z ↦ g t z) τ ϑ t x η := by rfl

@[simp, grind =]
theorem frozenPredictorFlow_zero {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) (x : State n) (η : InputHistory τ m) :
    frozenPredictorFlow f g τ 0 t x η = x := by
  rw [frozenPredictorFlow_def, predictorFlow_def]
  by_cases h : ∃ γ : ℝ → State n, ContinuousOn γ (Icc 0 τ) ∧
      ∀ r ∈ Icc 0 τ, γ r = x + ∫ s in (0 : ℝ)..r,
        (f t (γ s) + g t (γ s) (historyEval τ η (s - τ)))
  · rw [dite_eq_left h]
    simpa only [intervalIntegral.integral_same, add_zero] using
      (Classical.choose_spec h).2 0 ⟨le_rfl, hτ⟩
  · rw [dite_eq_right h]

/-- **Frozen-Acceleration Predictor Integral Equation**:
For `0 ≤ τ`, `ϑ ∈ Icc 0 τ`, and globally state-Lipschitz frozen vector fields `f t`, `g t`,
`frozenPredictorFlow` satisfies the exact Carathéodory integral equation on `[0, ϑ]`. -/
theorem frozenPredictorFlow_eq_add_intervalIntegral {n m : ℕ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {Kf Kg : ℝ≥0} {τ ϑ t : ℝ} (hτ : 0 ≤ τ) (hϑ : ϑ ∈ Icc 0 τ)
    (hf_lip : LipschitzWith Kf (f t)) (hg_lip : LipschitzWith Kg (g t))
    (x : State n) (η : InputHistory τ m) :
    frozenPredictorFlow f g τ ϑ t x η =
      x + ∫ s in (0 : ℝ)..ϑ,
        (f t (frozenPredictorFlow f g τ s t x η) +
          g t (frozenPredictorFlow f g τ s t x η) (historyEval τ η (s - τ))) := by
  have hf_unc : uncurry (fun (_ : ℝ) (z : State n) ↦ f t z) = f t ∘ Prod.snd := rfl
  have hg_unc : uncurry (fun (_ : ℝ) (z : State n) ↦ g t z) = g t ∘ Prod.snd := rfl
  have hf_loc : LocallyLipschitz (uncurry (fun (_ : ℝ) (z : State n) ↦ f t z)) := by
    rw [hf_unc]; exact (hf_lip.comp LipschitzWith.prod_snd).locallyLipschitz
  have hg_loc : LocallyLipschitz (uncurry (fun (_ : ℝ) (z : State n) ↦ g t z)) := by
    rw [hg_unc]; exact (hg_lip.comp LipschitzWith.prod_snd).locallyLipschitz
  rw [frozenPredictorFlow_def]
  exact predictorFlow_eq_add_intervalIntegral hf_loc hg_loc hτ (fun _ _ ↦ hf_lip)
    (fun _ _ ↦ hg_lip) x η hϑ

/-- Unconditional specialization of `frozenPredictorFlow_eq_add_intervalIntegral` to the CAT
dynamics `(truckDrift aL, truckInputMatrix)`. -/
theorem frozenPredictorFlow_truck_eq_add_intervalIntegral (aL : ℝ → ℝ)
    {τ ϑ t : ℝ} (hτ : 0 ≤ τ) (hϑ : ϑ ∈ Icc 0 τ) (x : State 3) (η : InputHistory τ 1) :
    frozenPredictorFlow (truckDrift aL) truckInputMatrix τ ϑ t x η =
      x + ∫ s in (0 : ℝ)..ϑ,
        (truckDrift aL t (frozenPredictorFlow (truckDrift aL) truckInputMatrix τ s t x η) +
          truckInputMatrix t (frozenPredictorFlow (truckDrift aL) truckInputMatrix τ s t x η)
            (historyEval τ η (s - τ))) :=
  frozenPredictorFlow_eq_add_intervalIntegral hτ hϑ
    (lipschitzWith_truckDrift_state aL t) (lipschitzWith_truckInputMatrix_state t) x η

/-- Delay-free TISSf controller $k(t, x) = k_{\rm n}(x) + \sigma(h(x)) L_g h^\top(t, x)$ for the
CAT with exponential tunable gain $\sigma(r) = \sigma_0 \exp(-\lambda r)$. -/
noncomputable def truckTissfDelayFreeCtrl (A B κ Dst Dsf T vmax σ₀ lam : ℝ)
    (t : ℝ) (x : State 3) : Input 1 :=
  tissfModify (truckBarrier Dsf T) truckInputMatrix (expTunableGain σ₀ lam) t x
    (truckNominalCtrl A B κ Dst vmax t x)

theorem truckTissfDelayFreeCtrl_def (A B κ Dst Dsf T vmax σ₀ lam t : ℝ) (x : State 3) :
    truckTissfDelayFreeCtrl A B κ Dst Dsf T vmax σ₀ lam t x =
      tissfModify (truckBarrier Dsf T) truckInputMatrix (expTunableGain σ₀ lam) t x
        (truckNominalCtrl A B κ Dst vmax t x) := by rfl

@[simp, grind =]
theorem truckTissfDelayFreeCtrl_apply_zero (A B κ Dst Dsf T vmax σ₀ lam t : ℝ) (x : State 3) :
    truckTissfDelayFreeCtrl A B κ Dst Dsf T vmax σ₀ lam t x 0 =
      truckNominalCtrl A B κ Dst vmax t x 0 - T * expTunableGain σ₀ lam (truckBarrier Dsf T x) := by
  rw [truckTissfDelayFreeCtrl_def, tissfModify_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, lieDerivGTranspose_truckBarrier_zero]
  ring

/-- For `0 < T`, `0 < A`, `0 < σ₀`, `truckBarrier Dsf T` is a delay-free TISSf-CBF with gain
`expTunableGain σ₀ lam` and linear witness `r ↦ A * r`. -/
theorem isTISSfCBFWith_truck {Dsf T A σ₀ lam : ℝ} (hT : 0 < T) (hA : 0 < A) (hσ₀ : 0 < σ₀)
    (aL : ℝ → ℝ) :
    IsTISSfCBFWith (truckBarrier Dsf T) (truckDrift aL) truckInputMatrix
      (expTunableGain σ₀ lam) (fun r ↦ A * r) := by
  refine isTISSfCBFWith_iff.mpr
    ⟨contDiff_expTunableGain σ₀ lam, expTunableGain_pos hσ₀ lam,
      isExtendedClassKInf_smul_id hA, fun t _ x ↦ ?_⟩
  refine coe_lt_supBarrierDeriv_iff_ne_zero_or.mpr (Or.inl fun hzero ↦ ?_)
  have heval := DFunLike.congr_fun hzero (mkInput1 1)
  rw [lieDerivG_truckBarrier_apply, mkInput1_zero, mul_one, zero_apply] at heval
  linarith

/-- For `0 < T`, `0 < A`, `0 < σ₀`, `truckBarrier Dsf T` is a delay TISSf-CBF with gain
`expTunableGain σ₀ lam` and linear witness `r ↦ A * r`. -/
theorem isDelayTISSfCBFWith_truck {Dsf T A σ₀ lam τ : ℝ} (hT : 0 < T) (hA : 0 < A)
    (hσ₀ : 0 < σ₀) (aL : ℝ → ℝ) (d : ℝ → Input 1) :
    IsDelayTISSfCBFWith (truckBarrier Dsf T) (truckDrift aL) truckInputMatrix d τ
      (expTunableGain σ₀ lam) (fun r ↦ A * r) := by
  refine isDelayTISSfCBFWith_iff.mpr
    ⟨contDiff_expTunableGain σ₀ lam, expTunableGain_pos hσ₀ lam,
      isExtendedClassKInf_smul_id hA, fun t _ x η ↦ ?_⟩
  refine coe_lt_supBarrierDeriv_iff_ne_zero_or.mpr (Or.inl fun hzero ↦ ?_)
  have heval := DFunLike.congr_fun hzero (mkInput1 1)
  rw [lieDerivG_truckBarrier_apply, mkInput1_zero, mul_one, zero_apply] at heval
  linarith

private lemma contDiff_invFun_smul_id {A : ℝ} (hA : 0 < A) :
    ContDiff ℝ 1 (isExtendedClassKInf_smul_id hA).invFun := by
  have hα := isExtendedClassKInf_smul_id hA
  have hinv_eq : hα.invFun = fun y : ℝ ↦ A⁻¹ * y := by
    ext y
    exact hα.strictMono.injective (by
      rw [hα.apply_invFun]
      rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul])
  rw [hinv_eq]
  exact contDiff_const.mul contDiff_id

/-- **Delay-Free CAT TISSf Safety Theorem**:
The modified controller $k(t, x) = k_{\rm n}(x) + \sigma(h(x)) L_g h^\top(t, x)$ renders the
thickened CAT safe set $S_\delta$ forward invariant under disturbances $\|d(t)\| \le \delta$. -/
theorem safety_truck_tissf_delayFree {A B κ Dst Dsf T vmax σ₀ lam δ : ℝ}
    (hA : 0 < A) (hT : 0 < T) (hD : Dsf ≤ Dst) (hB : B = T⁻¹) (hκ : κ = T⁻¹)
    (hσ₀ : 0 < σ₀) (hlam : 0 ≤ lam)
    {aL : ℝ → ℝ} (haL : LocallyLipschitz aL)
    {d : ℝ → Input 1} (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    (hd_bd : ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ δ)
    {x : ℝ → State 3}
    (hx_sol : IsCaratheodorySol (disturbedClosedLoopField (truckDrift aL) truckInputMatrix
      (truckTissfDelayFreeCtrl A B κ Dst Dsf T vmax σ₀ lam) d) x)
    (hx0 : x 0 ∈ issfSafeSet (truckBarrier Dsf T) (isExtendedClassKInf_smul_id hA)
      (expTunableGain σ₀ lam) δ) :
    ∀ t ≥ (0 : ℝ),
      x t ∈ issfSafeSet (truckBarrier Dsf T) (isExtendedClassKInf_smul_id hA)
        (expTunableGain σ₀ lam) δ := by
  exact safety_of_tissfModify (contDiff_truckBarrier Dsf T) (locallyLipschitz_truckDrift haL)
    contDiff_truckInputMatrix (isTISSfCBFWith_truck hT hA hσ₀ aL)
    (deriv_expTunableGain_nonpos hσ₀.le hlam) (contDiff_invFun_smul_id hA)
    (locallyLipschitz_truckNominalCtrl A B κ Dst vmax)
    (fun t _ x ↦ barrierDeriv_truckNominalCtrl_ge hA.le hT hD hB hκ aL t x)
    hd_meas hd_bd hx_sol hx0

/-- **Ideal Predictor-Feedback CAT TISSf Safety Theorem**:
With input delay $\tau > 0$ and exact predictor $x_{\rm p} = \Psi_d(\tau, t, x, u_t)$, the TISSf
predictor controller $k_{\rm n}(x_{\rm p}) + \sigma(h(x_{\rm p})) L_g h^\top(t + \tau, x_{\rm p})$
renders $S_\delta$ forward invariant under disturbances $\|d(t)\| \le \delta$. -/
theorem safety_truck_tissf_delay_ideal {A B κ Dst Dsf T vmax σ₀ lam τ δ : ℝ}
    (hτ : 0 < τ) (hA : 0 < A) (hT : 0 < T) (hD : Dsf ≤ Dst) (hB : B = T⁻¹) (hκ : κ = T⁻¹)
    (hσ₀ : 0 < σ₀) (hlam : 0 ≤ lam)
    {aL : ℝ → ℝ} (haL : LocallyLipschitz aL)
    {d : ℝ → Input 1} (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    (hd_bd : ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ δ)
    {u₀ : InputHistory τ 1} {x : ℝ → State 3} {u : ℝ → Input 1}
    (htraj : IsDisturbedDelayedClosedLoopTraj (truckDrift aL) truckInputMatrix d τ u₀
      (fun t z η ↦
        let x_p := disturbedPredictorFlow (truckDrift aL) truckInputMatrix d τ τ t z η;
        truckTissfDelayFreeCtrl A B κ Dst Dsf T vmax σ₀ lam (t + τ) x_p) x u)
    (hx_init : ∀ t ∈ Icc 0 τ,
      x t ∈ issfSafeSet (truckBarrier Dsf T) (isExtendedClassKInf_smul_id hA)
        (expTunableGain σ₀ lam) δ) :
    ∀ t ≥ (0 : ℝ),
      x t ∈ issfSafeSet (truckBarrier Dsf T) (isExtendedClassKInf_smul_id hA)
        (expTunableGain σ₀ lam) δ :=
  safety_of_delay_tissf_cbfWith hτ ((contDiff_truckBarrier Dsf T).of_le one_le_two)
    (locallyLipschitz_truckDrift haL) locallyLipschitz_truckInputMatrix
    (isDelayTISSfCBFWith_truck hT hA hσ₀ aL d) (deriv_expTunableGain_nonpos hσ₀.le hlam)
    (contDiff_invFun_smul_id hA) (fun t _ z η ↦ tissfModify_satisfies_condition
      (barrierDeriv_truckNominalCtrl_ge hA.le hT hD hB hκ aL (t + τ)
        (disturbedPredictorFlow (truckDrift aL) truckInputMatrix d τ τ t z η)))
    hd_meas hd_bd htraj hx_init

/-- **Approximate Frozen-Predictor CAT TISSf Safety Theorem**:
Using the frozen-acceleration predictor $\hat{x}_{\rm p} = \hat{\Psi}(\tau, t, x, u_t)$ and
$\hat{t}_{\rm p} = t$ renders $S_{\hat{\delta}}$ forward invariant whenever the effective
disturbance $\hat{d}(t) = d(t) + \hat{u}(t - \tau) - u_{\rm ideal}(t - \tau)$ satisfies
$\|\hat{d}(t)\| \le \hat{\delta}$. -/
theorem safety_truck_tissf_delay_approx {A B κ Dst Dsf T vmax σ₀ lam τ δ δhat : ℝ}
    (hτ : 0 < τ) (hA : 0 < A) (hT : 0 < T) (hD : Dsf ≤ Dst) (hB : B = T⁻¹) (hκ : κ = T⁻¹)
    (hσ₀ : 0 < σ₀) (hlam : 0 ≤ lam)
    {aL : ℝ → ℝ} (haL : LocallyLipschitz aL)
    {d : ℝ → Input 1} (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    (hd_bd : ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ δ)
    {u₀ : InputHistory τ 1} {x : ℝ → State 3} {uhat : ℝ → Input 1}
    (htraj : IsDisturbedDelayedClosedLoopTraj (truckDrift aL) truckInputMatrix d τ u₀
      (fun t z η ↦
        truckTissfDelayFreeCtrl A B κ Dst Dsf T vmax σ₀ lam t
          (frozenPredictorFlow (truckDrift aL) truckInputMatrix τ τ t z η)) x uhat)
    (hdhat_bd : ∀ t ≥ (0 : ℝ),
      ‖effectiveDisturbance d uhat
        (idealInputOfTraj τ u₀
          (fun t z η ↦
            let x_p := disturbedPredictorFlow (truckDrift aL) truckInputMatrix d τ τ t z η;
            truckTissfDelayFreeCtrl A B κ Dst Dsf T vmax σ₀ lam (t + τ) x_p) x uhat)
        τ t‖ ≤ δhat)
    (hx_init : ∀ t ∈ Icc 0 τ,
      x t ∈ issfSafeSet (truckBarrier Dsf T) (isExtendedClassKInf_smul_id hA)
        (expTunableGain σ₀ lam) δhat) :
    ∀ t ≥ (0 : ℝ),
      x t ∈ issfSafeSet (truckBarrier Dsf T) (isExtendedClassKInf_smul_id hA)
        (expTunableGain σ₀ lam) δhat :=
  safety_of_approx_predictor_tissf_cbf hτ ((contDiff_truckBarrier Dsf T).of_le one_le_two)
    (locallyLipschitz_truckDrift haL) locallyLipschitz_truckInputMatrix
    (contDiff_expTunableGain σ₀ lam) (expTunableGain_pos hσ₀ lam)
    (deriv_expTunableGain_nonpos hσ₀.le hlam) (isExtendedClassKInf_smul_id hA)
    (contDiff_invFun_smul_id hA)
    (fun t _ z η ↦ tissfModify_satisfies_condition
      (barrierDeriv_truckNominalCtrl_ge hA.le hT hD hB hκ aL (t + τ)
        (disturbedPredictorFlow (truckDrift aL) truckInputMatrix d τ τ t z η)))
    hd_meas hd_bd htraj hdhat_bd hx_init

/-- **Concrete CAT Joint Non-Vacuity Witness**:
Under the benchmark CAT parameters ($\tau = 0.5\text{ s}$, $\xi = 0.25\text{ s}$,
$A = 0.4\text{ s}^{-1}$, $B = 0.5\text{ s}^{-1}$, $D_{\rm st} = 5\text{ m}$,
$\kappa = 0.5\text{ s}^{-1}$, $v_{\max} = 20\text{ m/s}$, $D_{\rm sf} = 3\text{ m}$,
$T = 2\text{ s}$, $\sigma_0 = 1\text{ m/s}^3$, $\lambda = 0.3\text{ m}^{-1}$), steady highway
cruising trajectories jointly inhabit `IsCBFWith`, `IsDelayCBFWith`, `IsTISSfCBFWith`,
`IsDelayTISSfCBFWith`, the disturbance-free predictor-feedback controller
(`IsDelayedClosedLoopTraj` and the delay-CBF inequality), the disturbed ideal predictor-feedback
controller (`IsDisturbedDelayedClosedLoopTraj` and the delay-TISSf inequality with nonzero
disturbance $d(t) \equiv 2 e^{-0.6}$), the 4-state actuator-lag dynamics (`lagTruckField`),
`safeSet h`, and `issfSafeSet`. -/
theorem table1_truck_joint_nonvacuity :
    let τ : ℝ := 1 / 2
    let ξ : ℝ := 1 / 4
    let A : ℝ := 2 / 5
    let B : ℝ := 1 / 2
    let Dst : ℝ := 5
    let κ : ℝ := 1 / 2
    let vmax : ℝ := 20
    let Dsf : ℝ := 3
    let T : ℝ := 2
    let σ₀ : ℝ := 1
    let lam : ℝ := 3 / 10
    let aL : ℝ → ℝ := fun _ ↦ 0
    let u_eq : Input 1 := mkInput1 (-2 * Real.exp (-(3 / 5)))
    let d : ℝ → Input 1 := fun _ ↦ mkInput1 (2 * Real.exp (-(3 / 5)))
    let δ : ℝ := 2 * Real.exp (-(3 / 5))
    let x : ℝ → State 3 := fun _ ↦ mkState3 35 15 15
    let u : ℝ → Input 1 := fun _ ↦ u_eq
    let u₀ : InputHistory τ 1 :=
      ⟨BoundedContinuousFunction.const _ u_eq,
        by
          change ∀ᵐ θ : Ico (-τ) 0,
            ContinuousAt (fun x : Ico (-τ) 0 ↦
              (BoundedContinuousFunction.const _ u_eq) (WithTopology.toTopology ⊥ x)) θ
          exact Eventually.of_forall fun _ ↦ continuousAt_const⟩
    let x_nom : ℝ → State 3 := fun _ ↦ mkState3 45 20 20
    let u_zero : ℝ → Input 1 := fun _ ↦ 0
    let u₀_zero : InputHistory τ 1 := 0
    let z_lag : ℝ → State 4 := fun _ ↦ mkState4 45 20 20 0
    let k_ideal : ℝ → State 3 → InputHistory τ 1 → Input 1 := fun t z η ↦
      truckTissfDelayFreeCtrl A B κ Dst Dsf T vmax σ₀ lam (t + τ)
        (disturbedPredictorFlow (truckDrift aL) truckInputMatrix d τ τ t z η)
    let k_nom_pred : ℝ → State 3 → InputHistory τ 1 → Input 1 := fun t z η ↦
      truckNominalCtrl A B κ Dst vmax (t + τ)
        (predictorFlow (truckDrift aL) truckInputMatrix τ τ t z η)
    0 < τ ∧ 0 < ξ ∧ 0 < δ ∧ (∀ t ≥ (0 : ℝ), 0 < truckBarrier Dsf T (x t)) ∧
      IsCBFWith (truckBarrier Dsf T) (truckDrift aL) truckInputMatrix (fun r ↦ A * r) ∧
      IsDelayCBFWith (truckBarrier Dsf T) (truckDrift aL) truckInputMatrix τ (fun r ↦ A * r) ∧
      IsTISSfCBFWith (truckBarrier Dsf T) (truckDrift aL) truckInputMatrix
        (expTunableGain σ₀ lam) (fun r ↦ A * r) ∧
      IsDelayTISSfCBFWith (truckBarrier Dsf T) (truckDrift aL) truckInputMatrix d τ
        (expTunableGain σ₀ lam) (fun r ↦ A * r) ∧
      IsDisturbedDelayedClosedLoopTraj (truckDrift aL) truckInputMatrix d τ u₀ k_ideal x u ∧
      (∀ t ≥ (0 : ℝ), ∀ z : State 3, ∀ η : InputHistory τ 1,
        let x_p := disturbedPredictorFlow (truckDrift aL) truckInputMatrix d τ τ t z η;
        -(A * truckBarrier Dsf T x_p) +
            expTunableGain σ₀ lam (truckBarrier Dsf T x_p) *
              ‖lieDerivG (truckBarrier Dsf T) truckInputMatrix (t + τ) x_p‖ ^ 2 ≤
          barrierDeriv (truckBarrier Dsf T) (truckDrift aL) truckInputMatrix (t + τ) x_p
            (k_ideal t z η)) ∧
      IsDelayedClosedLoopTraj (truckDrift aL) truckInputMatrix τ u₀_zero k_nom_pred x_nom u_zero ∧
      IsCaratheodorySol (lagTruckField ξ τ aL u_zero) z_lag ∧
      (∀ t ≥ (0 : ℝ), x t ∈ safeSet (truckBarrier Dsf T)) ∧
      (∀ t ≥ (0 : ℝ),
        x t ∈ issfSafeSet (truckBarrier Dsf T)
          (isExtendedClassKInf_smul_id (by norm_num : (0 : ℝ) < A))
          (expTunableGain σ₀ lam) δ) := by
  intro τ ξ A B Dst κ vmax Dsf T σ₀ lam aL u_eq d δ x u u₀ x_nom u_zero u₀_zero z_lag
    k_ideal k_nom_pred
  have hτ : 0 < τ := by dsimp only [τ]; norm_num
  have hξ : 0 < ξ := by dsimp only [ξ]; norm_num
  have hA : 0 < A := by dsimp only [A]; norm_num
  have hT : 0 < T := by dsimp only [T]; norm_num
  have hσ₀ : 0 < σ₀ := by dsimp only [σ₀]; norm_num
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have h_val : ∀ t : ℝ, truckBarrier Dsf T (x t) = 2 := fun _ ↦ by
    dsimp only [Dsf, T, x]; rw [truckBarrier_apply, mkState3_zero, mkState3_one]; norm_num
  have hctrl_eq : ∀ t : ℝ,
      truckTissfDelayFreeCtrl A B κ Dst Dsf T vmax σ₀ lam t (x t) = u_eq := by
    intro t; apply input1_ext; dsimp only [truckTissfDelayFreeCtrl, u_eq]
    rw [tissfModify_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      truckNominalCtrl_apply_zero, lieDerivGTranspose_truckBarrier_zero, expTunableGain_apply,
      h_val t, mkInput1_zero, rangePolicy_def, speedPolicy_def]
    dsimp only [A, B, κ, Dst, vmax, T, σ₀, lam, x]
    rw [mkState3_zero, mkState3_one, mkState3_two]; norm_num; ring
  have hsol : IsCaratheodorySol
      (fun t z ↦ truckDrift aL t z + truckInputMatrix t z (u (t - τ) + d t)) x := by
    refine isCaratheodorySol_iff.mpr ⟨continuousOn_const, fun t _ ↦ ?_⟩
    have hrhs0 : ∀ s : ℝ,
        truckDrift aL s (x s) + truckInputMatrix s (x s) (u (s - τ) + d s) = 0 := fun s ↦ by
      apply state3_ext
      · dsimp only [x]; simp
      · dsimp only [u, u_eq, d]; simp
      · dsimp only [aL]; simp
    simp only [hrhs0, intervalIntegral.integral_zero, add_zero]; rfl
  have haL_lip : LocallyLipschitz aL := (LipschitzWith.const 0).locallyLipschitz
  have hpred_ideal : ∀ t ≥ (0 : ℝ),
      disturbedPredictorFlow (truckDrift aL) truckInputMatrix d τ τ t (x t)
        (historyShift τ u t) = x (t + τ) := fun t ht ↦
    (trajectory_eq_disturbedPredictorFlow (locallyLipschitz_truckDrift haL_lip)
      locallyLipschitz_truckInputMatrix aestronglyMeasurable_const
      (fun _ _ ↦ le_rfl) hτ (fun _ _ ↦ ⟨‖u_eq‖, fun _ _ ↦ le_rfl⟩)
      (Eventually.of_forall fun _ ↦ continuousAt_const) hsol ht ⟨hτ.le, le_rfl⟩).symm
  have htraj : IsDisturbedDelayedClosedLoopTraj (truckDrift aL) truckInputMatrix d τ u₀
      k_ideal x u := by
    refine isDisturbedDelayedClosedLoopTraj_iff.mpr
      ⟨fun θ ↦ by rw [InputHistory.eval_apply]; rfl,
        fun _ _ ↦ ⟨‖u_eq‖, fun _ _ ↦ le_rfl⟩,
        Eventually.of_forall fun _ ↦ continuousAt_const, fun t ht ↦ ?_, hsol⟩
    dsimp only [k_ideal]; rw [hpred_ideal t ht]; exact (hctrl_eq (t + τ)).symm
  have hsol_nom : IsCaratheodorySol
      (fun t z ↦ truckDrift aL t z + truckInputMatrix t z (u_zero (t - τ))) x_nom := by
    refine isCaratheodorySol_iff.mpr ⟨continuousOn_const, fun t _ ↦ ?_⟩
    have hrhs0 : ∀ s : ℝ,
        truckDrift aL s (x_nom s) + truckInputMatrix s (x_nom s) (u_zero (s - τ)) = 0 := fun s ↦ by
      apply state3_ext
      · dsimp only [x_nom]; simp
      · dsimp only [u_zero]; simp
      · dsimp only [aL]; simp
    simp only [hrhs0, intervalIntegral.integral_zero, add_zero]; rfl
  have htraj_nom : IsDelayedClosedLoopTraj (truckDrift aL) truckInputMatrix τ u₀_zero
      k_nom_pred x_nom u_zero := by
    refine isDelayedClosedLoopTraj_iff.mpr
      ⟨fun θ ↦ by rw [InputHistory.eval_apply]; rfl,
        fun _ _ ↦ ⟨0, fun _ _ ↦ norm_zero.le⟩,
        Eventually.of_forall fun _ ↦ continuousAt_const, fun t ht ↦ ?_, hsol_nom⟩
    have hpred_nom : predictorFlow (truckDrift aL) truckInputMatrix τ τ t (x_nom t)
        (historyShift τ u_zero t) = x_nom (t + τ) :=
      (trajectory_eq_predictorFlow (locallyLipschitz_truckDrift haL_lip)
        locallyLipschitz_truckInputMatrix hτ (fun _ _ ↦ ⟨0, fun _ _ ↦ norm_zero.le⟩)
        (Eventually.of_forall fun _ ↦ continuousAt_const) hsol_nom ht ⟨hτ.le, le_rfl⟩).symm
    dsimp only [k_nom_pred]; rw [hpred_nom]; apply input1_ext
    rw [truckNominalCtrl_apply_zero, rangePolicy_def, speedPolicy_def]
    dsimp only [A, B, κ, Dst, vmax, x_nom, u_zero]
    rw [mkState3_zero, mkState3_one, mkState3_two, PiLp.zero_apply]; norm_num
  have hsol_lag : IsCaratheodorySol (lagTruckField ξ τ aL u_zero) z_lag := by
    refine isCaratheodorySol_iff.mpr ⟨continuousOn_const, fun t _ ↦ ?_⟩
    have hrhs0 : ∀ s : ℝ, lagTruckField ξ τ aL u_zero s (z_lag s) = 0 := fun s ↦ by
      apply state4_ext <;> dsimp only [z_lag, aL, u_zero] <;> simp
    simp only [hrhs0, intervalIntegral.integral_zero, add_zero]; rfl
  have hsafe : ∀ t ≥ (0 : ℝ), x t ∈ safeSet (truckBarrier Dsf T) := fun t _ ↦ by
    rw [mem_safeSet_iff, h_val t]; norm_num
  refine ⟨hτ, hξ, hδ, fun t _ ↦ by rw [h_val t]; norm_num,
    isCBFWith_truck hT hA aL, isDelayCBFWith_truck hT hA aL,
    isTISSfCBFWith_truck hT hA hσ₀ aL, isDelayTISSfCBFWith_truck hT hA hσ₀ aL d,
    htraj, fun t _ z η ↦ tissfModify_satisfies_condition
      (barrierDeriv_truckNominalCtrl_ge hA.le hT (by norm_num) (by norm_num) (by norm_num) aL
        (t + τ) (disturbedPredictorFlow (truckDrift aL) truckInputMatrix d τ τ t z η)),
    htraj_nom, hsol_lag, hsafe, fun t ht ↦ ?_⟩
  exact safeSet_subset_issfSafeSet (truckBarrier Dsf T) (isExtendedClassKInf_smul_id hA)
    (expTunableGain_pos hσ₀ lam) δ (hsafe t ht)

end TruckTISSfAndTable1

end Papers.arxiv_2205_14567
