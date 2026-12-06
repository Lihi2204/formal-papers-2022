module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "Discrete and continuous dynamics of real $3$-dimensional nilpotent polynomial vector
   fields", arXiv:2209.06986v1, https://arxiv.org/abs/2209.06986v1, DOI:
   https://doi.org/10.1007/s00013-024-02085-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06986.ReducedSystem

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Maps.Basic
import Papers.arxiv_2209_06986.DisplacementMonotonicity
import Papers.arxiv_2209_06986.ReducedEscape

/-!
# Uniqueness of the Isochronous Periodic Surface for the Reduced System (13)

This file establishes the existence and strict set-equality uniqueness of the periodic (and
isochronous periodic) surface `cylSurface cStar` of the reduced system (13) from Section 4.1
(Case 3) of Castañeda and Rebollo-Perdomo (`arXiv:2209.06986`):
- Every trajectory of `Vred` outside `cylSurface cStar` escapes to infinity in both forward
  and backward time.
- Any periodic orbit is bounded and therefore cannot escape to infinity.
- An orbit-straightening shear homeomorphism `cylOrbitHomeomorph : (ℝ × Circle) ≃ₜ cylSurface cStar`
  maps each circle fiber `{x₀} × Circle` onto a periodic orbit of `Vred`.
- A two-ends topological obstruction proves that no closed connected proper subset of `ℝ` has
  product with `Circle` homeomorphic to `ℝ × Circle`, yielding strict set-equality uniqueness
  `S = cylSurface cStar` for every periodic surface `S` of `Vred`.

All proofs rely solely on standard Lean axioms.
-/

namespace Papers.arxiv_2209_06986

open Set Filter Topology Real MeasureTheory

public section

noncomputable section

/-! ### 1. The Unique Zero `cStar` and Escape Outside `cylSurface cStar` -/

/-- The unique zero `c* ∈ (0, 4/3)` of the displacement function `dispFun`. -/
def cStar : ℝ := Classical.choose existsUnique_dispFun_eq_zero

theorem cStar_mem : cStar ∈ Ioo (0 : ℝ) (4 / 3) :=
  (Classical.choose_spec existsUnique_dispFun_eq_zero).1.1

theorem dispFun_cStar : dispFun cStar = 0 :=
  (Classical.choose_spec existsUnique_dispFun_eq_zero).1.2

theorem cStar_unique {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (hL : dispFun c = 0) :
    c = cStar :=
  (Classical.choose_spec existsUnique_dispFun_eq_zero).2 c ⟨hc, hL⟩

/-- Every trajectory of `Vred` outside `cylSurface cStar` escapes to infinity in both time
directions. -/
theorem escapesToInfinityBoth_Vred_of_notMem_cylSurface_cStar {q : Fin 3 → ℝ}
    (hq : q ∉ cylSurface cStar) :
    EscapesToInfinityBoth Vred q := by
  by_cases hpa : (q 1, q 2) ∈ periodAnnulus
  · have hmem : q ∈ cylSurface (Hred q) := by
      rw [mem_cylSurface_iff, Hred_def]
      exact ⟨rfl, ((mem_periodAnnulus_iff _).mp hpa).2⟩
    have hc : Hred q ∈ Ioo (0 : ℝ) (4 / 3) := by
      rw [Hred_def]
      exact ((mem_periodAnnulus_iff _).mp hpa).1
    have hL : dispFun (Hred q) ≠ 0 := fun h0 => by
      have heq : Hred q = cStar := cStar_unique hc h0
      rw [heq] at hmem
      exact hq hmem
    exact escapesToInfinityBoth_Vred_of_dispFun_ne_zero hc hL hmem
  · exact escapesToInfinityBoth_Vred_of_notMem_periodAnnulus hpa

/-- A periodic orbit stays bounded and therefore cannot escape to infinity. -/
theorem not_escapesToInfinityBoth_of_isPeriodicOrbitWithPeriod {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hv : ContDiff ℝ 1 v) {p : Fin 3 → ℝ} {T : ℝ}
    (hper : IsPeriodicOrbitWithPeriod v p T) :
    ¬ EscapesToInfinityBoth v p := by
  rw [isPeriodicOrbitWithPeriod_iff] at hper
  obtain ⟨hT, hI, hadd, _⟩ := hper
  have hcont : Continuous (maxTrajectory v p) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_maxTrajectory hv p (hI ▸ mem_univ t)).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc 0 T))
  have hper_int : ∀ (n : ℤ) (t : ℝ), maxTrajectory v p (t + (n : ℝ) * T) = maxTrajectory v p t := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ k ih =>
      intro t; push_cast at ih ⊢
      rw [show t + ((k : ℝ) + 1) * T = (t + (k : ℝ) * T) + T by ring, hadd, ih]
    | pred k ih =>
      intro t; push_cast at ih ⊢
      have h1 := hadd (t + (-(k : ℝ) - 1) * T)
      rw [show t + (-(k : ℝ) - 1) * T + T = t + (-(k : ℝ)) * T by ring, ih] at h1
      exact h1.symm
  have hbdd : ∀ t : ℝ, ‖maxTrajectory v p t‖ ≤ M := fun t => by
    set n : ℤ := ⌊t / T⌋
    set r : ℝ := t - (n : ℝ) * T
    have hr0 : 0 ≤ r := by have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); linarith
    have hrT : r ≤ T := by have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); linarith
    have htr : maxTrajectory v p t = maxTrajectory v p r := by
      rw [show t = r + (n : ℝ) * T by ring, hper_int]
    rw [htr]
    exact hM r ⟨hr0, hrT⟩
  intro hboth
  obtain ⟨t₀, _, hge⟩ := (escapesToInfinityForward_iff.mp
    (escapesToInfinityBoth_iff.mp hboth).1) (M + 1)
  linarith [hge t₀ (hI ▸ mem_univ t₀) le_rfl, hbdd t₀]

/-! ### 2. Orbit-Straightening Shear Homeomorphism on `cylSurface cStar` -/

private def dispAntideriv (θ : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..θ, (yTrig cStar φ - 1) / omega cStar φ

private theorem continuous_dispIntegrand :
    Continuous (fun φ => (yTrig cStar φ - 1) / omega cStar φ) :=
  ((continuous_yTrig_theta cStar).sub continuous_const).div (continuous_omega_theta cStar)
    fun φ => ne_of_gt (omega_pos cStar_mem φ)

private theorem hasDerivAt_dispAntideriv (θ : ℝ) :
    HasDerivAt dispAntideriv ((yTrig cStar θ - 1) / omega cStar θ) θ :=
  intervalIntegral.integral_hasDerivAt_right (continuous_dispIntegrand.intervalIntegrable 0 θ)
    (continuous_dispIntegrand.stronglyMeasurableAtFilter volume (𝓝 θ))
    continuous_dispIntegrand.continuousAt

private theorem continuous_dispAntideriv : Continuous dispAntideriv :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_dispAntideriv θ).continuousAt

private theorem dispAntideriv_add_two_pi (θ : ℝ) :
    dispAntideriv (θ + 2 * Real.pi) = dispAntideriv θ := by
  have hper : ∀ φ, (yTrig cStar (φ + 2 * Real.pi) - 1) / omega cStar (φ + 2 * Real.pi) =
      (yTrig cStar φ - 1) / omega cStar φ := fun φ => by
    rw [yTrig_add_two_pi, omega_add_two_pi]
  have hall : ∀ s : ℝ, HasDerivAt
      (fun v => dispAntideriv (v + 2 * Real.pi) - dispAntideriv v) 0 s := fun s => by
    have h1 := (hasDerivAt_dispAntideriv (s + 2 * Real.pi)).comp s
      ((hasDerivAt_id s).add_const (2 * Real.pi))
    have hsub := h1.fun_sub (hasDerivAt_dispAntideriv s)
    simpa [Function.comp_def, hper s] using hsub
  have hconst : dispAntideriv (θ + 2 * Real.pi) - dispAntideriv θ =
      dispAntideriv (0 + 2 * Real.pi) - dispAntideriv 0 :=
    is_const_of_deriv_eq_zero (fun s => (hall s).differentiableAt)
      (fun s => (hall s).deriv) θ 0
  have hzero : dispAntideriv (0 + 2 * Real.pi) - dispAntideriv 0 = 0 := by
    have hred := redOrbit_add_period cStar_mem 0 0 0
    have hx := congrFun hred 0
    simp only [redOrbit_apply_zero, zero_add, Matrix.cons_val_zero, dispFun_cStar] at hx
    have h0 : angleTime cStar 0 = 0 := angleTime_zero cStar
    have h1 : thetaOfTime cStar (periodFun cStar) = 2 * Real.pi := by
      have := thetaOfTime_angleTime cStar_mem (2 * Real.pi)
      have ha : angleTime cStar (2 * Real.pi) = periodFun cStar := by
        simpa [h0] using angleTime_add_two_pi cStar_mem 0
      rwa [ha] at this
    have hth0 : thetaOfTime cStar 0 = 0 := by
      conv_lhs => rw [← h0]
      exact thetaOfTime_angleTime cStar_mem 0
    have hchg : ∫ s in (0 : ℝ)..(periodFun cStar), (yTrig cStar (thetaOfTime cStar s) - 1) =
        dispAntideriv (2 * Real.pi) := by
      have hd : ∀ s : ℝ, HasDerivAt
          (fun t => dispAntideriv (thetaOfTime cStar t))
          (yTrig cStar (thetaOfTime cStar s) - 1) s := fun s => by
        have hcomp := (hasDerivAt_dispAntideriv (thetaOfTime cStar s)).comp s
          (hasDerivAt_thetaOfTime cStar_mem s)
        have hom : omega cStar (thetaOfTime cStar s) ≠ 0 :=
          ne_of_gt (omega_pos cStar_mem _)
        have hv : (yTrig cStar (thetaOfTime cStar s) - 1) / omega cStar (thetaOfTime cStar s) *
            omega cStar (thetaOfTime cStar s) = yTrig cStar (thetaOfTime cStar s) - 1 :=
          div_mul_cancel₀ _ hom
        simpa [Function.comp_def, hv] using hcomp
      have hcont : Continuous (fun s => yTrig cStar (thetaOfTime cStar s) - 1) :=
        ((continuous_yTrig_theta cStar).comp (continuous_thetaOfTime cStar_mem)).sub
          continuous_const
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        (hcont.intervalIntegrable _ _), h1, hth0]
      simp [dispAntideriv]
    rw [h0] at hx
    simp only [add_zero, intervalIntegral.integral_same] at hx
    rw [hchg] at hx
    simpa [dispAntideriv] using hx
  linarith

private theorem dispAntideriv_add_int_mul_two_pi (θ : ℝ) (n : ℤ) :
    dispAntideriv (θ + (n : ℝ) * (2 * Real.pi)) = dispAntideriv θ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show θ + ((k : ℝ) + 1) * (2 * Real.pi) =
        (θ + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
      dispAntideriv_add_two_pi, ih]
  | pred k ih =>
    push_cast at ih ⊢
    have h := dispAntideriv_add_two_pi (θ + (-(k : ℝ) - 1) * (2 * Real.pi))
    rw [show θ + (-(k : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
      θ + (-(k : ℝ)) * (2 * Real.pi) by ring, ih] at h
    exact h.symm

private def dispCircle (u : Circle) : ℝ :=
  dispAntideriv (Complex.arg (u : ℂ))

private theorem dispCircle_exp (θ : ℝ) : dispCircle (Circle.exp θ) = dispAntideriv θ := by
  unfold dispCircle
  have hexp : Circle.exp (Complex.arg (Circle.exp θ : ℂ)) = Circle.exp θ :=
    Circle.exp_arg (Circle.exp θ)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
  rw [hm, dispAntideriv_add_int_mul_two_pi]

private theorem continuous_dispCircle : Continuous dispCircle := by
  let q : Icc (-Real.pi) Real.pi → Circle := fun t => Circle.exp t.1
  have hq_cont : Continuous q := Circle.exp.continuous.comp continuous_subtype_val
  have hq_surj : Function.Surjective q := fun u => by
    have harg := Complex.arg_mem_Ioc (u : ℂ)
    exact ⟨⟨Complex.arg (u : ℂ), ⟨le_of_lt harg.1, harg.2⟩⟩, Circle.exp_arg u⟩
  have hq_quot : Topology.IsQuotientMap q :=
    hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
  rw [hq_quot.continuous_iff]
  have hcomp : dispCircle ∘ q = fun t : Icc (-Real.pi) Real.pi => dispAntideriv t.1 := by
    ext t; exact dispCircle_exp t.1
  rw [hcomp]
  exact continuous_dispAntideriv.comp continuous_subtype_val

private def shearHomeomorph : (ℝ × Circle) ≃ₜ (ℝ × Circle) where
  toFun p := (p.1 + dispCircle p.2, p.2)
  invFun p := (p.1 - dispCircle p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun :=
    (continuous_fst.add (continuous_dispCircle.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun :=
    (continuous_fst.sub (continuous_dispCircle.comp continuous_snd)).prodMk continuous_snd

private def cylOrbitHomeomorph : (ℝ × Circle) ≃ₜ cylSurface cStar :=
  shearHomeomorph.trans (cylSurfaceHomeomorph cStar_mem)

private theorem cylOrbitHomeomorph_apply_exp (x₀ θ : ℝ) :
    (cylOrbitHomeomorph (x₀, Circle.exp θ) : Fin 3 → ℝ) =
      ![x₀ + dispAntideriv θ, yTrig cStar θ, zTrig cStar θ] := by
  have hval : (cylOrbitHomeomorph (x₀, Circle.exp θ) : Fin 3 → ℝ) =
      cylParam cStar (x₀ + dispCircle (Circle.exp θ), Circle.exp θ) := by
    simp only [cylOrbitHomeomorph, Homeomorph.trans_apply, cylSurfaceHomeomorph_apply_coe]
    rfl
  rw [hval, dispCircle_exp]
  ext i; fin_cases i
  · simp [cylParam_apply_zero]
  · simp [cylParam_apply_one, yTrig_def]
  · simp [cylParam_apply_two, zTrig_def, omega_def, omegaSq_def, yTrig_def]

private theorem redOrbit_eq_cylOrbitHomeomorph (x₀ τ : ℝ) :
    maxTrajectory Vred (cylOrbitHomeomorph (x₀, Circle.exp 0) : Fin 3 → ℝ) τ =
      (cylOrbitHomeomorph (x₀, Circle.exp (thetaOfTime cStar τ)) : Fin 3 → ℝ) := by
  have h0 : (cylOrbitHomeomorph (x₀, Circle.exp 0) : Fin 3 → ℝ) =
      ![x₀, yTrig cStar 0, zTrig cStar 0] := by
    rw [cylOrbitHomeomorph_apply_exp]
    simp [dispAntideriv]
  rw [h0, maxTrajectory_Vred_eq_redOrbit cStar_mem, cylOrbitHomeomorph_apply_exp]
  have h0th : angleTime cStar 0 = 0 := angleTime_zero cStar
  have hth0 : thetaOfTime cStar 0 = 0 := by
    conv_lhs => rw [← h0th]
    exact thetaOfTime_angleTime cStar_mem 0
  have hchg : ∫ s in (0 : ℝ)..τ, (yTrig cStar (thetaOfTime cStar s) - 1) =
      dispAntideriv (thetaOfTime cStar τ) := by
    have hd : ∀ s : ℝ, HasDerivAt (fun t => dispAntideriv (thetaOfTime cStar t))
        (yTrig cStar (thetaOfTime cStar s) - 1) s := fun s => by
      have hcomp := (hasDerivAt_dispAntideriv (thetaOfTime cStar s)).comp s
        (hasDerivAt_thetaOfTime cStar_mem s)
      have hom : omega cStar (thetaOfTime cStar s) ≠ 0 := ne_of_gt (omega_pos cStar_mem _)
      have hv : (yTrig cStar (thetaOfTime cStar s) - 1) / omega cStar (thetaOfTime cStar s) *
          omega cStar (thetaOfTime cStar s) = yTrig cStar (thetaOfTime cStar s) - 1 :=
        div_mul_cancel₀ _ hom
      simpa [Function.comp_def, hv] using hcomp
    have hcont : Continuous (fun s => yTrig cStar (thetaOfTime cStar s) - 1) :=
      ((continuous_yTrig_theta cStar).comp (continuous_thetaOfTime cStar_mem)).sub continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hcont.intervalIntegrable _ _), hth0]
    simp [dispAntideriv]
  ext i; fin_cases i
  · simp [redOrbit_apply_zero, h0th, hchg]
  · simp [redOrbit_apply_one, h0th]
  · simp [redOrbit_apply_two, h0th]

/-! ### 3. Two-Ends Obstruction and Strict Uniqueness -/

private theorem not_isCompact_real_prod_circle : ¬ IsCompact (univ : Set (ℝ × Circle)) := by
  intro hc
  have hR : IsCompact (univ : Set ℝ) := by
    have himg : Prod.fst '' (univ : Set (ℝ × Circle)) = univ := by
      ext x; exact ⟨fun _ => mem_univ _, fun _ => ⟨(x, 1), mem_univ _, rfl⟩⟩
    rw [← himg]
    exact hc.image continuous_fst
  obtain ⟨M, hM⟩ := hR.isBounded.subset_closedBall (0 : ℝ)
  have := hM (mem_univ (M + 1))
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  linarith [le_abs_self (M + 1)]

private theorem not_homeomorph_Ici_prod_circle (a : ℝ) :
    IsEmpty ((ℝ × Circle) ≃ₜ (Ici a × Circle)) := by
  refine ⟨fun h => ?_⟩
  let K : Set (ℝ × Circle) := ({0} : Set ℝ) ×ˢ (univ : Set Circle)
  have hK_comp : IsCompact K := isCompact_singleton.prod isCompact_univ
  have hK_img : IsCompact ((fun p : Ici a × Circle => (p.1 : ℝ)) '' (h '' K)) :=
    (hK_comp.image h.continuous).image (continuous_subtype_val.comp continuous_fst)
  obtain ⟨M₀, hM₀⟩ := hK_img.isBounded.subset_closedBall (0 : ℝ)
  set M := max a (M₀ + 1)
  have hM_gt : ∀ p ∈ K, (h p).1.1 < M := fun p hp => by
    have hm := hM₀ ⟨h p, ⟨p, hp, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    have := le_abs_self (h p).1.1
    linarith [le_max_right a (M₀ + 1)]
  let U : Set (Ici a × Circle) := {q | M < q.1.1}
  have hU_conn : IsConnected U := by
    have hIoi : IsConnected (Ioi M) := isConnected_Ioi
    let f : ℝ × Circle → Ici a × Circle := fun p => (⟨max a p.1, le_max_left _ _⟩, p.2)
    have hf : Continuous f :=
      ((continuous_const.max continuous_fst).subtype_mk _).prodMk continuous_snd
    have himg : f '' (Ioi M ×ˢ (univ : Set Circle)) = U := by
      ext ⟨⟨x, hx⟩, u⟩
      simp only [mem_image, mem_prod, mem_Ioi, mem_univ, and_true, U, mem_ofPred_eq, f,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨y, v⟩, hy, heq1, rfl⟩
        have hval : max a y = x := congrArg Subtype.val heq1
        have hlt : M < y := hy
        linarith [le_max_right a y]
      · intro hlt
        exact ⟨(x, u), hlt, Subtype.ext (max_eq_right hx), rfl⟩
    rw [← himg]
    exact (hIoi.prod isConnected_univ).image f hf.continuousOn
  have hU_disj : ∀ q ∈ U, (h.symm q).1 ≠ 0 := fun q hq h0 => by
    have hmem : h.symm q ∈ K := ⟨h0, mem_univ _⟩
    have hlt := hM_gt (h.symm q) hmem
    rw [h.apply_symm_apply] at hlt
    exact not_lt_of_ge (le_of_lt hq) hlt
  have hpre_conn : IsConnected (Prod.fst '' (h.symm '' U)) :=
    (hU_conn.image h.symm h.symm.continuous.continuousOn).image Prod.fst continuous_fst.continuousOn
  have hpre_ne0 : (0 : ℝ) ∉ Prod.fst '' (h.symm '' U) := by
    rintro ⟨p, ⟨q, hqU, rfl⟩, hp0⟩
    exact hU_disj q hqU hp0
  let B : Set (Ici a × Circle) := {q | q.1.1 ≤ M}
  have hB_comp : IsCompact B := by
    let g : ℝ × Circle → Ici a × Circle := fun p => (⟨max a p.1, le_max_left _ _⟩, p.2)
    have hg : Continuous g :=
      ((continuous_const.max continuous_fst).subtype_mk _).prodMk continuous_snd
    have himg : g '' (Icc a M ×ˢ (univ : Set Circle)) = B := by
      ext ⟨⟨x, hx⟩, u⟩
      simp only [mem_image, mem_prod, mem_Icc, mem_univ, and_true, B, mem_ofPred_eq, g,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨y, v⟩, hy, heq1, rfl⟩
        have hval : max a y = x := congrArg Subtype.val heq1
        have hle : max a y ≤ M := max_le (le_max_left _ _) hy.2
        linarith
      · intro hle
        exact ⟨(x, u), ⟨hx, hle⟩, Subtype.ext (max_eq_right hx), rfl⟩
    rw [← himg]
    exact (isCompact_Icc.prod isCompact_univ).image hg
  have hB_pre_comp : IsCompact (Prod.fst '' (h.symm '' B)) :=
    (hB_comp.image h.symm.continuous).image continuous_fst
  obtain ⟨R, hR⟩ := hB_pre_comp.isBounded.subset_closedBall (0 : ℝ)
  have hpos_or_neg : (∀ x ∈ Prod.fst '' (h.symm '' U), 0 < x) ∨
      (∀ x ∈ Prod.fst '' (h.symm '' U), x < 0) := by
    obtain ⟨x₀, hx₀⟩ := hpre_conn.nonempty
    have hx₀_ne : x₀ ≠ 0 := fun h0 => hpre_ne0 (h0 ▸ hx₀)
    rcases lt_or_gt_of_ne hx₀_ne with hx₀_neg | hx₀_pos
    · right; intro x hx
      by_contra hge; push Not at hge
      exact hpre_ne0 (hpre_conn.isPreconnected.ordConnected.out hx₀ hx ⟨le_of_lt hx₀_neg, hge⟩)
    · left; intro x hx
      by_contra hle; push Not at hle
      exact hpre_ne0 (hpre_conn.isPreconnected.ordConnected.out hx hx₀ ⟨hle, le_of_lt hx₀_pos⟩)
  rcases hpos_or_neg with hall_pos | hall_neg
  · set p : ℝ × Circle := (-(|R| + 1), 1)
    have hpB : h p ∈ B := by
      by_contra hnot; dsimp [B] at hnot; push Not at hnot
      have hmem : p.1 ∈ Prod.fst '' (h.symm '' U) :=
        ⟨p, ⟨h p, hnot, h.symm_apply_apply p⟩, rfl⟩
      have := hall_pos p.1 hmem
      dsimp [p] at this; linarith [abs_nonneg R]
    have hm := hR ⟨p, ⟨h p, hpB, h.symm_apply_apply p⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    dsimp [p] at hm
    rw [abs_neg, abs_of_nonneg (by positivity)] at hm
    linarith [le_abs_self R]
  · set p : ℝ × Circle := (|R| + 1, 1)
    have hpB : h p ∈ B := by
      by_contra hnot; dsimp [B] at hnot; push Not at hnot
      have hmem : p.1 ∈ Prod.fst '' (h.symm '' U) :=
        ⟨p, ⟨h p, hnot, h.symm_apply_apply p⟩, rfl⟩
      have := hall_neg p.1 hmem
      dsimp [p] at this; linarith [abs_nonneg R]
    have hm := hR ⟨p, ⟨h p, hpB, h.symm_apply_apply p⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    dsimp [p] at hm
    rw [abs_of_nonneg (by positivity)] at hm
    linarith [le_abs_self R]

private theorem closed_connected_cylinder_eq_univ {A : Set ℝ} (hA_closed : IsClosed A)
    (hA_conn : IsConnected A) (hhomeo : Nonempty ((ℝ × Circle) ≃ₜ (A × Circle))) :
    A = univ := by
  obtain ⟨h⟩ := hhomeo
  have hord := hA_conn.isPreconnected.ordConnected
  by_cases hbb : BddBelow A
  · by_cases hba : BddAbove A
    · exfalso
      have hA_comp : IsCompact A :=
        isCompact_Icc.of_isClosed_subset hA_closed fun x hx =>
          ⟨csInf_le hbb hx, le_csSup hba hx⟩
      have hAC_comp : IsCompact (univ : Set (A × Circle)) := by
        have : CompactSpace A := isCompact_iff_compactSpace.mp hA_comp
        exact isCompact_univ
      have hRC_comp : IsCompact (univ : Set (ℝ × Circle)) := by
        have himg : h.symm '' (univ : Set (A × Circle)) = univ := by
          rw [Set.image_univ]; exact h.symm.surjective.range_eq
        rw [← himg]
        exact hAC_comp.image h.symm.continuous
      exact not_isCompact_real_prod_circle hRC_comp
    · exfalso
      set a := sInf A
      have ha_mem : a ∈ A := hA_closed.csInf_mem hA_conn.nonempty hbb
      have hA_eq : A = Ici a := by
        ext x; constructor
        · exact fun hx => csInf_le hbb hx
        · intro hx
          rw [not_bddAbove_iff] at hba
          obtain ⟨y, hyA, hxy⟩ := hba x
          exact hord.out ha_mem hyA ⟨hx, le_of_lt hxy⟩
      have heq : (A × Circle) ≃ₜ (Ici a × Circle) :=
        (Homeomorph.setCongr hA_eq).prodCongr (Homeomorph.refl Circle)
      exact (not_homeomorph_Ici_prod_circle a).false (h.trans heq)
  · by_cases hba : BddAbove A
    · exfalso
      set b := sSup A
      have hb_mem : b ∈ A := hA_closed.csSup_mem hA_conn.nonempty hba
      have hA_eq : A = Iic b := by
        ext x; constructor
        · exact fun hx => le_csSup hba hx
        · intro hx
          rw [not_bddBelow_iff] at hbb
          obtain ⟨y, hyA, hyx⟩ := hbb x
          exact hord.out hyA hb_mem ⟨le_of_lt hyx, hx⟩
      let negH : Iic b ≃ₜ Ici (-b) :=
        { toFun := fun x => ⟨-x.1, by have hxb : x.1 ≤ b := x.2; change -b ≤ -x.1; linarith⟩
          invFun := fun x => ⟨-x.1, by have hxb : -b ≤ x.1 := x.2; change -x.1 ≤ b; linarith⟩
          left_inv := fun x => Subtype.ext (neg_neg x.1)
          right_inv := fun x => Subtype.ext (neg_neg x.1)
          continuous_toFun := continuous_subtype_val.neg.subtype_mk (fun x => by
            have hxb : x.1 ≤ b := x.2; change -b ≤ -x.1; linarith)
          continuous_invFun := continuous_subtype_val.neg.subtype_mk (fun x => by
            have hxb : -b ≤ x.1 := x.2; change -x.1 ≤ b; linarith) }
      have heq : (A × Circle) ≃ₜ (Ici (-b) × Circle) :=
        ((Homeomorph.setCongr hA_eq).trans negH).prodCongr (Homeomorph.refl Circle)
      exact (not_homeomorph_Ici_prod_circle (-b)).false (h.trans heq)
    · ext x; simp only [mem_univ, iff_true]
      rw [not_bddBelow_iff] at hbb
      rw [not_bddAbove_iff] at hba
      obtain ⟨y₁, hy₁, h1⟩ := hbb x
      obtain ⟨y₂, hy₂, h2⟩ := hba x
      exact hord.out hy₁ hy₂ ⟨le_of_lt h1, le_of_lt h2⟩

/-- Strict set-equality uniqueness: any periodic surface of `Vred` coincides with
`cylSurface cStar`. -/
theorem eq_cylSurface_cStar_of_isPeriodicSurface {S : Set (Fin 3 → ℝ)}
    (hS : IsPeriodicSurface Vred S) : S = cylSurface cStar := by
  rw [isPeriodicSurface_iff] at hS
  obtain ⟨⟨hhomeo⟩, hS_closed, hS_inv, hS_per⟩ := hS
  have hsub : S ⊆ cylSurface cStar := by
    intro q hq
    by_contra hnot
    obtain ⟨T, hT⟩ := hS_per q hq
    exact not_escapesToInfinityBoth_of_isPeriodicOrbitWithPeriod contDiff_Vred hT
      (escapesToInfinityBoth_Vred_of_notMem_cylSurface_cStar hnot)
  let A : Set ℝ := {x₀ : ℝ | (cylOrbitHomeomorph (x₀, Circle.exp 0) : Fin 3 → ℝ) ∈ S}
  have hS_fiber : ∀ x₀ : ℝ, ∀ u : Circle,
      (cylOrbitHomeomorph (x₀, u) : Fin 3 → ℝ) ∈ S ↔ x₀ ∈ A := by
    intro x₀ u
    set θ := Complex.arg (u : ℂ)
    have hu : Circle.exp θ = u := Circle.exp_arg u
    constructor
    · intro hmem
      have hτ := redOrbit_eq_cylOrbitHomeomorph x₀ (angleTime cStar θ)
      rw [thetaOfTime_angleTime cStar_mem, hu] at hτ
      have hback : maxTrajectory Vred (cylOrbitHomeomorph (x₀, u) : Fin 3 → ℝ)
          (-angleTime cStar θ) = (cylOrbitHomeomorph (x₀, Circle.exp 0) : Fin 3 → ℝ) := by
        have hshift : maxTrajectory Vred (cylOrbitHomeomorph (x₀, u) : Fin 3 → ℝ)
            (-angleTime cStar θ) =
            maxTrajectory Vred (cylOrbitHomeomorph (x₀, Circle.exp 0) : Fin 3 → ℝ)
              (-angleTime cStar θ + angleTime cStar θ) := by
          have hglob : ∀ t : ℝ, HasDerivAt
              (fun s => maxTrajectory Vred (cylOrbitHomeomorph (x₀, Circle.exp 0) : Fin 3 → ℝ)
                (s + angleTime cStar θ))
              (Vred (maxTrajectory Vred (cylOrbitHomeomorph (x₀, Circle.exp 0) : Fin 3 → ℝ)
                (t + angleTime cStar θ))) t := fun t => by
            have h1 := hasDerivAt_maxTrajectory contDiff_Vred
              (cylOrbitHomeomorph (x₀, Circle.exp 0) : Fin 3 → ℝ)
              (maxInterval_Vred_eq_univ cStar_mem (cylOrbitHomeomorph (x₀, Circle.exp 0)).2 ▸
                mem_univ (t + angleTime cStar θ))
            have h2 : HasDerivAt (fun s : ℝ => s + angleTime cStar θ) 1 t :=
              (hasDerivAt_id t).add_const _
            simpa [Function.comp_def, one_smul] using h1.scomp t h2
          have h0val : maxTrajectory Vred (cylOrbitHomeomorph (x₀, Circle.exp 0) : Fin 3 → ℝ)
              (0 + angleTime cStar θ) = (cylOrbitHomeomorph (x₀, u) : Fin 3 → ℝ) := by
            simpa using hτ
          rw [← h0val]
          exact maxTrajectory_eq_of_global contDiff_Vred hglob (-angleTime cStar θ)
        rw [hshift, neg_add_cancel, maxTrajectory_zero]
      change (cylOrbitHomeomorph (x₀, Circle.exp 0) : Fin 3 → ℝ) ∈ S
      rw [← hback]
      exact hS_inv _ hmem (-angleTime cStar θ)
    · intro hx₀
      have hτ := redOrbit_eq_cylOrbitHomeomorph x₀ (angleTime cStar θ)
      rw [thetaOfTime_angleTime cStar_mem, hu] at hτ
      rw [← hτ]
      exact hS_inv _ hx₀ (angleTime cStar θ)
  have hA_closed : IsClosed A := by
    have hcont : Continuous (fun x₀ : ℝ => (cylOrbitHomeomorph (x₀, Circle.exp 0) : Fin 3 → ℝ)) :=
      continuous_subtype_val.comp (cylOrbitHomeomorph.continuous.comp
        (continuous_id.prodMk continuous_const))
    exact hS_closed.preimage hcont
  let eAC : (A × Circle) ≃ₜ S :=
    { toFun := fun p => ⟨(cylOrbitHomeomorph (p.1.1, p.2) : Fin 3 → ℝ),
        (hS_fiber p.1.1 p.2).mpr p.1.2⟩
      invFun := fun q =>
        let r := cylOrbitHomeomorph.symm ⟨q.1, hsub q.2⟩
        (⟨r.1, (hS_fiber r.1 r.2).mp (by
          have h1 := cylOrbitHomeomorph.apply_symm_apply ⟨q.1, hsub q.2⟩
          exact (congrArg Subtype.val h1).symm ▸ q.2)⟩, r.2)
      left_inv := fun ⟨⟨x₀, hx₀⟩, u⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          change (cylOrbitHomeomorph.symm (cylOrbitHomeomorph (x₀, u))).1 = x₀
          rw [cylOrbitHomeomorph.symm_apply_apply]
        · change (cylOrbitHomeomorph.symm (cylOrbitHomeomorph (x₀, u))).2 = u
          rw [cylOrbitHomeomorph.symm_apply_apply]
      right_inv := fun ⟨q, hq⟩ => by
        apply Subtype.ext
        change (cylOrbitHomeomorph (cylOrbitHomeomorph.symm ⟨q, hsub hq⟩) : Fin 3 → ℝ) = q
        exact congrArg Subtype.val (cylOrbitHomeomorph.apply_symm_apply ⟨q, hsub hq⟩)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp (cylOrbitHomeomorph.continuous.comp
          (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd))
      continuous_invFun := by
        have hinv_cont : Continuous (fun q : S => cylOrbitHomeomorph.symm ⟨q.1, hsub q.2⟩) :=
          cylOrbitHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
        exact ((continuous_fst.comp hinv_cont).subtype_mk _).prodMk
          (continuous_snd.comp hinv_cont) }
  have hRC_conn : IsConnected (univ : Set (ℝ × Circle)) := isConnected_univ
  have hA_conn : IsConnected A := by
    have hcomp : Continuous (fun p : ℝ × Circle => ((eAC.symm (hhomeo p)).1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp (eAC.symm.continuous.comp hhomeo.continuous))
    have himg : (fun p : ℝ × Circle => ((eAC.symm (hhomeo p)).1 : ℝ)) '' univ = A := by
      ext x; constructor
      · rintro ⟨p, _, rfl⟩; exact (eAC.symm (hhomeo p)).1.2
      · intro hx
        refine ⟨hhomeo.symm (eAC (⟨x, hx⟩, 1)), mem_univ _, ?_⟩
        simp
    rw [← himg]
    exact hRC_conn.image _ hcomp.continuousOn
  have hA_univ : A = univ :=
    closed_connected_cylinder_eq_univ hA_closed hA_conn ⟨hhomeo.trans eAC.symm⟩
  refine Set.Subset.antisymm hsub fun q hq => ?_
  set r := cylOrbitHomeomorph.symm ⟨q, hq⟩
  have hr : (cylOrbitHomeomorph r : Fin 3 → ℝ) = q :=
    congrArg Subtype.val (cylOrbitHomeomorph.apply_symm_apply ⟨q, hq⟩)
  rw [← hr]
  exact (hS_fiber r.1 r.2).mpr (hA_univ ▸ mem_univ r.1)

/-- Existence and strict uniqueness of the isochronous periodic surface of the reduced system
(13), with common minimal period `periodFun cStar`. -/
theorem existsUnique_isIsochronousPeriodicSurface_Vred :
    (∃! S : Set (Fin 3 → ℝ), IsPeriodicSurface Vred S) ∧
    IsIsochronousPeriodicSurface Vred (cylSurface cStar) (periodFun cStar) ∧
    (∀ q ∉ cylSurface cStar, EscapesToInfinityBoth Vred q) := by
  have hiso := isIsochronousPeriodicSurface_cylSurface cStar_mem dispFun_cStar
  have hper : IsPeriodicSurface Vred (cylSurface cStar) := by
    rw [isIsochronousPeriodicSurface_iff] at hiso
    rw [isPeriodicSurface_iff]
    exact ⟨hiso.1, hiso.2.1, hiso.2.2.1, fun q hq => ⟨periodFun cStar, hiso.2.2.2 q hq⟩⟩
  exact ⟨⟨cylSurface cStar, hper, fun S hS => eq_cylSurface_cStar_of_isPeriodicSurface hS⟩,
    hiso, fun q hq => escapesToInfinityBoth_Vred_of_notMem_cylSurface_cStar hq⟩

end

end

end Papers.arxiv_2209_06986
