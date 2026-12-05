module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217 (v1),
   https://arxiv.org/abs/2210.14217v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2210_14217.Characteristics
public import Papers.arxiv_2210_14217.FastTransient
public import Papers.arxiv_2210_14217.InnerComposite
public import Papers.arxiv_2210_14217.LinearExpCases
public import Papers.arxiv_2210_14217.LowO2Verification
public import Papers.arxiv_2210_14217.MicrofluidicHighO2
public import Papers.arxiv_2210_14217.MicrofluidicLowO2
public import Papers.arxiv_2210_14217.MicrofluidicWeakCons
public import Papers.arxiv_2210_14217.Model
public import Papers.arxiv_2210_14217.OscillatoryAsymptotics
public import Papers.arxiv_2210_14217.OuterVerification
public import Papers.arxiv_2210_14217.QuadraticCases
public import Papers.arxiv_2210_14217.QuadraticPosCase

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional Non-Degenerate Joint Witnesses and Regime Instantiations

Concrete, non-degenerate joint witnesses and parameter-regime instantiations (Figures 3, 5–7, 10,
11) for
`Papers.arxiv_2210_14217`, verified under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2210_14217

private lemma hasDerivAt_sin_pi (x : ℝ) :
    HasDerivAt (fun y ↦ Real.sin (Real.pi * y)) (Real.pi * Real.cos (Real.pi * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id' x).const_mul Real.pi)

private lemma hasDerivAt_cos_pi (x : ℝ) :
    HasDerivAt (fun y ↦ Real.cos (Real.pi * y)) (-Real.pi * Real.sin (Real.pi * x)) x := by
  simpa [Function.comp_def, mul_comm, mul_neg] using
    (Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id' x).const_mul Real.pi)

private lemma exp_sin_pi_derivs (c t x : ℝ) :
    let q : ℝ → ℝ → ℝ := fun τ y ↦ Real.exp (-c * τ) * Real.sin (Real.pi * y)
    HasDerivAt (fun s ↦ q s x) (-c * q t x) t ∧
      HasDerivAt (q t) (Real.pi * Real.exp (-c * t) * Real.cos (Real.pi * x)) x ∧
      HasDerivAt (deriv (q t)) (-(Real.pi ^ 2) * q t x) x := by
  intro q
  have hqx : ∀ y, HasDerivAt (q t) (Real.pi * Real.exp (-c * t) * Real.cos (Real.pi * y)) y :=
    fun y ↦ ((hasDerivAt_sin_pi y).const_mul _).congr_deriv (by ring)
  rw [show deriv (q t) = fun y ↦ Real.pi * Real.exp (-c * t) * Real.cos (Real.pi * y) from
    funext fun y ↦ (hqx y).deriv]
  exact ⟨(((hasDerivAt_id' t).const_mul (-c)).exp.mul_const _).congr_deriv (by dsimp [q]; ring),
    hqx x, ((hasDerivAt_cos_pi x).const_mul _).congr_deriv (by dsimp [q]; ring)⟩

/-! ### 1. Dimensional-to-dimensionless microfluidic bridge -/

/-- Joint witness for `IsReducedDimSol`, `HasDimMicrofluidicBC`,
`IsDimensionlessMicrofluidicSol`, and `HasDimensionlessMicrofluidicBC`. -/
theorem dim_to_dimless_joint_witness :
    let B : ℝ → ℝ → ℝ := fun T X ↦ (1 / 4 : ℝ) * Real.exp (-T - X)
    let C_n : ℝ → ℝ → ℝ := fun T X ↦ Real.exp (B T X)
    let M_g : ℝ → ℝ := fun b ↦ -b / (2 - Real.exp b)
    let W : ℝ → ℝ → ℝ := fun b _ ↦ 2 * b
    let B_L : ℝ → ℝ := fun T ↦ (1 / 4 : ℝ) * Real.exp (-T)
    let B_R : ℝ → ℝ := fun T ↦ (1 / 4 : ℝ) * Real.exp (-T - 2)
    (∀ T ∈ Ioo (0 : ℝ) 1, ∀ X ∈ Ioo (0 : ℝ) 2, 0 < C_n T X ∧ 0 < B T X) ∧
      C_n 0 0 ≠ C_n 1 0 ∧ C_n 0 0 ≠ C_n 0 1 ∧ B 0 0 ≠ B 1 0 ∧ B 0 0 ≠ B 0 1 ∧
      IsReducedDimSol 1 1 2 2 1 1 M_g W (Ioo 0 1) (Ioo 0 2) C_n B ∧
      HasDimMicrofluidicBC 1 1 2 B_L B_R (Ioo 0 1) C_n B ∧
      IsDimensionlessMicrofluidicSol (piOne 1 2 2) (piTwo 1 3 2 2)
        (piThree 1 2 2) (piFour 1 2 3) (dimlessGrowth M_g 3) (dimlessConsumption W 3 2)
        (Ioo 0 (2 * 1)) (Ioo 0 1) (rescaledField 2 2 2 C_n) (rescaledField 3 2 2 B) ∧
      HasDimensionlessMicrofluidicBC (piOne 1 2 2) (piTwo 1 3 2 2)
        (fun t ↦ B_L (t / 2) / 3) (fun t ↦ B_R (t / 2) / 3)
        (Ioo 0 (2 * 1)) (rescaledField 2 2 2 C_n) (rescaledField 3 2 2 B) := by
  intro B C_n M_g W B_L B_R
  have hBT : ∀ T X, HasDerivAt (fun S ↦ B S X) (-B T X) T := fun T X ↦
    (((hasDerivAt_id' T).neg.sub_const X).exp.const_mul _).congr_deriv (by dsimp [B]; ring)
  have hBX : ∀ T X, HasDerivAt (B T) (-B T X) X := fun T X ↦
    (((hasDerivAt_const X (-T)).sub (hasDerivAt_id' X)).exp.const_mul _).congr_deriv
      (by dsimp [B]; ring)
  have hCnT : ∀ T X, HasDerivAt (fun S ↦ C_n S X) (-(B T X * C_n T X)) T :=
    fun T X ↦ ((hBT T X).exp).congr_deriv (by dsimp [C_n]; ring)
  have hCnX : ∀ T X, HasDerivAt (C_n T) (-(B T X * C_n T X)) X :=
    fun T X ↦ ((hBX T X).exp).congr_deriv (by dsimp [C_n]; ring)
  have hflux0 : ∀ T, dimCellFlux 1 1 C_n B T = fun _ ↦ 0 := fun T ↦ by
    ext X; simp only [dimCellFlux_apply, (hCnX T X).deriv, (hBX T X).deriv]; ring
  have hexp14 : Real.exp (1 / 4 : ℝ) < 2 := lt_of_pow_lt_pow_left₀ 4 (by positivity)
    (by rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num))
  have hred : IsReducedDimSol 1 1 2 2 1 1 M_g W (Ioo 0 1) (Ioo 0 2) C_n B := by
    rw [isReducedDimSol_iff]; intro T hT X hX
    have hB_lt : B T X < 1 / 4 := by
      have := Real.exp_lt_one_iff.mpr (by linarith [hT.1, hX.1] : -T - X < 0); dsimp [B]; linarith
    have hden : 2 - Real.exp (B T X) ≠ 0 := by linarith [Real.exp_lt_exp.mpr hB_lt]
    have hB2 : HasDerivAt (fun Y ↦ 1 * deriv (B T) Y) (B T X) X := by
      rw [show deriv (B T) = fun Y ↦ -B T Y from funext fun Y ↦ (hBX T Y).deriv]
      simpa using ((hBX T X).neg.const_mul 1).congr_deriv (by ring)
    refine ⟨(hCnT T X).differentiableAt, (hBT T X).differentiableAt, (hCnX T X).differentiableAt,
      (hBX T X).differentiableAt, by rw [hflux0 T]; exact differentiableAt_const 0,
      hB2.differentiableAt, ?_, ?_⟩
    · rw [(hCnT T X).deriv, hflux0 T, deriv_const]; dsimp only [M_g, C_n]; field_simp [hden]; ring
    · rw [(hBT T X).deriv, hB2.deriv]; dsimp only [W]; ring
  have hbc : HasDimMicrofluidicBC 1 1 2 B_L B_R (Ioo 0 1) C_n B := by
    rw [hasDimMicrofluidicBC_iff]; intro T _
    exact ⟨(hCnX T 0).differentiableAt, (hBX T 0).differentiableAt, (hCnX T 2).differentiableAt,
      (hBX T 2).differentiableAt, by rw [hflux0 T], by rw [hflux0 T], by simp [B, B_L],
      by simp [B, B_R]⟩
  have hne : Real.exp (0 : ℝ) ≠ Real.exp (-1) := fun h ↦ absurd (Real.exp_injective h) (by norm_num)
  refine ⟨fun T _ X _ ↦ ⟨Real.exp_pos _, by dsimp [B]; positivity⟩,
    fun h ↦ hne (by have h1 := Real.exp_injective h; dsimp [B] at h1; linarith),
    fun h ↦ hne (by have h1 := Real.exp_injective h; dsimp [B] at h1; linarith),
    fun h ↦ hne (by dsimp [B] at h; linarith), fun h ↦ hne (by dsimp [B] at h; linarith),
    hred, hbc, isDimensionlessMicrofluidicSol_of_isReducedDimSol (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun t ht ↦ mem_Ioo.2 ⟨div_pos ht.1 (by norm_num), (div_lt_iff₀' (by norm_num)).mpr ht.2⟩)
      (fun x hx ↦ mem_Ioo.2 ⟨mul_pos (by norm_num) hx.1, by linarith [hx.2]⟩) hred,
    hasDimensionlessMicrofluidicBC_of_hasDimMicrofluidicBC (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun t ht ↦ mem_Ioo.2 ⟨div_pos ht.1 (by norm_num),
        (div_lt_iff₀' (by norm_num)).mpr ht.2⟩) hbc⟩

/-! ### 2. Parabolic chemotaxis PDE with zero-flux BCs and initial condition -/

/-- Joint witness for `IsChemotaxisParabolicSol`, `HasZeroFluxBC`, and `HasInitialCondition`. -/
theorem parabolic_chemotaxis_joint_witness :
    let u : ℝ → ℝ → ℝ := fun t x ↦ (1 / 4 : ℝ) * Real.exp (-t) * (2 + Real.cos (Real.pi * x))
    let α : ℝ → ℝ → ℝ := fun _ x ↦ Real.sin (Real.pi * x)
    let β : ℝ → ℝ → ℝ := fun t x ↦
      (-(2 + Real.cos (Real.pi * x)) + Real.pi * (Real.cos (Real.pi * x) *
          (2 + Real.cos (Real.pi * x)) - Real.sin (Real.pi * x) ^ 2) +
        Real.pi ^ 2 * Real.cos (Real.pi * x)) / ((2 + Real.cos (Real.pi * x)) * (1 - u t x))
    let u₀ : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * (2 + Real.cos (Real.pi * x))
    (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ, 0 < u t x ∧ u t x < 1) ∧ u 0 0 ≠ u 1 0 ∧ u 0 0 ≠ u 0 1 ∧
      IsChemotaxisParabolicSol α β 1 (Ici 0) (Ioo 0 1) u ∧
      HasZeroFluxBC α 1 1 (Ici 0) u ∧ HasInitialCondition u₀ (Ioo 0 1) u := by
  intro u α β u₀
  have hux : ∀ t x, HasDerivAt (u t) (-(Real.pi / 4) * Real.exp (-t) * Real.sin (Real.pi * x)) x :=
    fun t x ↦ (((hasDerivAt_cos_pi x).const_add 2).const_mul _).congr_deriv (by ring)
  have hut : ∀ t x, HasDerivAt (fun s ↦ u s x) (-u t x) t := fun t x ↦
    ((((hasDerivAt_id' t).neg.exp).const_mul _).mul_const _).congr_deriv (by dsimp [u]; ring)
  have huxx : ∀ t x, HasDerivAt (deriv (u t))
      (-(Real.pi ^ 2 / 4) * Real.exp (-t) * Real.cos (Real.pi * x)) x := fun t x ↦ by
    rw [show deriv (u t) = fun y ↦ -(Real.pi / 4) * Real.exp (-t) * Real.sin (Real.pi * y) from
      funext fun y ↦ (hux t y).deriv]
    exact ((hasDerivAt_sin_pi x).const_mul _).congr_deriv (by ring)
  have hub : ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ, 0 < u t x ∧ u t x ≤ 3 / 4 := fun t ht x ↦ by
    have h0 : 0 < 2 + Real.cos (Real.pi * x) := by linarith [Real.neg_one_le_cos (Real.pi * x)]
    have h1 : 2 + Real.cos (Real.pi * x) ≤ 3 := by linarith [Real.cos_le_one (Real.pi * x)]
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht])
    exact ⟨by dsimp [u]; positivity, by dsimp [u]; nlinarith [Real.exp_pos (-t)]⟩
  rw [isChemotaxisParabolicSol_iff, hasZeroFluxBC_iff, hasInitialCondition_iff]
  refine ⟨fun t ht x ↦ ⟨(hub t ht x).1, (hub t ht x).2.trans_lt (by norm_num)⟩,
    fun h ↦ by dsimp [u] at h; simp only [neg_zero, Real.exp_zero, mul_one, mul_zero,
      Real.cos_zero] at h; exact absurd (Real.exp_injective ((by linarith :
      Real.exp (-1) = 1).trans Real.exp_zero.symm)) (by norm_num),
    fun h ↦ by dsimp [u] at h; simp only [neg_zero, Real.exp_zero, mul_one, mul_zero,
      Real.cos_zero, Real.cos_pi] at h; linarith,
    fun t ht x _ ↦ ?_, fun t _ ↦ ⟨(hux t 0).differentiableAt, (hux t 1).differentiableAt,
      by simp [(hux t 0).deriv, α], by simp [(hux t 1).deriv, α]⟩, fun x _ ↦ by simp [u, u₀]⟩
  have hprod : HasDerivAt (fun y ↦ α t y * u t y) _ x := (hasDerivAt_sin_pi x).mul (hux t x)
  have h2c : (2 : ℝ) + Real.cos (Real.pi * x) ≠ 0 := by linarith [Real.neg_one_le_cos (Real.pi * x)]
  have h1u : 1 - u t x ≠ 0 := by linarith [(hub t ht x).2]
  refine ⟨(hut t x).differentiableAt, (hux t x).differentiableAt, (huxx t x).differentiableAt,
    hprod.differentiableAt, ?_⟩
  rw [(hut t x).deriv, hprod.deriv, (huxx t x).deriv]; dsimp only [α, β]
  field_simp [h2c, h1u]; dsimp only [u]; ring

/-! ### 3. Outer hyperbolic PDE and characteristic families -/

/-- Nontrivial `IsOuterHyperbolicSol` and characteristic-family witnesses. -/
theorem outer_and_char_families_witness :
    let α : ℝ → ℝ → ℝ := fun _ x ↦ x + 1
    let β : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let F : ℝ → ℝ → ℝ := fun t s ↦ (s + 1) * Real.exp t - 1
    let G : ℝ → ℝ → ℝ := fun t x ↦ (x + 1) * Real.exp (-t) - 1
    let H : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let u₀ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (1 + s ^ 2)⁻¹
    let u1 : ℝ → ℝ := fun τ ↦ u₀ 1 / (1 + u₀ 1 * τ)
    u₀ 0 ≠ u₀ 1 ∧
      IsOuterHyperbolicSol α β (Ioo 0 1) (Ioo 0 1) (fun t x ↦
        charDensitySol (u₀ (G t x)) (fun η ↦ β η (F η (G t x)) - H η (G t x))
          (fun η ↦ β η (F η (G t x))) t) ∧
      IsFirstFamilyCharSol α β u₀ 1 (Ici 0) id (fun τ ↦ 2 * Real.exp τ - 1) u1 ∧
      IsSecondFamilyCharSol α β 1 (Ici 0) (fun τ ↦ 1 + τ) (fun τ ↦ Real.exp τ - 1)
        (fun _ ↦ 0) := by
  intro α β F G H u₀ u1
  have hαd : ∀ t x, DifferentiableAt ℝ (α t) x :=
    fun _ x ↦ ((hasDerivAt_id' x).add_const 1).differentiableAt
  have hαv : ∀ t x, deriv (α t) x = 1 :=
    fun _ x ↦ by simp [α, ((hasDerivAt_id' x).add_const 1).deriv]
  refine ⟨by dsimp [u₀]; norm_num, isOuterHyperbolicSol_charDensitySol (F := F) (G := G) (H := H)
      (U := univ) isOpen_univ
      (by rw [show (fun a : ℝ × ℝ ↦ β a.1 (F a.1 a.2) - H a.1 a.2) = fun _ ↦ 0 from by
            ext; simp [β, H]]; exact contDiffOn_const)
      (by dsimp [β]; exact contDiffOn_const) (fun _ _ _ _ _ _ ↦ mem_univ _)
      (fun t _ x _ ↦ by dsimp [F, G]; rw [sub_add_cancel, mul_assoc, ← Real.exp_add]; simp)
      (fun t _ x _ ↦ Filter.Eventually.of_forall fun τ ↦ by
        dsimp [F, G]; rw [sub_add_cancel, mul_assoc, ← Real.exp_add]; simp)
      (fun t _ x _ ↦ (((Real.hasDerivAt_exp t).const_mul (G t x + 1)).sub_const 1).congr_deriv
        (by dsimp [F, G, α]; rw [sub_add_cancel, mul_assoc, ← Real.exp_add]; simp))
      (fun _ _ _ _ ↦ by
        rw [show Function.uncurry G = fun p : ℝ × ℝ ↦ (p.2 + 1) * Real.exp (-p.1) - 1 from rfl]
        fun_prop)
      (fun t _ x _ ↦ hαd t x) (fun t _ x _ ↦ by simp [H, hαv])
      (fun t _ x _ ↦ by have hpos : 1 + G t x ^ 2 ≠ 0 := by positivity
                        dsimp [u₀]; fun_prop (disch := exact hpos))
      (fun t ht x _ ↦ by
        simp only [show ∀ η : ℝ, β η (F η (G t x)) - H η (G t x) = 0 from fun _ ↦ by simp [β, H],
          intervalIntegral.integral_zero, Real.exp_zero, β, mul_one,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hu0 : 0 < u₀ (G t x) := by dsimp [u₀]; positivity
        nlinarith [ht.1]),
    ?_, isSecondFamilyCharSol_zero_u le_rfl (by ring) (by simp) fun τ _ ↦
      ⟨((hasDerivAt_id' τ).const_add 1).hasDerivWithinAt,
        (((Real.hasDerivAt_exp τ).sub_const 1).congr_deriv (by dsimp [α]; ring)).hasDerivWithinAt,
        hαd (1 + τ) (Real.exp τ - 1)⟩⟩
  rw [isFirstFamilyCharSol_iff]; refine ⟨le_rfl, rfl, by norm_num, by simp [u1], fun τ hτ ↦ ?_⟩
  have hpos : 1 + u₀ 1 * τ ≠ 0 := by
    have hu : 0 < u₀ 1 := by dsimp [u₀]; positivity
    have hτ0 : 0 ≤ τ := hτ; nlinarith
  have hu : HasDerivAt u1 (-(u1 τ * u1 τ)) τ :=
    ((hasDerivAt_const τ (u₀ 1)).div
      ((hasDerivAt_const τ (1 : ℝ)).add ((hasDerivAt_id' τ).const_mul (u₀ 1))) hpos).congr_deriv
      (by dsimp only [u1, Pi.add_apply]; field_simp [hpos]; ring)
  exact ⟨(hasDerivAt_id' τ).hasDerivWithinAt,
    (((Real.hasDerivAt_exp τ).const_mul 2).sub_const 1 |>.congr_deriv
      (by dsimp [α]; ring)).hasDerivWithinAt,
    hαd τ _, by simp only [β, hαv, one_mul]; exact hu.hasDerivWithinAt.congr_deriv (by ring)⟩

/-! ### 4. Moving-frame heat reduction and composite front continuity -/

private lemma hasFDerivAt_innerHeat_shifted {p : ℝ × ℝ} (hp1 : 0 < p.1 + 1) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ innerHeatSol q.2 (q.1 + 1))
      ((1 / (2 * √Real.pi * Real.sqrt (p.1 + 1)) *
          Real.exp (-(p.2 / (2 * Real.sqrt (p.1 + 1))) ^ 2)) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ -
          (p.2 / (2 * (p.1 + 1))) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ; let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hsqrt : HasFDerivAt (fun q : ℝ × ℝ ↦ 2 * Real.sqrt (q.1 + 1))
      ((1 / Real.sqrt (p.1 + 1)) • fst) p :=
    (((Real.hasDerivAt_sqrt hp1.ne').comp_hasFDerivAt p
      (fst.hasFDerivAt.add_const 1)).const_mul 2).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [fst, smul_eq_mul]; ring)
  have hden0 : 2 * Real.sqrt (p.1 + 1) ≠ 0 := by positivity
  have harg : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 * (2 * Real.sqrt (q.1 + 1))⁻¹)
      ((1 / (2 * Real.sqrt (p.1 + 1))) • (snd - (p.2 / (2 * (p.1 + 1))) • fst)) p := by
    refine (snd.hasFDerivAt.mul ((hasDerivAt_inv hden0).comp_hasFDerivAt p hsqrt)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    have hsq : Real.sqrt (p.1 + 1) ^ 2 = p.1 + 1 := Real.sq_sqrt hp1.le
    simp [fst, snd, smul_eq_mul]; field_simp [hden0, hp1.ne', Real.sqrt_ne_zero'.mpr hp1]
    rw [hsq]; ring
  have herf : HasDerivAt (fun z : ℝ ↦ (1 + TauCeti.Real.erf z) / 2)
      (1 / √Real.pi * Real.exp (-(p.2 / (2 * Real.sqrt (p.1 + 1))) ^ 2))
      (p.2 * (2 * Real.sqrt (p.1 + 1))⁻¹) := by
    simpa [div_eq_mul_inv] using
      (((TauCeti.Real.hasDerivAt_erf _).const_add 1).div_const 2).congr_deriv (by ring)
  exact (HasDerivAt.comp_hasFDerivAt (h₂ := fun z ↦ (1 + TauCeti.Real.erf z) / 2) p herf harg
    |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [fst, snd, smul_eq_mul]; ring)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
      simp [innerHeatSol_apply, div_eq_mul_inv]))

/-- Joint witness for `outerFromInner_heat_error_le_of_pde` and
`continuousAt_specialCompositeSol_front`. -/
theorem inner_composite_joint_witness :
    let u₁ : ℝ → ℝ → ℝ → ℝ := fun D t x ↦ innerHeatSol ((x - 2 * t) / D) (t / D + 1)
    let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
    (∃ C ≥ 0, ∀ D ∈ Ioc (0 : ℝ) 1, ∀ p ∈ S,
      |deriv (fun τ' ↦ outerFromInner (fun t ↦ 2 * t) D (u₁ D) τ' p.2) p.1 -
        deriv (fun Y ↦ deriv (fun Z ↦ outerFromInner (fun t ↦ 2 * t) D (u₁ D) p.1 Z) Y)
          p.2| ≤ C * D) ∧
    ContinuousAt (fun y ↦ specialCompositeSol (fun s ↦ (1 / 2 : ℝ) * (1 + s ^ 2)⁻¹)
      (fun x ↦ x + 1) (fun t x ↦ (x + 1) * Real.exp (-t) - 1) (fun t ↦ Real.exp t - 1)
      (1 / 100) (1 / 2) y) (Real.exp (1 / 2) - 1) := by
  intro u₁ S
  have houter : ∀ D : ℝ, D ≠ 0 → ∀ τ X : ℝ,
      outerFromInner (fun t ↦ 2 * t) D (u₁ D) τ X = innerHeatSol X (τ + 1) := fun D hD τ X ↦ by
    simp only [outerFromInner_apply, u₁]
    rw [show 2 * (D * τ) + D * X - 2 * (D * τ) = D * X by ring,
      mul_div_cancel_left₀ _ hD, mul_div_cancel_left₀ _ hD]
  refine ⟨outerFromInner_heat_error_le_of_pde (α := fun _ _ ↦ 2) (β := fun _ _ ↦ 0) (MUX := 1)
      (isCompact_Icc.isBounded.prod isCompact_Icc.isBounded) contDiff_const continuous_const
      (fun t ↦ ((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring)) one_pos zero_le_one
      ?_ ?_ ?_ ?_,
    continuousAt_specialCompositeSol_front
      (by simp only [sub_add_cancel]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, sub_self])
      (continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
        fun s ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + s ^ 2))).continuousAt
      (continuous_id.add continuous_const).continuousAt
      (continuous_id.add continuous_const).continuousAt
      (by rw [sub_add_cancel]; exact (Real.exp_pos _).ne')
      (((continuous_id.add continuous_const).mul continuous_const).sub
        continuous_const).continuousAt⟩
  · intro D hD p hp; have hp1 : 0 < p.1 + 1 := by linarith [hp.1.1]
    have hfun : Function.uncurry (outerFromInner (fun t ↦ 2 * t) D (u₁ D)) =
        fun q : ℝ × ℝ ↦ innerHeatSol q.2 (q.1 + 1) := funext fun q ↦ houter D hD.1.ne' q.1 q.2
    have hrow : (fun Z ↦ outerFromInner (fun t ↦ 2 * t) D (u₁ D) p.1 Z) =
        fun Z ↦ innerHeatSol Z (p.1 + 1) := funext fun Z ↦ houter D hD.1.ne' p.1 Z
    refine ⟨hfun.symm ▸ (hasFDerivAt_innerHeat_shifted hp1).differentiableAt,
      Filter.Eventually.of_forall fun Y ↦ hrow.symm ▸
        (hasDerivAt_innerHeatSol_space Y hp1).differentiableAt,
      hrow.symm ▸ (hasDerivAt_innerHeatSol_space_second p.2 hp1).differentiableAt⟩
  · intro D hD p _; rw [houter D hD.1.ne' p.1 p.2]
    have hm := innerHeatSol_mem_Ioo p.2 (p.1 + 1); rw [abs_of_pos hm.1]; exact hm.2.le
  · intro D hD p hp; have hp1 : 0 < p.1 + 1 := by linarith [hp.1.1]
    rw [show (fun Y ↦ outerFromInner (fun t ↦ 2 * t) D (u₁ D) p.1 Y) =
        fun Y ↦ innerHeatSol Y (p.1 + 1) from funext fun Y ↦ houter D hD.1.ne' p.1 Y,
      (hasDerivAt_innerHeatSol_space p.2 hp1).deriv, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity)]
    have hpi : 1 ≤ √Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    have hsq : 1 ≤ Real.sqrt (p.1 + 1) := Real.one_le_sqrt.mpr (by linarith [hp.1.1])
    have hinv : 1 / (2 * √Real.pi * Real.sqrt (p.1 + 1)) ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith) (by positivity)
    have hexp : Real.exp (-(p.2 / (2 * Real.sqrt (p.1 + 1))) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    nlinarith [Real.exp_pos (-(p.2 / (2 * Real.sqrt (p.1 + 1))) ^ 2)]
  · intro D hD p hp; have hDp : 0 < D := hD.1; have hp1 : 0 < p.1 + 1 := by linarith [hp.1.1]
    set t := D * p.1; set x := 2 * t + D * p.2
    have hX : (x - 2 * t) / D = p.2 := by dsimp [x]; field_simp [hDp.ne']; ring
    have hT : t / D + 1 = p.1 + 1 := by dsimp [t]; field_simp [hDp.ne']
    have hτ_pos : 0 < t / D + 1 := by linarith [hT, hp1]
    have hsub : ∀ y, HasDerivAt (fun z ↦ (z - 2 * t) / D) (1 / D) y := fun y ↦
      (((hasDerivAt_id' y).sub_const (2 * t)).div_const D).congr_deriv (by simp [one_div])
    have htime : HasDerivAt (fun s ↦ u₁ D s x)
        (1 / D * deriv (fun τ' ↦ innerHeatSol p.2 τ') (p.1 + 1) -
          2 / D * deriv (fun Y ↦ innerHeatSol Y (p.1 + 1)) p.2) t := by
      have hfd := (hasFDerivAt_innerHeat_shifted hτ_pos).comp_hasDerivAt t
        (((hasDerivAt_id' t).div_const D).prodMk
          (((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul 2)).div_const D))
      refine hfd.congr_deriv ?_; dsimp only [Pi.sub_apply]
      rw [show t / D = p.1 by linarith [hT], hX, (hasDerivAt_innerHeatSol_time p.2 hp1).deriv,
        (hasDerivAt_innerHeatSol_space p.2 hp1).deriv]
      simp; field_simp [hDp.ne', hp1.ne', Real.sqrt_ne_zero'.mpr hp1]; ring
    have hsp1 : ∀ y, HasDerivAt (u₁ D t)
        (1 / D * deriv (fun Y ↦ innerHeatSol Y (p.1 + 1)) ((y - 2 * t) / D)) y := fun y ↦ by
      have hc := (hasDerivAt_innerHeatSol_space ((y - 2 * t) / D) hτ_pos).comp y (hsub y)
      refine hc.congr_deriv ?_
      rw [hT, (hasDerivAt_innerHeatSol_space ((y - 2 * t) / D) hp1).deriv]; ring
    have hsp2 : HasDerivAt (deriv (u₁ D t))
        (1 / D ^ 2 * deriv (fun Y ↦ deriv (fun Z ↦ innerHeatSol Z (p.1 + 1)) Y) p.2) x := by
      rw [show deriv (u₁ D t) =
          fun y ↦ 1 / D * deriv (fun Y ↦ innerHeatSol Y (p.1 + 1)) ((y - 2 * t) / D) from
        funext fun y ↦ (hsp1 y).deriv]
      exact (((hasDerivAt_innerHeatSol_space_second ((x - 2 * t) / D) hp1).comp x
        (hsub x)).const_mul (1 / D)).congr_deriv
        (by rw [hX, (hasDerivAt_innerHeatSol_space_second p.2 hp1).deriv]; ring)
    have hflux : HasDerivAt (fun y ↦ (2 : ℝ) * u₁ D t y)
        (2 / D * deriv (fun Y ↦ innerHeatSol Y (p.1 + 1)) p.2) x :=
      ((hsp1 x).const_mul 2).congr_deriv (by rw [hX]; ring)
    rw [chemotaxisGrowthResidual_apply, htime.deriv, hflux.deriv, hsp2.deriv,
      ← innerHeatSol_heat_pde p.2 hp1]; simp only [zero_mul]; field_simp [hDp.ne']; ring

/-! ### 5. Fast-transient Appendix B PDE and linear-consumption bridge -/

/-- Joint witness for `IsTransientChemoPDESol`, `IsOuterChemoODESol`, `IsInnerChemoSol`,
`IsResidualDirichletSol`, and `abs_compositeTransientSol_sub_vOut_le_of_pde`. -/
theorem fast_transient_joint_witness :
    let ψ₁ : ℝ → ℝ := fun _ ↦ 0
    let ψ₂ : ℝ → ℝ := fun _ ↦ Real.sinh 1
    let vOut : ℝ → ℝ → ℝ := outerSinhSol 1 (fun _ ↦ 1)
    let q : ℝ → ℝ → ℝ := fun τ x ↦ Real.exp (-(Real.pi ^ 2 + 1) * τ) * Real.sin (Real.pi * x)
    let v₀ : ℝ → ℝ := fun x ↦ Real.sinh x + Real.sin (Real.pi * x)
    let vIn : ℝ → ℝ → ℝ := fun τ x ↦ vOut 0 x + q τ x
    IsOuterChemoODESol 1 1 1 ψ₁ ψ₂ vOut ∧
      IsResidualDirichletSol 1 1 1 (fun x ↦ v₀ x - vOut 0 x) q ∧
      IsInnerChemoSol 1 1 1 ψ₁ ψ₂ v₀ vIn ∧
      IsTransientChemoPDESol 2 1 1 1 ψ₁ ψ₂ v₀ (Ici 0) (Ioo 0 1) (fun t x ↦ vIn (2 * t) x) ∧
      (∃ C ≥ 0, ∀ {pi3 t : ℝ}, 0 < pi3 → 0 < t → ∀ x ∈ Icc (0 : ℝ) 1,
        |compositeTransientSol vOut vIn pi3 t x - vOut t x| ≤
          C * Real.exp (-Real.pi ^ 2 * pi3 * t)) := by
  intro ψ₁ ψ₂ vOut q v₀ vIn
  have hOut : IsOuterChemoODESol 1 1 1 ψ₁ ψ₂ vOut := by
    simpa [vOut, ψ₁, ψ₂] using isOuterChemoODESol_one_one_sinh zero_le_one (fun _ ↦ 1)
  have hd := fun τ x ↦ exp_sin_pi_derivs (Real.pi ^ 2 + 1) τ x
  have hq : IsResidualDirichletSol 1 1 1 (fun x ↦ v₀ x - vOut 0 x) q :=
    ⟨fun τ _ x _ ↦ ⟨(hd τ x).1.differentiableAt, (hd τ x).2.1.differentiableAt,
        (hd τ x).2.2.differentiableAt, by rw [(hd τ x).1.deriv, (hd τ x).2.2.deriv]; ring⟩,
      fun τ _ ↦ ⟨by simp [q], by simp [q]⟩, fun x _ ↦ by simp [q, v₀, vOut, outerSinhSol_apply]⟩
  have hIn : IsInnerChemoSol 1 1 1 ψ₁ ψ₂ v₀ vIn :=
    (isInnerChemoSol_add_iff_isResidualDirichletSol (Or.inr rfl) (Or.inr rfl) ψ₁ ψ₂ v₀ (vOut 0)
      (hOut 0 le_rfl).1 (hOut 0 le_rfl).2 q).2 hq
  have hv0_eq : (fun x ↦ v₀ x - vOut 0 x) = fun x ↦ Real.sin (Real.pi * x) := by
    ext x; simp [v₀, vOut, outerSinhSol_apply]
  have hv0'_eq : deriv (fun x ↦ v₀ x - vOut 0 x) = fun x ↦ Real.pi * Real.cos (Real.pi * x) := by
    rw [hv0_eq]; exact funext fun x ↦ (hasDerivAt_sin_pi x).deriv
  have hv0xx : ∀ x, HasDerivAt (deriv (fun y ↦ v₀ y - vOut 0 y))
      (-(Real.pi ^ 2) * Real.sin (Real.pi * x)) x := fun x ↦ by
    rw [hv0'_eq]; exact ((hasDerivAt_cos_pi x).const_mul Real.pi).congr_deriv (by ring)
  refine ⟨hOut, hq, hIn, (isTransientChemoPDESol_rescaled_iff two_pos 1 1 1 ψ₁ ψ₂ v₀ vIn).2 hIn,
    abs_compositeTransientSol_sub_vOut_le_of_pde (Or.inr rfl) (Or.inr rfl) (by norm_num) hOut hIn
      (by dsimp [q]; fun_prop)
      (by rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ q s p.2) p.1) =
            fun p ↦ -(Real.pi ^ 2 + 1) * q p.1 p.2 from funext fun p ↦ (hd p.1 p.2).1.deriv]
          dsimp [q]; fun_prop)
      (fun τ _ ↦ by rw [show deriv (q τ) = fun y ↦ Real.pi * Real.exp (-(Real.pi ^ 2 + 1) * τ) *
            Real.cos (Real.pi * y) from funext fun y ↦ (hd τ y).2.1.deriv]; fun_prop)
      (fun τ _ ↦ by rw [show deriv (deriv (q τ)) = fun y ↦ -(Real.pi ^ 2) * q τ y from
            funext fun y ↦ (hd τ y).2.2.deriv]; dsimp [q]; fun_prop)
      (by simp [v₀, ψ₁]) (by simp [v₀, ψ₂]) (by rw [hv0_eq]; fun_prop) (by rw [hv0'_eq]; fun_prop)
      (by rw [show deriv (deriv (fun x ↦ v₀ x - vOut 0 x)) =
            fun x ↦ -(Real.pi ^ 2) * Real.sin (Real.pi * x) from funext fun x ↦ (hv0xx x).deriv]
          fun_prop)
      (fun x _ ↦ ⟨by rw [hv0_eq]; exact (hasDerivAt_sin_pi x).differentiableAt,
        (hv0xx x).differentiableAt⟩)⟩

/-- Non-degenerate bridge via `isTransientChemoPDESol_of_linear_consumption` together with
Michaelis-Menten and Hill-Langmuir kinetic witnesses (`MicrofluidicWeakCons.lean`). -/
theorem linear_consumption_kinetics_witness :
    let v : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-(2 * (Real.pi ^ 2 + 1)) * t) * Real.sin (Real.pi * x)
    let u : ℝ → ℝ → ℝ := fun t x ↦ (1 / 4 : ℝ) * Real.exp (v t x)
    IsTransientChemoPDESol 2 (4 * 1 / (2 * 2)) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun x ↦ Real.sin (Real.pi * x)) (Ici 0) (Ioo 0 1) v ∧
      0 < u 0 (1 / 2) ∧ u 0 (1 / 2) < 1 ∧ hillLangmuir 2 1 3 = michaelisMenten 2 3 ∧
      0 ≤ michaelisMenten 2 3 ∧ michaelisMenten 2 3 < 1 ∧
      0 ≤ hillLangmuir 2 2 3 ∧ hillLangmuir 2 2 3 < 1 ∧
      StrictMonoOn (michaelisMenten 2) (Ici 0) ∧ StrictMonoOn (hillLangmuir 2 2) (Ici 0) := by
  intro v u
  let m : ℝ → ℝ := fun z ↦ -2 * (Real.pi ^ 2 + 1) * z / (1 - (1 / 4 : ℝ) * Real.exp z)
  have hvd_all := fun t x ↦ exp_sin_pi_derivs (2 * (Real.pi ^ 2 + 1)) t x
  have hut : ∀ t x, HasDerivAt (fun s ↦ u s x) (u t x * (-(2 * (Real.pi ^ 2 + 1)) * v t x)) t :=
    fun t x ↦ ((hvd_all t x).1.exp.const_mul (1 / 4 : ℝ)).congr_deriv (by dsimp [u]; ring)
  have hux : ∀ t x, HasDerivAt (u t) (u t x * deriv (v t) x) x := fun t x ↦
    ((hvd_all t x).2.1.exp.const_mul (1 / 4 : ℝ)).congr_deriv
      (by rw [(hvd_all t x).2.1.deriv]; dsimp [u]; ring)
  have hflux0 : ∀ t, dimlessCellFlux 1 1 u v t = fun _ ↦ 0 := fun t ↦ by
    ext x; simp only [dimlessCellFlux_apply, (hux t x).deriv]; ring
  have hsol : IsDimensionlessMicrofluidicSol 1 1 2 4 m (fun v _ ↦ 1 * v / 2)
      (Ici 0) (Ioo 0 1) u v := by
    rw [isDimensionlessMicrofluidicSol_iff]; intro t ht x hx
    have hv_le : v t x ≤ 1 := by
      have hexp : Real.exp (-(2 * (Real.pi ^ 2 + 1)) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have : 0 ≤ t := ht; nlinarith [Real.two_le_pi])
      have hsin_nn : 0 ≤ Real.sin (Real.pi * x) := Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [hx.1, Real.two_le_pi]) (by nlinarith [hx.2, Real.two_le_pi])
      dsimp [v]; nlinarith [Real.sin_le_one (Real.pi * x),
        Real.exp_pos (-(2 * (Real.pi ^ 2 + 1)) * t)]
    have hexp_lt : Real.exp (v t x) < 4 := (Real.exp_le_exp.mpr hv_le).trans_lt
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 4))
    have hden : 1 - (1 / 4 : ℝ) * Real.exp (v t x) ≠ 0 := by linarith
    have hden4 : 4 - Real.exp (v t x) ≠ 0 := by linarith
    have hvd := (hvd_all t x).2.2.const_mul 2
    refine ⟨(hut t x).differentiableAt, (hvd_all t x).1.differentiableAt,
      (hux t x).differentiableAt, (hvd_all t x).2.1.differentiableAt,
      by rw [hflux0 t]; exact differentiableAt_const 0, hvd.differentiableAt, ?_, ?_⟩
    · rw [(hut t x).deriv, hflux0 t, deriv_const]; dsimp only [m, u]; field_simp [hden, hden4]; ring
    · rw [(hvd_all t x).1.deriv, hvd.deriv]; ring
  have hmm := michaelisMenten_nonneg_lt_one (k_m := 2) (v := 3) two_pos (by norm_num)
  have hhl := hillLangmuir_nonneg_lt_one (k_H := 2) (v := 3) (n := 2) two_pos (by norm_num)
  refine ⟨isTransientChemoPDESol_of_linear_consumption (pi1 := 1) (pi2 := 1) (pi3 := 2) (pi4 := 4)
      (K := 1) (k_m := 2) two_ne_zero two_ne_zero hsol
      (fun t _ ↦ ⟨by simp [v], by simp [v]⟩) (fun x _ ↦ by simp [v]),
    by dsimp [u]; positivity, ?_, hillLangmuir_one_eq_michaelisMenten 2 3, hmm.1, hmm.2, hhl.1,
    hhl.2, strictMonoOn_michaelisMenten two_pos, strictMonoOn_hillLangmuir two_pos two_pos⟩
  dsimp [u, v]; simp only [mul_zero, Real.exp_zero, one_mul,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  linarith [Real.exp_one_lt_d9]

/-! ### 6. Oscillatory Appendix A ODE and asymptotic regimes -/

/-- Non-degenerate oscillatory ODE witness (`β = 2, a = 1, ω = 10, r_star = 3`). -/
theorem oscillatory_appendixA_joint_witness :
    IsOscillatoryCharODE 2 1 10 3 (Ici 0) (oscExactSol 2 1 10 3) ∧
      |oscExactSol 2 1 10 3 1 - oscSlowApprox 2 1 10 3 1| ≤
        (|(1 : ℝ)| * |(1 : ℝ) * 2| / (|(2 : ℝ)| - |(1 : ℝ)|) ^ 2 *
          Real.exp (2 * (|(2 : ℝ)| + |(1 : ℝ)|) * |(1 : ℝ)|)) * |(10 : ℝ)| ∧
      (∃ C ≥ 0, ∀ ω : ℝ, 1 ≤ ω →
        |oscExactSol 3 2 ω 20 1 - oscFastApprox 3 2 ω 20 1| ≤ C / ω ^ 2) ∧
      |oscExactSol (1 / 1000) 1 1 20 1 - oscDomChemoApprox 1 1 20 1| ≤
        (1 + 20 * Real.exp (|(1 : ℝ)| / |(1 : ℝ)|)) * Real.exp (2 * |(1 / 1000 : ℝ)| * |1| +
          2 * |(1 : ℝ) / 1|) * |(1 / 1000 : ℝ)| * |1| ∧
      (∃ M, (∀ η ∈ uIcc (0 : ℝ) 1, |oscDomGrowthCorr 1 1 20 η| ≤ M) ∧
        |oscExactSol 1 (1 / 100) 1 20 1 - oscDomGrowthApprox 1 (1 / 100) 1 20 1| ≤
          (|(1 : ℝ)| * (M / |(1 : ℝ)|) *
            Real.exp (2 * (|(1 : ℝ)| * |(1 : ℝ)| + (1 / 100 : ℝ) / |(1 : ℝ)|))) *
            (1 / 100 : ℝ) ^ 2) := by
  have hcorr : Continuous (oscDomGrowthCorr 1 1 20) := by
    rw [oscDomGrowthCorr_def]
    exact Continuous.sub (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity)
      (by fun_prop)
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (s :=
    uIcc (0 : ℝ) 1) hcorr.continuousOn
  have hM' : ∀ η ∈ uIcc (0 : ℝ) 1, |oscDomGrowthCorr 1 1 20 η| ≤ M :=
    fun η hη ↦ by simpa [Real.norm_eq_abs] using hM η hη
  exact ⟨oscExactSol_solves (by norm_num) 3 le_rfl,
    abs_oscExactSol_sub_oscSlowApprox_le (by norm_num) (by norm_num) 3 1,
    abs_oscExactSol_sub_oscFastApprox_le 3 2 20 1,
    by simpa [add_comm, abs_div, Real.exp_add, mul_assoc, mul_comm, mul_left_comm] using
      abs_oscExactSol_sub_oscDomChemoApprox_le (a := 1) one_ne_zero (1 / 1000) 20 1,
    ⟨M, hM', abs_oscExactSol_sub_oscDomGrowthApprox_le (a := 1 / 100) (A := 1 / 100)
      one_ne_zero one_ne_zero (by norm_num) hM'⟩⟩

/-! ### 7. Paper parameter-regime instantiations (Figures 3, 5–7, 10, 11) -/

/-- Figures 3 & 6a: linear (`a = 2, b = 1`) and `comp_poly_1` (`a = 1, b = 2, c = 1`). -/
theorem linConst_and_compPoly1_witness :
    IsOuterHyperbolicSol (fun _ x ↦ 2 * x + 1) (fun _ _ ↦ 1) (Ioo 0 (1 / 2)) (Ioo 2 3)
        (linConstOuterSol 2 1 (1 / 20)) ∧
      IsOuterHyperbolicSol (fun _ x ↦ 2 * x + 1) (fun _ _ ↦ 1) (Ioo (1 / 2) 1) (Ioo 0 (1 / 2))
        (linConstOuterSol 2 1 (1 / 20)) ∧
      (fun u₀ : ℝ ↦ linConstDensity 2 u₀ (1 / 2) - u₀ * Real.exp (-(2 - 1) * (1 / 2))) =O[𝓝 0]
        (fun u₀ ↦ u₀ ^ 2) ∧
      quadDisc 1 2 1 = 0 ∧
      ((fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv (quadChemo 1 2 1)
            (quadZeroCharF 1 2 (fun _ ↦ 1) η (quadZeroCharG 1 2 (fun _ ↦ 1) (1 / 4) (1 / 2))))
          (fun _ ↦ 1) (1 / 4) - quadZeroSmallU0Approx 1 2 (1 / 4) (1 / 2) u₀)
        =O[𝓝 0] (fun u₀ ↦ u₀ ^ 2)) ∧
      (∀ x u₀ : ℝ,
        (fun t : ℝ ↦ quadZeroSmallU0Approx 1 2 t x u₀ -
          u₀ * Real.exp t * (1 - 2 * t * (1 + x))) =O[𝓝 0] (fun t ↦ t ^ 2)) := by
  refine ⟨isOuterHyperbolicSol_linConstOuterSol_right (by norm_num) 1 (1 / 20)
      (fun t ht x hx ↦ by
        have hfront : linCharFront 2 1 (fun _ ↦ 1) t = (Real.exp (2 * t) - 1) / 2 := by
          simp [linCharFront_apply]; ring
        have hexp : Real.exp (2 * t) < 3 :=
          (Real.exp_lt_exp.mpr (by linarith [ht.2])).trans (Real.exp_one_lt_d9.trans (by norm_num))
        linarith [hx.1])
      (fun t ht ↦ by
        have h1 : 0 ≤ 1 - Real.exp (-(2 - 1) * t) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
        exact ne_of_gt (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) h1])),
    isOuterHyperbolicSol_linConstOuterSol_left 2 1 (1 / 20) (fun t ht x hx ↦ by
      have hfront : linCharFront 2 1 (fun _ ↦ 1) t = (Real.exp (2 * t) - 1) / 2 := by
        simp [linCharFront_apply]; ring
      have hexp : 2 < Real.exp (2 * t) :=
        (by linarith [Real.add_one_lt_exp one_ne_zero] : (2 : ℝ) < Real.exp 1).trans
          (Real.exp_lt_exp.mpr (by linarith [ht.1]))
      linarith [hx.2]),
    (linConstDensity_small_u0_isBigO (by norm_num) (1 / 2)).1, by norm_num [quadDisc_apply],
    (quadZero_small_u0_isBigO one_ne_zero (by norm_num) (t := 1 / 4) (x := 1 / 2)
      (by norm_num) (by norm_num)).1,
    fun x u₀ ↦ ?_⟩
  have hden_ne : ∀ᶠ t : ℝ in 𝓝 0, 1 + t * (1 + x) ≠ 0 :=
    ((by fun_prop : Continuous (fun t : ℝ ↦ 1 + t * (1 + x))).tendsto 0).eventually_ne
      (by norm_num)
  have hc : ContinuousAt (fun t : ℝ ↦
      u₀ * Real.exp t * (1 + x) ^ 2 * (3 + 2 * t * (1 + x)) / (1 + t * (1 + x)) ^ 2) 0 := by
    fun_prop (disch := norm_num)
  refine ((hc.tendsto.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 2) (𝓝 0))).congr'
    ?_ (Eventually.of_forall fun _ ↦ by simp)
  filter_upwards [hden_ne] with t ht
  have h4 : (2 + 2 * t + 2 * 1 * t * x) ^ 2 = 4 * (1 + t * (1 + x)) ^ 2 := by ring
  have ht2 : (1 + t * (1 + x)) ^ 2 ≠ 0 := pow_ne_zero 2 ht
  rw [quadZeroSmallU0Approx_apply, h4, div_mul_eq_mul_div,
    div_sub' (mul_ne_zero (by norm_num) ht2), div_eq_div_iff ht2 (mul_ne_zero (by norm_num) ht2)]
  ring

/-- Quadratic `Δ < 0` (`a = 1, b = 0, c = 1`) and `Δ > 0` (`a = 1, b = 3, c = 1`) regimes. -/
theorem quadNeg_quadPos_regime_witness :
    quadDisc 1 0 1 < 0 ∧
      (fun t : ℝ ↦ quadNegFront 1 0 1 (fun _ ↦ 1) t - quadSmallTimeFront 1 0 t) =O[𝓝 0]
        (fun t ↦ t ^ 3) ∧
      (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv (quadChemo 1 0 1)
            (quadNegCharF 1 0 1 (fun _ ↦ 1) η (quadNegCharG 1 0 1 (fun _ ↦ 1) (1 / 4) 0)))
          (fun _ ↦ 1) (1 / 4) -
        u₀ * Real.exp (1 / 4) *
          (quadChemo 1 0 1 (quadNegCharG 1 0 1 (fun _ ↦ 1) (1 / 4) 0) / quadChemo 1 0 1 0))
        =O[𝓝 0] (fun u₀ ↦ u₀ ^ 2) ∧
    0 < quadDisc 1 3 1 ∧
      (fun t : ℝ ↦ quadPosFront 1 3 1 (fun _ ↦ 1) t - quadSmallTimeFront 1 3 t) =O[𝓝 0]
        (fun t ↦ t ^ 3) ∧
      (fun t : ℝ ↦ quadChemo 1 3 1 (quadPosCharG 1 3 1 (fun _ ↦ 1) t (1 / 2)) /
          quadChemo 1 3 1 (1 / 2) - (1 - (3 + 2 * 1 * (1 / 2)) * t)) =O[𝓝 0]
        (fun t ↦ t ^ 2) ∧
      (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv (quadChemo 1 3 1)
            (quadPosCharF 1 3 1 (fun _ ↦ 1) η (quadPosCharG 1 3 1 (fun _ ↦ 1) (1 / 4) (1 / 2))))
          (fun _ ↦ 1) (1 / 4) -
        u₀ * Real.exp (1 / 4) *
          (quadChemo 1 3 1 (quadPosCharG 1 3 1 (fun _ ↦ 1) (1 / 4) (1 / 2)) /
            quadChemo 1 3 1 (1 / 2))) =O[𝓝 0] (fun u₀ ↦ u₀ ^ 2) := by
  have hΔneg : quadDisc 1 0 1 < 0 := by norm_num [quadDisc_apply]
  have hθ : -√(-quadDisc 1 0 1) * (1 / 4) / 2 +
      Real.arctan ((2 * 1 * 0 + 0) / √(-quadDisc 1 0 1)) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [show -quadDisc 1 0 1 = 2 ^ 2 by norm_num [quadDisc_apply], Real.sqrt_sq zero_le_two]
    norm_num [Real.arctan_zero]; constructor <;> linarith [Real.two_le_pi]
  have hΔpos : 0 < quadDisc 1 3 1 := by norm_num [quadDisc_apply]
  have hx : (2 * 1 * (1 / 2) + 3) ^ 2 ≠ quadDisc 1 3 1 := by norm_num [quadDisc_apply]
  have hpos : 0 < Real.cosh ((1 / 4 : ℝ) * √(quadDisc 1 3 1) / 2) +
      ((2 * 1 * (1 / 2) + 3) / √(quadDisc 1 3 1)) *
        Real.sinh ((1 / 4 : ℝ) * √(quadDisc 1 3 1) / 2) := by
    have hsh : 0 ≤ Real.sinh ((1 / 4 : ℝ) * √(quadDisc 1 3 1) / 2) := by
      rw [Real.sinh_eq]
      linarith [Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg (quadDisc 1 3 1)] :
        -((1 / 4 : ℝ) * √(quadDisc 1 3 1) / 2) ≤ (1 / 4 : ℝ) * √(quadDisc 1 3 1) / 2)]
    linarith [Real.cosh_pos ((1 / 4 : ℝ) * √(quadDisc 1 3 1) / 2),
      mul_nonneg (by positivity : 0 ≤ (2 * (1 : ℝ) * (1 / 2) + 3) / √(quadDisc 1 3 1)) hsh]
  exact ⟨hΔneg, quadNegFront_sub_smallTimeFront_isBigO hΔneg, (quadNeg_small_u0_isBigO hΔneg hθ).1,
    hΔpos, quadPosFront_sub_smallTimeFront_isBigO hΔpos,
    quadChemo_quadPosCharG_div_sub_linear_isBigO one_ne_zero hΔpos hx,
    (quadPos_small_u0_isBigO one_ne_zero hΔpos hx hpos).1⟩

/-- Figures 7 & 10: exponential (`a = 2, λ = 1`) and high-O₂ (`k = 1, λ = 1/10`). -/
theorem expPart_highO2_regime_witness :
    (1 / (1 + 2 * 1 * (1 / 2 : ℝ)) ≤ 1 - 2 * 1 * (1 / 2 : ℝ) * Real.exp (-1 * Real.log 2) ∧
      0 < 1 - 2 * 1 * (1 / 2 : ℝ) * Real.exp (-1 * Real.log 2) ∧
      0 < -2 * 1 * (1 / 2 : ℝ) + Real.exp (1 * Real.log 2)) ∧
    (let f : ℝ → ℝ := fun z ↦ 2 * Real.exp (-1 * z)
     let F_curve : ℝ → ℝ :=
       fun η ↦ expPartF 2 1 (fun _ ↦ 1) η (expPartG 2 1 (fun _ ↦ 1) (1 / 2) (Real.log 2))
     (fun u₀ : ℝ ↦
       charDensitySol u₀ (fun η ↦ 1 - deriv f (F_curve η)) (fun _ ↦ 1) (1 / 2) -
         expPartSmallU0Profile 2 1 u₀ (1 / 2) (Real.log 2)) =O[𝓝 0] (fun u₀ ↦ u₀ ^ 2)) ∧
    (fun u₀ : ℝ ↦
        highO2Profile 1 (1 / 10) id (fun _ ↦ u₀) 0 (fun _ ↦ 1) (2 / 3) 1 -
          u₀ * Real.exp (-(1 / 10) * (2 / 3)) * Real.exp
            (((1 - Real.exp (-2 * (1 / 10) * (2 / 3))) / 4) *
                (1 - highO2Front 1 (1 / 10) (fun _ ↦ 1) (2 / 3)) ^ 2 +
              highO2ExactC1 (1 / 10) (fun _ ↦ 1) (2 / 3) *
                (1 - highO2Front 1 (1 / 10) (fun _ ↦ 1) (2 / 3)) +
              highO2ExactC0 (1 / 10) (fun _ ↦ 1) (2 / 3))) =O[𝓝 0] (fun u₀ ↦ u₀ ^ 2) ∧
    highO2Front 1 (1 / 10) (fun _ ↦ 1) (2 / 3) = highO2CharF 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 0 ∧
    highO2CharG 1 (1 / 10) (fun _ ↦ 1) (2 / 3) (highO2CharF 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1) = 1 :=
  ⟨expPart_denom_pos_of_front_le two_pos one_pos (by norm_num)
      (by rw [expPartFront_apply, calT_const_one]; norm_num),
    (expPart_charDensitySol_small_u0_isBigO two_ne_zero one_ne_zero
      (by rw [one_mul, Real.exp_log two_pos]; norm_num)).1,
    highO2Profile_small_u0_isBigO (1 / 10) continuousOn_const,
    highO2Front_eq_highO2CharF_zero 1 (1 / 10) (fun _ ↦ 1) (2 / 3),
    highO2CharG_highO2CharF 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1⟩

/-- Figure 11 low-O₂ gradient & symmetric regimes (`k = 1, λ = 1/10, m₀ = 1, t = 2/3, x = 1`). -/
theorem lowO2_grad_symm_regime_witness :
    (fun u₀ : ℝ ↦
        lowO2GradProfile 1 (1 / 10) (fun v ↦ 1 * v) (fun _ ↦ u₀) (fun _ ↦ 1) (2 / 3) 1 -
          lowO2GradSmallU0Profile 1 1 (1 / 10) u₀ (fun _ ↦ 1) (2 / 3) 1)
      =O[𝓝 0] (fun u₀ ↦ u₀ ^ 2) ∧
    (lowO2GradFront 1 (1 / 10) (fun _ ↦ 1) (2 / 3) ≤ 1 ↔
      lowO2GradS 1 (1 / 10) (fun _ ↦ 1) (2 / 3) ≤ Real.tanh (Real.sqrt (1 / 10) / 2)) ∧
    (fun u₀ : ℝ ↦
        lowO2SymmProfile 1 (1 / 10) (fun v ↦ 1 * v) (fun _ ↦ u₀) (fun _ ↦ 1) (2 / 3) 1 -
          lowO2SymmSmallU0Profile 1 1 (1 / 10) u₀ (fun _ ↦ 1) (2 / 3) 1)
      =O[𝓝 0] (fun u₀ ↦ u₀ ^ 2) := by
  have hS_bd : ∀ η ∈ uIcc (0 : ℝ) (2 / 3), 0 ≤ lowO2GradS 1 (1 / 10) (fun _ ↦ 1) η ∧
      lowO2GradS 1 (1 / 10) (fun _ ↦ 1) η < 1 / 10 := fun η hη ↦ by
    rw [uIcc_of_le (by norm_num)] at hη; rw [lowO2GradS_apply, calT_const_one,
      Real.tan_eq_sin_div_cos]
    have hθ0 : 0 ≤ (1 : ℝ) * (1 / 10) * η / 2 := by linarith [hη.1]
    have hθ1 : (1 : ℝ) * (1 / 10) * η / 2 ≤ 1 / 30 := by linarith [hη.2]
    have hcos : (1 / 2 : ℝ) < Real.cos (1 * (1 / 10) * η / 2) := by
      have hsq := Real.one_sub_sq_div_two_le_cos (x := 1 * (1 / 10) * η / 2)
      have hpow : (1 * (1 / 10) * η / 2) ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := by nlinarith
      linarith
    exact ⟨div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.two_le_pi]))
        (by linarith),
      by rw [div_lt_iff₀ (by linarith)]; linarith [(Real.sin_le hθ0).trans hθ1]⟩
  have hS23 := hS_bd (2 / 3) right_mem_uIcc
  have hE_le : Real.exp (-1 * Real.sqrt (1 / 10)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Real.sqrt_nonneg (1 / 10 : ℝ)])
  have hnumG : 0 < 1 - Real.exp (-1 * Real.sqrt (1 / 10)) *
      lowO2GradS 1 (1 / 10) (fun _ ↦ 1) (2 / 3) := by nlinarith
  have hdenG : 0 < Real.exp (-1 * Real.sqrt (1 / 10)) +
      lowO2GradS 1 (1 / 10) (fun _ ↦ 1) (2 / 3) := by
        linarith [Real.exp_pos (-1 * Real.sqrt (1 / 10))]
  have hcos : ∀ η ∈ uIcc (0 : ℝ) (2 / 3),
      Real.cos (1 * (1 / 10) * calT (fun _ ↦ 1) η / 2) ≠ 0 := fun η hη ↦ by
    rw [uIcc_of_le (by norm_num)] at hη; rw [calT_const_one]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hη.1, Real.two_le_pi],
      by linarith [hη.2, Real.two_le_pi]⟩).ne'
  have htanh : ∀ y : ℝ, |Real.tanh y| < 1 := fun y ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos y),
      div_lt_one (Real.cosh_pos y), abs_lt]
    exact ⟨by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos y],
      by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-y)]⟩
  have hdomG : |Real.exp (-1 * (1 / 10) * calT (fun _ ↦ 1) (2 / 3)) *
      Real.tanh (1 * Real.sqrt (1 / 10) / 2)| < 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), calT_const_one]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by norm_num))).trans_lt (htanh _)
  have hdom : ∀ η ∈ uIcc (0 : ℝ) (2 / 3), |Real.exp (1 * (1 / 10) * calT (fun _ ↦ 1) η) *
      Real.tanh (lowO2SymmG 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1 * Real.sqrt (1 / 10) / 2)| < 1 :=
    fun η hη ↦ by
    rw [uIcc_of_le (by norm_num)] at hη
    rw [show lowO2SymmG 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1 * Real.sqrt (1 / 10) / 2 =
        Real.artanh (Real.exp (-1 * (1 / 10) * calT (fun _ ↦ 1) (2 / 3)) *
          Real.tanh (1 * Real.sqrt (1 / 10) / 2)) by rw [lowO2SymmG_apply]; field_simp,
      Real.tanh_artanh (abs_lt.mp hdomG), ← mul_assoc, ← Real.exp_add, calT_const_one,
      calT_const_one, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by linarith [hη.2]))).trans_lt (htanh _)
  have hE_gt : (1 / 3 : ℝ) < Real.exp (-lowO2GradG 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1 *
      Real.sqrt (1 / 10)) := by
    have hκ_pos : 0 < Real.sqrt (1 / 10 : ℝ) := by positivity
    have hκ_lt : Real.sqrt (1 / 10 : ℝ) < 1 :=
      (Real.sqrt_lt' one_pos).mpr (by norm_num)
    have hE1 : (1 / 3 : ℝ) < Real.exp (-1 * Real.sqrt (1 / 10)) := by
      rw [neg_one_mul, Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
      linarith [(Real.exp_lt_exp.mpr hκ_lt).trans Real.exp_one_lt_three]
    have hG_eq : Real.exp (-lowO2GradG 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1 * Real.sqrt (1 / 10)) =
        (Real.exp (-1 * Real.sqrt (1 / 10)) + lowO2GradS 1 (1 / 10) (fun _ ↦ 1) (2 / 3)) /
          (1 - Real.exp (-1 * Real.sqrt (1 / 10)) *
            lowO2GradS 1 (1 / 10) (fun _ ↦ 1) (2 / 3)) := by
      rw [lowO2GradG_apply, show -((1 / Real.sqrt (1 / 10)) *
          Real.log ((1 - Real.exp (-1 * Real.sqrt (1 / 10)) *
              lowO2GradS 1 (1 / 10) (fun _ ↦ 1) (2 / 3)) /
            (Real.exp (-1 * Real.sqrt (1 / 10)) +
              lowO2GradS 1 (1 / 10) (fun _ ↦ 1) (2 / 3)))) *
          Real.sqrt (1 / 10) =
        -Real.log ((1 - Real.exp (-1 * Real.sqrt (1 / 10)) *
            lowO2GradS 1 (1 / 10) (fun _ ↦ 1) (2 / 3)) /
          (Real.exp (-1 * Real.sqrt (1 / 10)) +
            lowO2GradS 1 (1 / 10) (fun _ ↦ 1) (2 / 3))) by
        field_simp [hκ_pos.ne']]
      rw [Real.exp_neg, Real.exp_log (div_pos hnumG hdenG), inv_div]
    rw [hG_eq, lt_div_iff₀ hnumG]
    nlinarith [hS23.1, Real.exp_pos (-1 * Real.sqrt (1 / 10))]
  exact ⟨(lowO2Grad_linear_charDensitySol_small_u0_isBigO one_ne_zero (by norm_num) 1
      continuous_const hnumG hdenG hcos (fun η hη ↦ by have := (hS_bd η hη).1; positivity)
      (fun η hη ↦ by linarith [(hS_bd η hη).2, hE_gt])).1,
    lowO2GradFront_le_one_iff (by norm_num) 1 (fun _ ↦ 1) hS23.1 (hS23.2.trans (by norm_num)),
    (lowO2Symm_linear_charDensitySol_small_u0_isBigO one_ne_zero (by norm_num) 1
      continuous_const one_ne_zero hdomG hdom).1⟩

/-- Unconditional joint witness instantiating `isOuterHyperbolicSol_lowO2GradProfile`,
`isOuterHyperbolicSol_lowO2SymmProfile`, `isOuterChemoODESol_outerSinhSol_normalized`,
`hasDerivAt_lowO2GradNormalizedFront`, and `strictAntiOn_lowO2GradNormalizedFrontSpeed_lam_zero`. -/
theorem lowO2_outer_verification_witness :
    IsOuterHyperbolicSol (fun t x ↦ lowO2GradChemoSpace 1 (1 / 10) x * (fun _ ↦ 1) t)
        (fun t x ↦ id (outerSinhSol (1 / 10) (fun _ ↦ 1) t x))
        (Ioo 0 (2 / 3)) (Ioo (1 / 2) 1)
        (lowO2GradProfile 1 (1 / 10) id (fun _ ↦ 1 / 20) (fun _ ↦ 1)) ∧
    IsOuterHyperbolicSol (fun t x ↦ lowO2SymmChemoSpace 1 (1 / 10) x * (fun _ ↦ 1) t)
        (fun t x ↦ id (outerCoshSol (1 / 10) (fun _ ↦ 1) t x))
        (Ioo 0 (2 / 3)) (Ioo (1 / 2) 1)
        (lowO2SymmProfile 1 (1 / 10) id (fun _ ↦ 1 / 20) (fun _ ↦ 1)) ∧
    IsOuterChemoODESol (1 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 1)
        (outerSinhSol (1 / 10) (lowO2GradNormalizedAmp (1 / 10) (fun _ ↦ 1))) ∧
    HasDerivAt (lowO2GradNormalizedFront 1 (1 / 10) (fun _ ↦ 1))
        (lowO2GradNormalizedFrontSpeed 1 (1 / 10) (fun _ ↦ 1) 0) 0 ∧
    (0 < lowO2GradNormalizedFrontSpeed 1 4 (fun _ ↦ 1) 0 ∧
      lowO2GradNormalizedFrontSpeed 1 4 (fun _ ↦ 1) 0 <
        lowO2GradNormalizedFrontSpeed 1 1 (fun _ ↦ 1) 0) := by
  have hS_bd : ∀ η ∈ Icc (0 : ℝ) (2 / 3),
      0 ≤ lowO2GradS 1 (1 / 10) (fun _ ↦ 1) η ∧
        lowO2GradS 1 (1 / 10) (fun _ ↦ 1) η < 1 / 25 := fun η hη ↦ by
    rw [lowO2GradS_apply, calT_const_one, Real.tan_eq_sin_div_cos]
    have hθ0 : 0 ≤ (1 : ℝ) * (1 / 10) * η / 2 := by linarith [hη.1]
    have hθ1 : (1 : ℝ) * (1 / 10) * η / 2 ≤ 1 / 30 := by linarith [hη.2]
    have hcos : (9 / 10 : ℝ) < Real.cos (1 * (1 / 10) * η / 2) := by
      have hsq := Real.one_sub_sq_div_two_le_cos (x := 1 * (1 / 10) * η / 2)
      have hpow : (1 * (1 / 10) * η / 2) ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := by nlinarith
      linarith
    exact ⟨div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.two_le_pi]))
        (by linarith),
      by rw [div_lt_iff₀ (by linarith)]; linarith [(Real.sin_le hθ0).trans hθ1]⟩
  have hcos : ∀ t ∈ Ioo (0 : ℝ) (2 / 3), ∀ η ∈ uIcc (0 : ℝ) t,
      Real.cos (1 * (1 / 10) * calT (fun _ ↦ 1) η / 2) ≠ 0 := fun t ht η hη ↦ by
    rw [uIcc_of_le ht.1.le] at hη; rw [calT_const_one]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hη.1, Real.two_le_pi],
      by linarith [hη.2, ht.2, Real.two_le_pi]⟩).ne'
  have hκ_lo : (1 / 4 : ℝ) < Real.sqrt (1 / 10) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hκ_hi : Real.sqrt (1 / 10 : ℝ) < 1 / 3 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 3)).mpr (by norm_num)
  have hE_lo : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, (1 / 3 : ℝ) < Real.exp (-x * Real.sqrt (1 / 10)) := by
    intro x hx
    have hlt : Real.exp (x * Real.sqrt (1 / 10)) < 3 :=
      (Real.exp_lt_exp.mpr (by nlinarith [hx.2, hκ_hi])).trans Real.exp_one_lt_three
    rw [neg_mul, Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
    linarith
  have hE_hi : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, Real.exp (-x * Real.sqrt (1 / 10)) < 8 / 9 := by
    intro x hx
    have hgt : (9 / 8 : ℝ) < Real.exp (x * Real.sqrt (1 / 10)) := by
      have h1 : (1 / 8 : ℝ) < x * Real.sqrt (1 / 10) := by nlinarith [hx.1, hκ_lo]
      linarith [Real.add_one_lt_exp (by linarith : x * Real.sqrt (1 / 10) ≠ 0)]
    rw [neg_mul, Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  have hnumG : ∀ t ∈ Ioo (0 : ℝ) (2 / 3), ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      0 < 1 - Real.exp (-x * Real.sqrt (1 / 10)) * lowO2GradS 1 (1 / 10) (fun _ ↦ 1) t := by
    intro t ht x hx
    have hS := hS_bd t ⟨ht.1.le, ht.2.le⟩
    have hE1 : Real.exp (-x * Real.sqrt (1 / 10)) < 1 := (hE_hi x hx).trans (by norm_num)
    nlinarith
  have hdenG : ∀ t ∈ Ioo (0 : ℝ) (2 / 3), ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      0 < Real.exp (-x * Real.sqrt (1 / 10)) + lowO2GradS 1 (1 / 10) (fun _ ↦ 1) t := by
    intro t ht x hx
    have hS := hS_bd t ⟨ht.1.le, ht.2.le⟩
    linarith [hE_lo x hx]
  have hEs_bd : ∀ t ∈ Ioo (0 : ℝ) (2 / 3), ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      (1 / 3 : ℝ) < Real.exp (-(lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x) * Real.sqrt (1 / 10)) ∧
      Real.exp (-(lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x) * Real.sqrt (1 / 10)) < 1 := by
    intro t ht x hx
    have hκ_pos : 0 < Real.sqrt (1 / 10 : ℝ) := by positivity
    have hS := hS_bd t ⟨ht.1.le, ht.2.le⟩
    have hE1 := hE_lo x hx
    have hE2 := hE_hi x hx
    have hng := hnumG t ht x hx
    have hdg := hdenG t ht x hx
    have hG_eq : Real.exp (-lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x * Real.sqrt (1 / 10)) =
        (Real.exp (-x * Real.sqrt (1 / 10)) + lowO2GradS 1 (1 / 10) (fun _ ↦ 1) t) /
          (1 - Real.exp (-x * Real.sqrt (1 / 10)) * lowO2GradS 1 (1 / 10) (fun _ ↦ 1) t) := by
      rw [lowO2GradG_apply, show -((1 / Real.sqrt (1 / 10)) * Real.log
          ((1 - Real.exp (-x * Real.sqrt (1 / 10)) * lowO2GradS 1 (1 / 10) (fun _ ↦ 1) t) /
            (Real.exp (-x * Real.sqrt (1 / 10)) + lowO2GradS 1 (1 / 10) (fun _ ↦ 1) t))) *
            Real.sqrt (1 / 10) =
          -Real.log ((1 -
            Real.exp (-x * Real.sqrt (1 / 10)) * lowO2GradS 1 (1 / 10) (fun _ ↦ 1) t) /
            (Real.exp (-x * Real.sqrt (1 / 10)) + lowO2GradS 1 (1 / 10) (fun _ ↦ 1) t)) by
          field_simp [hκ_pos.ne'],
        Real.exp_neg, Real.exp_log (div_pos hng hdg), inv_div]
    rw [hG_eq]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hng]; nlinarith [Real.exp_pos (-x * Real.sqrt (1 / 10))]
    · rw [div_lt_one hng]; nlinarith
  have hnum_grad : ∀ t ∈ Ioo (0 : ℝ) (2 / 3), ∀ x ∈ Ioo (1 / 2 : ℝ) 1, ∀ η ∈ uIcc (0 : ℝ) t,
      0 < 1 + Real.exp (-(lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x) * Real.sqrt (1 / 10)) *
        lowO2GradS 1 (1 / 10) (fun _ ↦ 1) η := fun t ht x _ η hη ↦ by
    rw [uIcc_of_le ht.1.le] at hη
    have hS := (hS_bd η ⟨hη.1, hη.2.trans ht.2.le⟩).1
    positivity
  have hden_grad : ∀ t ∈ Ioo (0 : ℝ) (2 / 3), ∀ x ∈ Ioo (1 / 2 : ℝ) 1, ∀ η ∈ uIcc (0 : ℝ) t,
      0 < Real.exp (-(lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x) * Real.sqrt (1 / 10)) -
        lowO2GradS 1 (1 / 10) (fun _ ↦ 1) η := fun t ht x hx η hη ↦ by
    rw [uIcc_of_le ht.1.le] at hη
    have hS := (hS_bd η ⟨hη.1, hη.2.trans ht.2.le⟩).2
    linarith [(hEs_bd t ht x hx).1]
  have hden_u_grad : ∀ t ∈ Ioo (0 : ℝ) (2 / 3), ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      1 + (1 / 20 : ℝ) * ∫ η in (0 : ℝ)..t, id (outerSinhSol (1 / 10) (fun _ ↦ 1) η
          (lowO2GradF 1 (1 / 10) (fun _ ↦ 1) η (lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x))) *
        Real.exp (∫ ξ in (0 : ℝ)..η, lowO2GradK id 1 (1 / 10) (fun _ ↦ 1) ξ
          (lowO2GradF 1 (1 / 10) (fun _ ↦ 1) ξ (lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x))) ≠ 0 := by
    intro t ht x hx
    have hnn : ∀ η ∈ Icc (0 : ℝ) t,
        0 ≤ id (outerSinhSol (1 / 10) (fun _ ↦ 1) η
            (lowO2GradF 1 (1 / 10) (fun _ ↦ 1) η (lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x))) *
          Real.exp (∫ ξ in (0 : ℝ)..η, lowO2GradK id 1 (1 / 10) (fun _ ↦ 1) ξ
            (lowO2GradF 1 (1 / 10) (fun _ ↦ 1) ξ (lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x))) := by
      intro η hη
      have hη' : η ∈ uIcc (0 : ℝ) t := (uIcc_of_le ht.1.le).symm ▸ hη
      have hn := hnum_grad t ht x hx η hη'
      have hd := hden_grad t ht x hx η hη'
      have hEs := hEs_bd t ht x hx
      have hS_nn := (hS_bd η ⟨hη.1, hη.2.trans ht.2.le⟩).1
      have hrat_gt : 1 < (1 + Real.exp (-lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x *
          Real.sqrt (1 / 10)) * lowO2GradS 1 (1 / 10) (fun _ ↦ 1) η) /
          (Real.exp (-lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x * Real.sqrt (1 / 10)) -
            lowO2GradS 1 (1 / 10) (fun _ ↦ 1) η) := by
        rw [one_lt_div hd]; nlinarith [Real.exp_pos (-lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x *
          Real.sqrt (1 / 10))]
      have hF_pos : 0 < lowO2GradF 1 (1 / 10) (fun _ ↦ 1) η
          (lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x) := by
        rw [lowO2GradF_apply]
        exact mul_pos (by positivity) (Real.log_pos hrat_gt)
      simp only [id_eq, outerSinhSol_apply, one_mul]
      have harg_nn : 0 ≤ Real.sqrt (1 / 10) * lowO2GradF 1 (1 / 10) (fun _ ↦ 1) η
          (lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x) := by positivity
      have hsinh_nn : 0 ≤ Real.sinh (Real.sqrt (1 / 10) * lowO2GradF 1 (1 / 10) (fun _ ↦ 1) η
          (lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x)) := by
        rw [Real.sinh_eq]
        have hle := Real.exp_le_exp.mpr (by linarith [harg_nn] :
          -(Real.sqrt (1 / 10) * lowO2GradF 1 (1 / 10) (fun _ ↦ 1) η
            (lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x)) ≤
            Real.sqrt (1 / 10) * lowO2GradF 1 (1 / 10) (fun _ ↦ 1) η
              (lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x))
        linarith
      exact mul_nonneg hsinh_nn (Real.exp_pos _).le
    have hint_nn : 0 ≤ ∫ η in (0 : ℝ)..t, id (outerSinhSol (1 / 10) (fun _ ↦ 1) η
        (lowO2GradF 1 (1 / 10) (fun _ ↦ 1) η (lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x))) *
        Real.exp (∫ ξ in (0 : ℝ)..η, lowO2GradK id 1 (1 / 10) (fun _ ↦ 1) ξ
          (lowO2GradF 1 (1 / 10) (fun _ ↦ 1) ξ (lowO2GradG 1 (1 / 10) (fun _ ↦ 1) t x))) :=
      intervalIntegral.integral_nonneg ht.1.le hnn
    linarith
  have htanh : ∀ y : ℝ, |Real.tanh y| < 1 := fun y ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos y),
      div_lt_one (Real.cosh_pos y), abs_lt]
    exact ⟨by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos y],
      by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-y)]⟩
  have hdomG : ∀ t ∈ Ioo (0 : ℝ) (2 / 3), ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      |Real.exp (-1 * (1 / 10) * calT (fun _ ↦ 1) t) *
        Real.tanh (x * Real.sqrt (1 / 10) / 2)| < 1 := fun t ht x _ ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), calT_const_one]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by linarith [ht.1]))).trans_lt (htanh _)
  have hdom : ∀ t ∈ Ioo (0 : ℝ) (2 / 3), ∀ x ∈ Ioo (1 / 2 : ℝ) 1, ∀ η ∈ uIcc (0 : ℝ) t,
      |Real.exp (1 * (1 / 10) * calT (fun _ ↦ 1) η) *
        Real.tanh (lowO2SymmG 1 (1 / 10) (fun _ ↦ 1) t x * Real.sqrt (1 / 10) / 2)| < 1 := by
    intro t ht x hx η hη
    rw [uIcc_of_le ht.1.le] at hη
    have hκ_pos : 0 < Real.sqrt (1 / 10 : ℝ) := by positivity
    rw [show lowO2SymmG 1 (1 / 10) (fun _ ↦ 1) t x * Real.sqrt (1 / 10) / 2 =
        Real.artanh (Real.exp (-1 * (1 / 10) * calT (fun _ ↦ 1) t) *
          Real.tanh (x * Real.sqrt (1 / 10) / 2)) by rw [lowO2SymmG_apply]; field_simp,
      Real.tanh_artanh (abs_lt.mp (hdomG t ht x hx)), ← mul_assoc, ← Real.exp_add, calT_const_one,
      calT_const_one, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by linarith [hη.2]))).trans_lt (htanh _)
  have hden_u_symm : ∀ t ∈ Ioo (0 : ℝ) (2 / 3), ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      1 + (1 / 20 : ℝ) * ∫ η in (0 : ℝ)..t, id (outerCoshSol (1 / 10) (fun _ ↦ 1) η
          (lowO2SymmF 1 (1 / 10) (fun _ ↦ 1) η (lowO2SymmG 1 (1 / 10) (fun _ ↦ 1) t x))) *
        Real.exp (∫ ξ in (0 : ℝ)..η, lowO2SymmK id 1 (1 / 10) (fun _ ↦ 1) ξ
          (lowO2SymmF 1 (1 / 10) (fun _ ↦ 1) ξ (lowO2SymmG 1 (1 / 10) (fun _ ↦ 1) t x))) ≠ 0 := by
    intro t ht x hx
    have hnn : ∀ η ∈ Icc (0 : ℝ) t,
        0 ≤ id (outerCoshSol (1 / 10) (fun _ ↦ 1) η
            (lowO2SymmF 1 (1 / 10) (fun _ ↦ 1) η (lowO2SymmG 1 (1 / 10) (fun _ ↦ 1) t x))) *
          Real.exp (∫ ξ in (0 : ℝ)..η, lowO2SymmK id 1 (1 / 10) (fun _ ↦ 1) ξ
            (lowO2SymmF 1 (1 / 10) (fun _ ↦ 1) ξ (lowO2SymmG 1 (1 / 10) (fun _ ↦ 1) t x))) :=
      fun η _ ↦ by
        simp only [id_eq, outerCoshSol_apply, one_mul]
        exact mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le
    have hint_nn : 0 ≤ ∫ η in (0 : ℝ)..t, id (outerCoshSol (1 / 10) (fun _ ↦ 1) η
        (lowO2SymmF 1 (1 / 10) (fun _ ↦ 1) η (lowO2SymmG 1 (1 / 10) (fun _ ↦ 1) t x))) *
        Real.exp (∫ ξ in (0 : ℝ)..η, lowO2SymmK id 1 (1 / 10) (fun _ ↦ 1) ξ
          (lowO2SymmF 1 (1 / 10) (fun _ ↦ 1) ξ (lowO2SymmG 1 (1 / 10) (fun _ ↦ 1) t x))) :=
      intervalIntegral.integral_nonneg ht.1.le hnn
    linarith
  refine ⟨isOuterHyperbolicSol_lowO2GradProfile (by norm_num) 1 contDiff_id contDiff_const
      (fun _ _ _ _ ↦ differentiableAt_const _) hnumG hdenG hcos hnum_grad hden_grad hden_u_grad,
    isOuterHyperbolicSol_lowO2SymmProfile (by norm_num) 1 contDiff_id contDiff_const
      (fun _ _ _ _ ↦ differentiableAt_const _) hdomG hdom hden_u_symm,
    isOuterChemoODESol_outerSinhSol_normalized (by norm_num) (fun _ ↦ 1),
    hasDerivAt_lowO2GradNormalizedFront (by norm_num) 1 continuous_const (by simp [Real.pi_pos]),
    ?_, strictAntiOn_lowO2GradNormalizedFrontSpeed_lam_zero one_pos one_pos
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 4) (by norm_num : (1 : ℝ) < 4)⟩
  rw [lowO2GradNormalizedFrontSpeed_zero]
  refine div_pos (by positivity) ?_
  rw [Real.sinh_eq]
  have hs4 : (0 : ℝ) < Real.sqrt 4 := by positivity
  have hlt : Real.exp (-Real.sqrt 4) < Real.exp (Real.sqrt 4) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

end Papers.arxiv_2210_14217
