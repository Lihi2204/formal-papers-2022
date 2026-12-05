module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, Bishal Chhetri, D. K. K.
   Vamsi, Swapna Muthusamy, Vijay M. Bhagat, "A Comprehensive and Detailed Within-Host Modeling
   Study involving crucial Bio markers and Optimal Drug regimen for Lepra Type-I Reaction : A
   Deterministic Approach", arXiv:2208.01980, https://arxiv.org/abs/2208.01980. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01980.OptimalControlExistence
public import PaperLib.Optimization.Control.TrajectoryCompactness
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Optimal Control Existence, Lagrangian Bounds, and Boyarsky-Proof Errata (`Sec 7.2 & 7.5`)

Existence of optimal controls for MDT (`main.tex` Theorem 5, L853–911) and delayed MDT plus
corticosteroid (`main.tex` Section 7.5, L1157) via 4D epigraph control-affine compactness under
standard Lean axioms, plus Lagrangian bounds and Boyarsky-proof counterexamples (`L869–907`).
-/

public section

namespace Papers.arxiv_2208_01980

open Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### Section 1: Lagrangian nonnegativity and coordinatewise monotonicity -/

private lemma eucl3_norm_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma eucl2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private noncomputable def genLagrangian (isCubic : Bool) (P Q R W_C : ℝ)
    (x d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) : ℝ :=
  x 1 + x 2 + P * ((d₁ 0) ^ 2 + (d₁ 1) ^ 2 + (d₁ 2) ^ 3) +
    Q * ((d₂ 0) ^ 2 + (d₂ 1) ^ 2 + cond isCubic ((d₂ 2) ^ 3) ((d₂ 2) ^ 2)) +
    R * ‖d₃‖ ^ 2 + W_C * c ^ 2

private lemma genLagrangian_nonneg {isCubic : Bool} {P Q R W_C : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hWC : 0 ≤ W_C) {x d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    {d₃ : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hx : x ∈ ODE.nonnegOrthant (Fin 3))
    (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i) :
    0 ≤ genLagrangian isCubic P Q R W_C x d₁ d₂ d₃ c := by
  have := hx 1; have := hx 2; have := pow_nonneg (hd₁ 2) 3; have := pow_nonneg (hd₂ 2) 3
  cases isCubic <;> dsimp only [genLagrangian, cond] <;> positivity

private lemma genLagrangian_monoOn_nonneg (isCubic : Bool) {P Q R W_C : ℝ}
    (x : EuclideanSpace ℝ (Fin 3)) {d₁ d₁' d₂ d₂' : EuclideanSpace ℝ (Fin 3)}
    {d₃ d₃' : EuclideanSpace ℝ (Fin 2)} {c c' : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hWC : 0 ≤ W_C) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₁' : ∀ i, d₁ i ≤ d₁' i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hd₂' : ∀ i, d₂ i ≤ d₂' i) (hd₃ : ∀ j, 0 ≤ d₃ j) (hd₃' : ∀ j, d₃ j ≤ d₃' j)
    (hc : 0 ≤ c) (hc' : c ≤ c') :
    genLagrangian isCubic P Q R W_C x d₁ d₂ d₃ c ≤
      genLagrangian isCubic P Q R W_C x d₁' d₂' d₃' c' := by
  dsimp only [genLagrangian]; rw [eucl2_norm_sq d₃, eucl2_norm_sq d₃']
  cases isCubic <;> dsimp only [cond] <;> gcongr <;> first
    | exact hd₁ _ | exact hd₁' _ | exact hd₂ _ | exact hd₂' _ | exact hd₃ _ | exact hd₃' _

/-- Nonnegativity of `mdtLagrangian` on nonnegative state and drug controls. -/
theorem mdtLagrangian_nonneg {P Q R : ℝ} {x d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    {d₃ : EuclideanSpace ℝ (Fin 2)} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hx : x ∈ ODE.nonnegOrthant (Fin 3)) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i) :
    0 ≤ mdtLagrangian P Q R x d₁ d₂ d₃ := by
  simpa only [mdtLagrangian_def, genLagrangian, cond, eucl3_norm_sq, zero_mul, add_zero] using
    genLagrangian_nonneg (isCubic := false) (c := 0) hP hQ hR le_rfl hx hd₁ hd₂

/-- Nonnegativity of `mdtCubicLagrangian` on nonnegative state and drug controls. -/
theorem mdtCubicLagrangian_nonneg {P Q R : ℝ} {x d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    {d₃ : EuclideanSpace ℝ (Fin 2)} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hx : x ∈ ODE.nonnegOrthant (Fin 3)) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i) :
    0 ≤ mdtCubicLagrangian P Q R x d₁ d₂ d₃ := by
  simpa only [mdtCubicLagrangian_def, genLagrangian, cond, zero_mul, add_zero] using
    genLagrangian_nonneg (isCubic := true) (c := 0) hP hQ hR le_rfl hx hd₁ hd₂

/-- Nonnegativity of `steroidLagrangian` on nonnegative state and drug controls. -/
theorem steroidLagrangian_nonneg {P Q R W_C : ℝ} {x d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    {d₃ : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hWC : 0 ≤ W_C) (hx : x ∈ ODE.nonnegOrthant (Fin 3)) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) : 0 ≤ steroidLagrangian P Q R W_C x d₁ d₂ d₃ c := by
  simpa only [steroidLagrangian_def, mdtCubicLagrangian_def, genLagrangian, cond] using
    genLagrangian_nonneg (isCubic := true) (c := c) hP hQ hR hWC hx hd₁ hd₂

/-- Coordinatewise monotonicity of `mdtLagrangian` on nonnegative controls for fixed state. -/
theorem mdtLagrangian_monoOn_nonneg {P Q R : ℝ} (x : EuclideanSpace ℝ (Fin 3))
    {d₁ d₁' d₂ d₂' : EuclideanSpace ℝ (Fin 3)} {d₃ d₃' : EuclideanSpace ℝ (Fin 2)}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₁' : ∀ i, d₁ i ≤ d₁' i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) (hd₂' : ∀ i, d₂ i ≤ d₂' i) (hd₃ : ∀ j, 0 ≤ d₃ j)
    (hd₃' : ∀ j, d₃ j ≤ d₃' j) :
    mdtLagrangian P Q R x d₁ d₂ d₃ ≤ mdtLagrangian P Q R x d₁' d₂' d₃' := by
  simpa only [mdtLagrangian_def, genLagrangian, cond, eucl3_norm_sq, zero_mul, add_zero] using
    genLagrangian_monoOn_nonneg false x hP hQ hR le_rfl hd₁ hd₁' hd₂ hd₂' hd₃ hd₃' le_rfl le_rfl

/-- Coordinatewise monotonicity of `mdtCubicLagrangian` on nonnegative controls. -/
theorem mdtCubicLagrangian_monoOn_nonneg {P Q R : ℝ} (x : EuclideanSpace ℝ (Fin 3))
    {d₁ d₁' d₂ d₂' : EuclideanSpace ℝ (Fin 3)} {d₃ d₃' : EuclideanSpace ℝ (Fin 2)}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₁' : ∀ i, d₁ i ≤ d₁' i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) (hd₂' : ∀ i, d₂ i ≤ d₂' i) (hd₃ : ∀ j, 0 ≤ d₃ j)
    (hd₃' : ∀ j, d₃ j ≤ d₃' j) :
    mdtCubicLagrangian P Q R x d₁ d₂ d₃ ≤ mdtCubicLagrangian P Q R x d₁' d₂' d₃' := by
  simpa only [mdtCubicLagrangian_def, genLagrangian, cond, zero_mul, add_zero] using
    genLagrangian_monoOn_nonneg true x hP hQ hR le_rfl hd₁ hd₁' hd₂ hd₂' hd₃ hd₃' le_rfl le_rfl

/-- Coordinatewise monotonicity of `steroidLagrangian` on nonnegative controls for fixed state. -/
theorem steroidLagrangian_monoOn_nonneg {P Q R W_C : ℝ} (x : EuclideanSpace ℝ (Fin 3))
    {d₁ d₁' d₂ d₂' : EuclideanSpace ℝ (Fin 3)} {d₃ d₃' : EuclideanSpace ℝ (Fin 2)} {c c' : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hWC : 0 ≤ W_C) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (hd₁' : ∀ i, d₁ i ≤ d₁' i) (hd₂ : ∀ i, 0 ≤ d₂ i) (hd₂' : ∀ i, d₂ i ≤ d₂' i)
    (hd₃ : ∀ j, 0 ≤ d₃ j) (hd₃' : ∀ j, d₃ j ≤ d₃' j) (hc : 0 ≤ c) (hc' : c ≤ c') :
    steroidLagrangian P Q R W_C x d₁ d₂ d₃ c ≤ steroidLagrangian P Q R W_C x d₁' d₂' d₃' c' := by
  simpa only [steroidLagrangian_def, mdtCubicLagrangian_def, genLagrangian, cond] using
    genLagrangian_monoOn_nonneg true x hP hQ hR hWC hd₁ hd₁' hd₂ hd₂' hd₃ hd₃' hc hc'

/-! ### Section 2: Convex epigraph and 4D control-affine infrastructure -/

private lemma r_mul_sqrt_convex {r₁ r₂ a b : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : (a * r₁ + b * r₂) * Real.sqrt (a * r₁ + b * r₂) ≤
      a * (r₁ * Real.sqrt r₁) + b * (r₂ * Real.sqrt r₂) := by
  set m := a * r₁ + b * r₂; have hm : 0 ≤ m := by positivity
  have ht (r : ℝ) (hr : 0 ≤ r) :
      m * Real.sqrt m + 3 / 2 * Real.sqrt m * (r - m) ≤ r * Real.sqrt r := by
    have hs : 0 ≤ (Real.sqrt r - Real.sqrt m) ^ 2 * (2 * Real.sqrt r + Real.sqrt m) := by
      positivity
    linarith [show 2 * (r * Real.sqrt r - m * Real.sqrt m) - 3 * Real.sqrt m * (r - m) =
        (Real.sqrt r - Real.sqrt m) ^ 2 * (2 * Real.sqrt r + Real.sqrt m) by
      rw [show r * Real.sqrt r = Real.sqrt r ^ 2 * Real.sqrt r by rw [Real.sq_sqrt hr],
        show m * Real.sqrt m = Real.sqrt m ^ 2 * Real.sqrt m by rw [Real.sq_sqrt hm],
        show r - m = Real.sqrt r ^ 2 - Real.sqrt m ^ 2 by rw [Real.sq_sqrt hr, Real.sq_sqrt hm]]
      ring]
  linarith [mul_le_mul_of_nonneg_left (ht r₁ hr₁) ha, mul_le_mul_of_nonneg_left (ht r₂ hr₂) hb,
    show a * (m * Real.sqrt m + 3 / 2 * Real.sqrt m * (r₁ - m)) +
      b * (m * Real.sqrt m + 3 / 2 * Real.sqrt m * (r₂ - m)) = m * Real.sqrt m by
      linear_combination (m * Real.sqrt m - 3 / 2 * Real.sqrt m * m) * hab]

private lemma sq_convex_comb {r₁ r₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * r₁ + b * r₂) ^ 2 ≤ a * r₁ ^ 2 + b * r₂ ^ 2 := by
  nlinarith [show 0 ≤ a * b * (r₁ - r₂) ^ 2 by positivity]

private noncomputable def ctrlToAffine
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) : Fin 9 → ℝ
  | 0 => d₁ 0 | 1 => d₁ 1 | 2 => (d₁ 2) ^ 2 | 3 => d₂ 0 | 4 => d₂ 1
  | 5 => (d₂ 2) ^ 2 | 6 => d₃ 0 | 7 => d₃ 1 | 8 => c

private noncomputable def proj3L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj i.castSucc)

private noncomputable def augField0 (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![ω - β * y 0 * y 2 - (γ + μ₁) * y 0, β * y 0 * y 2 - (δ + μ₁) * y 1,
    α * y 1 - (cytokineRemovalSum d + μ₂) * y 2, y 1 + y 2]

private noncomputable def augFieldK (k : Fin 10) (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  let s (j : Fin 4) := EuclideanSpace.single j (1 : ℝ)
  match k with
  | 0 => (-y 0) • s 0 | 1 => (-y 1) • s 1 | 2 => (-y 2) • s 2 | 3 => (-y 0) • s 0
  | 4 => (-y 1) • s 1 | 5 => (-y 1) • s 2 | 6 => (y 0) • s 0  | 7 => (-y 1) • s 2
  | 8 => (y 0) • s 0  | 9 => s 3

private lemma continuous_augField0 (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    Continuous (augField0 ω β γ μ₁ δ α μ₂ d) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)

private lemma continuous_augFieldK (k : Fin 10) : Continuous (augFieldK k) := by
  have hp (i : Fin 4) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).continuous
  have hs {s : EuclideanSpace ℝ (Fin 4) → ℝ} (h : Continuous s)
      (v : EuclideanSpace ℝ (Fin 4)) : Continuous (fun y ↦ s y • v) :=
    h.smul continuous_const
  fin_cases k <;> [exact hs (hp 0).neg _; exact hs (hp 1).neg _; exact hs (hp 2).neg _;
    exact hs (hp 0).neg _; exact hs (hp 1).neg _; exact hs (hp 1).neg _; exact hs (hp 0) _;
    exact hs (hp 1).neg _; exact hs (hp 0) _; exact continuous_const]

private lemma augField_proj3 {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {d₁ d₂ : EuclideanSpace ℝ (Fin 3)} {d₃ : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    {y : EuclideanSpace ℝ (Fin 4)} {w : Fin 10 → ℝ}
    (hw : ∀ k : Fin 9, w k.castSucc = ctrlToAffine d₁ d₂ d₃ c k) :
    proj3L (augField0 ω β γ μ₁ δ α μ₂ d y + ∑ k : Fin 10, w k • augFieldK k y) =
      steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c (proj3L y) := by
  ext i
  let q := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp proj3L
  change q (augField0 ω β γ μ₁ δ α μ₂ d y + ∑ k : Fin 10, w k • augFieldK k y) =
    steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c (proj3L y) i
  rw [map_add, map_sum, Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_succ, map_smul, smul_eq_mul, hw]
  fin_cases i <;> simp [q, augField0, augFieldK, proj3L, ctrlToAffine] <;> ring

private lemma augField_coord3 (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (y : EuclideanSpace ℝ (Fin 4)) (w : Fin 10 → ℝ) :
    (augField0 ω β γ μ₁ δ α μ₂ d y + ∑ k : Fin 10, w k • augFieldK k y) 3 = y 1 + y 2 + w 9 := by
  let p3 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3
  change p3 (augField0 ω β γ μ₁ δ α μ₂ d y + ∑ k : Fin 10, w k • augFieldK k y) =
    y 1 + y 2 + w 9
  rw [map_add, map_sum, Fin.sum_univ_castSucc]
  simp [p3, augField0, augFieldK, Fin.sum_univ_succ]

private noncomputable def runningCostPhi (isCubic : Bool) (P Q R W_C : ℝ) (u : Fin 9 → ℝ) : ℝ :=
  P * ((u 0) ^ 2 + (u 1) ^ 2 + u 2 * Real.sqrt (u 2)) +
    Q * ((u 3) ^ 2 + (u 4) ^ 2 + cond isCubic (u 5 * Real.sqrt (u 5)) (u 5)) +
    R * ((u 6) ^ 2 + (u 7) ^ 2) + W_C * (u 8) ^ 2

private lemma continuous_runningCostPhi (isCubic : Bool) (P Q R W_C : ℝ) :
    Continuous (runningCostPhi isCubic P Q R W_C) := by
  rw [show runningCostPhi isCubic P Q R W_C = fun u ↦ runningCostPhi isCubic P Q R W_C u from rfl]
  cases isCubic <;> dsimp only [runningCostPhi, cond] <;> fun_prop

private lemma runningCostPhi_convex {isCubic : Bool} {P Q R W_C : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hWC : 0 ≤ W_C) {u₁ u₂ : Fin 9 → ℝ} (hu₁ : ∀ k, 0 ≤ u₁ k)
    (hu₂ : ∀ k, 0 ≤ u₂ k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    runningCostPhi isCubic P Q R W_C (a • u₁ + b • u₂) ≤
      a * runningCostPhi isCubic P Q R W_C u₁ + b * runningCostPhi isCubic P Q R W_C u₂ := by
  have hs (k : Fin 9) := sq_convex_comb (r₁ := u₁ k) (r₂ := u₂ k) ha hb hab
  have h5 : cond isCubic ((a * u₁ 5 + b * u₂ 5) * Real.sqrt (a * u₁ 5 + b * u₂ 5))
      (a * u₁ 5 + b * u₂ 5) ≤ a * cond isCubic (u₁ 5 * Real.sqrt (u₁ 5)) (u₁ 5) +
      b * cond isCubic (u₂ 5 * Real.sqrt (u₂ 5)) (u₂ 5) := by
    cases isCubic <;>
      [simp only [cond, le_refl]; exact r_mul_sqrt_convex (hu₁ 5) (hu₂ 5) ha hb hab]
  dsimp only [runningCostPhi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hs 0) (hs 1))
      (r_mul_sqrt_convex (hu₁ 2) (hu₂ 2) ha hb hab)) hP)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hs 3) (hs 4)) h5) hQ))
    (mul_le_mul_of_nonneg_left (add_le_add (hs 6) (hs 7)) hR))
    (mul_le_mul_of_nonneg_left (hs 8) hWC)).trans_eq (by ring)

private lemma runningCostPhi_nonneg_le {isCubic : Bool} {P Q R W_C : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hWC : 0 ≤ W_C) {u M : Fin 9 → ℝ} (hu : ∀ k, u k ∈ Icc 0 (M k)) :
    0 ≤ runningCostPhi isCubic P Q R W_C u ∧
      runningCostPhi isCubic P Q R W_C u ≤ runningCostPhi isCubic P Q R W_C M := by
  have hsq (k : Fin 9) := pow_le_pow_left₀ (hu k).1 (hu k).2 2
  have hcu (k : Fin 9) := mul_le_mul (hu k).2 (Real.sqrt_le_sqrt (hu k).2) (Real.sqrt_nonneg _)
    ((hu k).1.trans (hu k).2)
  have := mul_nonneg (hu 2).1 (Real.sqrt_nonneg (u 2))
  have := mul_nonneg (hu 5).1 (Real.sqrt_nonneg (u 5)); have := (hu 5).1
  dsimp only [runningCostPhi]
  refine ⟨by cases isCubic <;> dsimp only [cond] <;> positivity,
    add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hsq 0) (hsq 1)) (hcu 2)) hP)
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hsq 3) (hsq 4))
        (by cases isCubic <;> [exact (hu 5).2; exact hcu 5])) hQ))
      (mul_le_mul_of_nonneg_left (add_le_add (hsq 6) (hsq 7)) hR))
      (mul_le_mul_of_nonneg_left (hsq 8) hWC)⟩

private lemma runningCostPhi_ctrlToAffine {isCubic : Bool} {P Q R W_C : ℝ}
    {x d₁ d₂ : EuclideanSpace ℝ (Fin 3)} {d₃ : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hd12 : 0 ≤ d₁ 2) (hd22 : 0 ≤ d₂ 2) :
    x 1 + x 2 + runningCostPhi isCubic P Q R W_C (ctrlToAffine d₁ d₂ d₃ c) =
      genLagrangian isCubic P Q R W_C x d₁ d₂ d₃ c := by
  dsimp only [runningCostPhi, ctrlToAffine, genLagrangian]
  rw [Real.sqrt_sq hd12, Real.sqrt_sq hd22, eucl2_norm_sq d₃]
  cases isCubic <;> dsimp only [cond] <;> ring

private def uOfEpi (w : Fin 10 → ℝ) : Fin 9 → ℝ := fun k ↦ w k.castSucc

private def epiSet (isCubic : Bool) (P Q R W_C : ℝ) (M : Fin 9 → ℝ) : Set (Fin 10 → ℝ) :=
  {w | (∀ k : Fin 9, uOfEpi w k ∈ Icc 0 (M k)) ∧
    runningCostPhi isCubic P Q R W_C (uOfEpi w) ≤ w 9 ∧ w 9 ≤ runningCostPhi isCubic P Q R W_C M}

private lemma epiSet_isCompact {isCubic : Bool} {P Q R W_C : ℝ} {M : Fin 9 → ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hWC : 0 ≤ W_C) :
    IsCompact (epiSet isCubic P Q R W_C M) := by
  have h1 : IsClosed {w : Fin 10 → ℝ | ∀ k : Fin 9, uOfEpi w k ∈ Icc 0 (M k)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (continuous_apply _)
  have hc : IsClosed (epiSet isCubic P Q R W_C M) := h1.inter ((isClosed_le
    ((continuous_runningCostPhi isCubic P Q R W_C).comp
      (continuous_pi fun _ ↦ continuous_apply _)) (continuous_apply 9)).inter
    (isClosed_le (continuous_apply 9) continuous_const))
  let M10 := Fin.snoc (α := fun _ ↦ ℝ) M (runningCostPhi isCubic P Q R W_C M)
  refine (isCompact_univ_pi (s := fun j ↦ Icc 0 (M10 j)) fun _ ↦
    isCompact_Icc).of_isClosed_subset hc fun w hw j _ ↦ ?_
  cases j using Fin.lastCases with
  | last => simpa only [M10, Fin.snoc_last] using
      ⟨(runningCostPhi_nonneg_le (isCubic := isCubic) hP hQ hR hWC hw.1).1.trans hw.2.1, hw.2.2⟩
  | cast k => simpa only [M10, Fin.snoc_castSucc, uOfEpi] using hw.1 k

private lemma epiSet_convex {isCubic : Bool} {P Q R W_C : ℝ} {M : Fin 9 → ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hWC : 0 ≤ W_C) :
    Convex ℝ (epiSet isCubic P Q R W_C M) := fun _ hw₁ _ hw₂ a b ha hb hab ↦ by
  refine ⟨fun k ↦ convex_Icc 0 (M k) (hw₁.1 k) (hw₂.1 k) ha hb hab, ?_, ?_⟩
  · refine (runningCostPhi_convex hP hQ hR hWC (fun k ↦ (hw₁.1 k).1) (fun k ↦ (hw₂.1 k).1)
      ha hb hab).trans ?_
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      add_le_add (mul_le_mul_of_nonneg_left hw₁.2.1 ha) (mul_le_mul_of_nonneg_left hw₂.2.1 hb)
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (add_le_add (mul_le_mul_of_nonneg_left hw₁.2.2 ha)
        (mul_le_mul_of_nonneg_left hw₂.2.2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-! ### Section 3: Theorem 5 and Section 7.5 optimal control existence -/

private lemma norm_le_sum_abs_fin4 (z : EuclideanSpace ℝ (Fin 4)) : ‖z‖ ≤ ∑ i : Fin 4, |z i| :=
  (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), abs_nonneg (z 3),
      sq_abs (z 0), sq_abs (z 1), sq_abs (z 2), sq_abs (z 3)]

private lemma integrableOn_Icc_of_nonneg_le {f : ℝ → ℝ} {T C : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ f s ∧ f s ≤ C) : IntegrableOn f (Icc 0 T) :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := C)).mono' hf
    (by filter_upwards [hb] with s hs; rw [Real.norm_of_nonneg hs.1]; exact hs.2)

private lemma coord12_integrableOn {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hx : ContinuousOn x (Icc 0 T)) : IntegrableOn (fun s ↦ x s 1 + x s 2) (Icc 0 T) :=
  (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hx).add
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx)).integrableOn_Icc

private lemma aesm_fin_pi {n : ℕ} {μ : Measure ℝ} {f : ℝ → Fin n → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (fun s ↦ f s i) μ) : AEStronglyMeasurable f μ := by
  rw [show f = fun s ↦ ∑ i, f s i • Pi.single i (1 : ℝ) by ext s k; simp [Pi.single_apply]]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hf i).smul aestronglyMeasurable_const

private lemma aesm_toLp_shift {n : ℕ} (τ T : ℝ) {f : ℝ → Fin n → ℝ}
    (hf : ∀ i, Measurable (fun t ↦ f t i)) : AEStronglyMeasurable
    (fun s ↦ WithLp.toLp 2 (f (s + τ))) (volume.restrict (Icc (-τ) T)) :=
  (((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_stronglyMeasurable
    (measurable_pi_iff.mpr hf).stronglyMeasurable).comp_measurable
      (measurable_id.add_const τ)).aestronglyMeasurable

private lemma qmp_sub_Icc {τ : ℝ} (hτ : 0 ≤ τ) (T : ℝ) : QuasiMeasurePreserving
    (fun t : ℝ ↦ t - τ) (volume.restrict (Icc 0 T)) (volume.restrict (Icc (-τ) T)) := by
  have hm : Measurable (fun t : ℝ ↦ t - τ) := measurable_id.sub_const τ
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA hzero ↦ ?_⟩
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA] at *
  exact measure_mono_null (t := (fun s : ℝ ↦ s + (-τ)) ⁻¹' (A ∩ Icc (-τ) T))
    (fun s (hs : s ∈ (fun s ↦ s - τ) ⁻¹' A ∩ Icc 0 T) ↦ ⟨by simpa [sub_eq_add_neg] using hs.1,
      ⟨by linarith [hs.2.1], by linarith [hs.2.2, hτ]⟩⟩)
    (((measurePreserving_add_right (volume : Measure ℝ) (-τ)).measure_preimage
      (hA.inter measurableSet_Icc).nullMeasurableSet).trans hzero)

private lemma ctrlToAffine_steroid_meas {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)}
    {D₃_max : EuclideanSpace ℝ (Fin 2)} {C_max τ T : ℝ} (hτ : 0 ≤ τ)
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ}
    (hD : IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C) :
    AEStronglyMeasurable (fun s ↦ ctrlToAffine (D₁ (s - τ)) (D₂ (s - τ)) (D₃ (s - τ)) (C s))
      (volume.restrict (Icc 0 T)) := by
  rcases isAdmissibleSteroidMDTControl_iff.mp hD with ⟨h1, h2, h3, h4, _, _⟩
  have hq := qmp_sub_Icc hτ T
  have c3 (f : ℝ → EuclideanSpace ℝ (Fin 3)) (hf : AEStronglyMeasurable f _) (i : Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp_aestronglyMeasurable
      (hf.comp_quasiMeasurePreserving hq)
  have c2 (j : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2)
    j).continuous.comp_aestronglyMeasurable (h3.comp_quasiMeasurePreserving hq)
  refine aesm_fin_pi fun k ↦ ?_; fin_cases k <;> dsimp only [ctrlToAffine] <;>
    [exact c3 D₁ h1 0; exact c3 D₁ h1 1; exact (c3 D₁ h1 2).pow 2; exact c3 D₂ h2 0;
     exact c3 D₂ h2 1; exact (c3 D₂ h2 2).pow 2; exact c2 0; exact c2 1; exact h4]

private lemma ctrlToAffine_steroid_mem_box {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)}
    {D₃_max : EuclideanSpace ℝ (Fin 2)} {C_max τ T : ℝ} (hτ : 0 ≤ τ)
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ}
    (hD : IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C)
    {s : ℝ} (hs : s ∈ Icc 0 T) (k : Fin 9) :
    ctrlToAffine (D₁ (s - τ)) (D₂ (s - τ)) (D₃ (s - τ)) (C s) k ∈
      Icc 0 (ctrlToAffine D₁_max D₂_max D₃_max C_max k) := by
  rcases isAdmissibleSteroidMDTControl_iff.mp hD with ⟨_, _, _, _, h5, h6⟩
  have hm := h5 (s - τ) ⟨by linarith [hs.1], by linarith [hs.2, hτ]⟩
  fin_cases k <;> dsimp only [ctrlToAffine] <;>
    [exact hm.1 0; exact hm.1 1; exact ⟨sq_nonneg _, pow_le_pow_left₀ (hm.1 2).1 (hm.1 2).2 2⟩;
     exact hm.2.1 0; exact hm.2.1 1;
     exact ⟨sq_nonneg _, pow_le_pow_left₀ (hm.2.1 2).1 (hm.2.1 2).2 2⟩;
     exact hm.2.2 0; exact hm.2.2 1; exact h6 s hs]

private lemma augField_integrableOn (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) {T : ℝ}
    {U : Set (Fin 10 → ℝ)} (hU : IsCompact U) {y : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hy : ContinuousOn y (Icc 0 T)) {w : ℝ → Fin 10 → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict (Icc 0 T)))
    (hw_mem : ∀ᵐ s ∂volume.restrict (Icc 0 T), w s ∈ U) :
    IntegrableOn (fun s ↦ augField0 ω β γ μ₁ δ α μ₂ d (y s) +
      ∑ k : Fin 10, w s k • augFieldK k (y s)) (Icc 0 T) := by
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have hball := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) (max Ry 0)
  obtain ⟨M0, hM0⟩ := hball.exists_bound_of_continuousOn
    (continuous_augField0 ω β γ μ₁ δ α μ₂ d).continuousOn
  choose MK hMK using fun k : Fin 10 ↦
    hball.exists_bound_of_continuousOn (continuous_augFieldK k).continuousOn
  obtain ⟨CU, hCU⟩ := hU.isBounded.subset_closedBall (0 : Fin 10 → ℝ)
  have hy_m := hy.aestronglyMeasurable (μ := volume) measurableSet_Icc
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
    (C := max M0 0 + ∑ k : Fin 10, max CU 0 * max (MK k) 0)).mono'
    (((continuous_augField0 ω β γ μ₁ δ α μ₂ d).comp_aestronglyMeasurable hy_m).add
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ((continuous_apply
        k).comp_aestronglyMeasurable hw_m).smul
        ((continuous_augFieldK k).comp_aestronglyMeasurable hy_m))) ?_
  filter_upwards [hw_mem, ae_restrict_mem measurableSet_Icc] with s hws hs
  have hys : y s ∈ Metric.closedBall 0 (max Ry 0) :=
    Metric.mem_closedBall.mpr ((dist_zero_right (y s)).symm ▸ (hRy s hs).trans (le_max_left _ _))
  refine (norm_add_le _ _).trans (add_le_add ((hM0 _ hys).trans (le_max_left _ _))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((norm_le_pi_norm (w s) k).trans ((dist_zero_right (w s) ▸
    Metric.mem_closedBall.mp (hCU hws)).trans (le_max_left _ _)))
    ((hMK k _ hys).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

private lemma steroidZeroAdmissible {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)}
    {D₃_max : EuclideanSpace ℝ (Fin 2)} {C_max τ T : ℝ} (hD₁ : ∀ i, 0 ≤ D₁_max i)
    (hD₂ : ∀ i, 0 ≤ D₂_max i) (hD₃ : ∀ j, 0 ≤ D₃_max j) (hC : 0 ≤ C_max) :
    IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T 0 0 0 0 :=
  isAdmissibleSteroidMDTControl_iff.mpr ⟨aestronglyMeasurable_zero, aestronglyMeasurable_zero,
    aestronglyMeasurable_zero, aestronglyMeasurable_zero, fun _ _ ↦ ⟨fun i ↦ ⟨le_rfl, hD₁ i⟩,
    fun i ↦ ⟨le_rfl, hD₂ i⟩, fun j ↦ ⟨le_rfl, hD₃ j⟩⟩, fun _ _ ↦ ⟨le_rfl, hC⟩⟩

private lemma exists_optimal_genSteroid (isCubic : Bool)
    {ω β γ μ₁ δ α μ₂ P Q R W_C C_max τ T : ℝ} {d : Fin 7 → ℝ}
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hWC : 0 ≤ W_C)
    (hτ : 0 ≤ τ) (hT : 0 < T) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α) (hD₁ : ∀ i, 0 ≤ D₁_max i) (hD₂ : ∀ i, 0 ≤ D₂_max i)
    (hD₃ : ∀ j, 0 ≤ D₃_max j) (hC : 0 ≤ C_max) :
    ∃ D₁Star D₂Star D₃Star CStar xStar,
      IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁Star D₂Star D₃Star CStar ∧
      IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁Star D₂Star D₃Star CStar xStar ∧
      ∀ D₁ D₂ D₃ C x, IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C →
        IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁ D₂ D₃ C x →
        (∫ t in (0 : ℝ)..T, genLagrangian isCubic P Q R W_C (xStar t)
          (D₁Star (t - τ)) (D₂Star (t - τ)) (D₃Star (t - τ)) (CStar t)) ≤
        (∫ t in (0 : ℝ)..T, genLagrangian isCubic P Q R W_C (x t)
          (D₁ (t - τ)) (D₂ (t - τ)) (D₃ (t - τ)) (C t)) := by
  let M := ctrlToAffine D₁_max D₂_max D₃_max C_max
  have hM (k : Fin 9) : 0 ≤ M k := by fin_cases k <;> simp [M, ctrlToAffine, hD₁, hD₂, hD₃, hC]
  let Φ := runningCostPhi isCubic P Q R W_C; let U := epiSet isCubic P Q R W_C M
  have hΦc := continuous_runningCostPhi isCubic P Q R W_C
  have toII {E : Type} [NormedAddCommGroup E] {f : ℝ → E} {b : ℝ} (hb : 0 ≤ b)
      (hf : IntegrableOn f (Icc 0 b)) : IntervalIntegrable f volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr hf
  let genCost (x D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2))
      (C : ℝ → ℝ) := ∫ t in (0 : ℝ)..T,
    genLagrangian isCubic P Q R W_C (x t) (D₁ (t - τ)) (D₂ (t - τ)) (D₃ (t - τ)) (C t)
  let Adm D₁ D₂ D₃ C x := IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C
    ∧ IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁ D₂ D₃ C x
  let Costs : Set ℝ := {J | ∃ D₁ D₂ D₃ C x, Adm D₁ D₂ D₃ C x ∧ J = genCost x D₁ D₂ D₃ C}
  have hctrl0 := steroidZeroAdmissible (C_max := C_max) (τ := τ) (T := T) hD₁ hD₂ hD₃ hC
  obtain ⟨x_init, hx_init, _⟩ := existsUnique_steroidStateSolution hω hβ hγ hμ₁ hδ hα hμ₂ hd
    hτ hT.le hx₀ hburst hctrl0
  have hCosts_ne : Costs.Nonempty := ⟨_, 0, 0, 0, 0, x_init, ⟨hctrl0, hx_init⟩, rfl⟩
  have hCosts_bdd : BddBelow Costs := ⟨0, by
    rintro _ ⟨D₁, D₂, D₃, C, x, ⟨hD, hx⟩, rfl⟩
    refine intervalIntegral.integral_nonneg hT.le fun s hs ↦ ?_
    have h5 := (isAdmissibleSteroidMDTControl_iff.mp hD).2.2.2.2.1 (s - τ)
      ⟨by linarith [hs.1], by linarith [hs.2, hτ]⟩
    exact genLagrangian_nonneg hP hQ hR hWC (steroidStateSolution_mem_nonnegOrthant hω hβ hτ hT.le
      hx₀ hburst hD hx s hs) (fun i ↦ (h5.1 i).1) (fun i ↦ (h5.2.1 i).1)⟩
  set J_inf := sInf Costs
  choose D₁_seq D₂_seq D₃_seq C_seq x_seq hadm_seq hcost_lt using fun j : ℕ ↦
    let ⟨_, ⟨D₁, D₂, D₃, C, x, hadm, rfl⟩, hJlt⟩ := exists_lt_of_csInf_lt hCosts_ne
      (lt_add_of_pos_right J_inf (div_pos one_pos (Nat.cast_add_one_pos j)))
    (⟨D₁, D₂, D₃, C, x, hadm, hJlt⟩ : ∃ D₁ D₂ D₃ C x, Adm D₁ D₂ D₃ C x ∧
      genCost x D₁ D₂ D₃ C < J_inf + 1 / ((j : ℝ) + 1))
  let u_seq (j : ℕ) (s : ℝ) :=
    ctrlToAffine (D₁_seq j (s - τ)) (D₂_seq j (s - τ)) (D₃_seq j (s - τ)) (C_seq j s)
  let w_seq (j : ℕ) (s : ℝ) := Fin.snoc (α := fun _ ↦ ℝ) (u_seq j s) (Φ (u_seq j s))
  let y_seq (j : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![x_seq j t 0,
    x_seq j t 1, x_seq j t 2, ∫ s in (0 : ℝ)..t, (x_seq j s 1 + x_seq j s 2 + Φ (u_seq j s))]
  have hw_meas (j : ℕ) : AEStronglyMeasurable (w_seq j) (volume.restrict (Icc 0 T)) :=
    have hu := ctrlToAffine_steroid_meas hτ (hadm_seq j).1
    aesm_fin_pi fun k ↦ by cases k using Fin.lastCases with
      | last => simpa only [w_seq, Fin.snoc_last] using hΦc.comp_aestronglyMeasurable hu
      | cast m => simpa only [w_seq, Fin.snoc_castSucc] using
          (continuous_apply m).comp_aestronglyMeasurable hu
  have hw_mem (j : ℕ) : ∀ᵐ s ∂volume.restrict (Icc 0 T), w_seq j s ∈ U := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hbox := ctrlToAffine_steroid_mem_box hτ (hadm_seq j).1 hs
    have hu : uOfEpi (w_seq j s) = u_seq j s := by ext k; simp [uOfEpi, w_seq]
    have h9 : w_seq j s 9 = Φ (u_seq j s) := Fin.snoc_last _ _
    exact ⟨fun k ↦ by simpa [hu] using hbox k, by rw [hu, h9],
      by rw [h9]; exact (runningCostPhi_nonneg_le hP hQ hR hWC hbox).2⟩
  set R_box := mdtStateBoxBound ω α (D₃_max 0) C_max T x₀
  have hx_box (j : ℕ) : ∀ t ∈ Icc 0 T, x_seq j t ∈ ODE.boxCube (Fin 3) 0 R_box :=
    steroidStateSolution_uniform_bound hω hβ hγ hμ₁ hδ hα hμ₂ hd hτ hT.le hx₀ hburst
      (hadm_seq j).1 (hadm_seq j).2
  have hx_cont (j : ℕ) : ContinuousOn (x_seq j) (Icc 0 T) :=
    uIcc_of_le hT.le ▸ (isSteroidStateSolution_iff.mp (hadm_seq j).2).1.continuousOn'
  have hx_cost_int (j : ℕ) :
      IntegrableOn (fun s ↦ x_seq j s 1 + x_seq j s 2 + Φ (u_seq j s)) (Icc 0 T) :=
    (coord12_integrableOn (hx_cont j)).add <| integrableOn_Icc_of_nonneg_le
      (hΦc.comp_aestronglyMeasurable (ctrlToAffine_steroid_meas hτ (hadm_seq j).1))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact runningCostPhi_nonneg_le hP hQ hR hWC
            (ctrlToAffine_steroid_mem_box hτ (hadm_seq j).1 hs))
  have hy_bdd : ∃ R_E, ∀ j, ∀ t ∈ Icc 0 T, ‖y_seq j t‖ ≤ R_E := by
    set C3 := 2 * max R_box 0 + max (Φ M) 0
    refine ⟨3 * max R_box 0 + T * C3, fun j t ht ↦ (norm_le_sum_abs_fin4 _).trans ?_⟩
    rw [Fin.sum_univ_four]; have hb := hx_box j t ht
    have h3 : |y_seq j t 3| ≤ T * C3 := (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
      ((intervalIntegral.integral_mono_on ht.1
        (IntervalIntegrable.abs
          (toII ht.1 ((hx_cost_int j).mono_set (Icc_subset_Icc_right ht.2))))
        (intervalIntegrable_const (c := C3)) fun s hs ↦ by
          have hsT := Icc_subset_Icc_right ht.2 hs; have hbs := hx_box j s hsT
          have hph := runningCostPhi_nonneg_le (isCubic := isCubic) hP hQ hR hWC
            (ctrlToAffine_steroid_mem_box hτ (hadm_seq j).1 hsT)
          dsimp only [Φ]; rw [abs_of_nonneg (by linarith [(hbs 1).1, (hbs 2).1, hph.1])]
          linarith [(hbs 1).2, (hbs 2).2, le_max_left R_box 0, hph.2,
            le_max_left (Φ M) 0]).trans (by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right ht.2 (by positivity)))
    change |x_seq j t 0| + |x_seq j t 1| + |x_seq j t 2| + |y_seq j t 3| ≤ _
    simp only [abs_of_nonneg (hb 0).1, abs_of_nonneg (hb 1).1, abs_of_nonneg (hb 2).1]
    linarith [(hb 0).2, (hb 1).2, (hb 2).2, le_max_left R_box 0]
  have hy_eq : ∀ j, ∀ t ∈ Icc 0 T, y_seq j t = y_seq j 0 + ∫ s in (0 : ℝ)..t,
      (augField0 ω β γ μ₁ δ α μ₂ d (y_seq j s) +
        ∑ k : Fin 10, w_seq j s k • augFieldK k (y_seq j s)) := fun j t ht ↦ by
    let G (s : ℝ) := augField0 ω β γ μ₁ δ α μ₂ d (y_seq j s) +
      ∑ k : Fin 10, w_seq j s k • augFieldK k (y_seq j s)
    have hproj (s : ℝ) : proj3L (y_seq j s) = x_seq j s := by ext i; fin_cases i <;> rfl
    have c3 (m : Fin 3) :=
      (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.comp_continuousOn (hx_cont j)
    have hy_cont : ContinuousOn (y_seq j) (Icc 0 T) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp_continuousOn <|
        continuousOn_pi.mpr fun i ↦ by
          fin_cases i
          · exact c3 0
          · exact c3 1
          · exact c3 2
          · exact uIcc_of_le hT.le ▸ intervalIntegral.continuousOn_primitive_interval'
              (toII hT.le (hx_cost_int j)) left_mem_uIcc
    have hii : IntervalIntegrable G volume 0 t := toII ht.1
      ((augField_integrableOn ω β γ μ₁ δ α μ₂ d (epiSet_isCompact hP hQ hR hWC) hy_cont
        (hw_meas j) (hw_mem j)).mono_set (Icc_subset_Icc_right ht.2))
    have hsol3 : proj3L (y_seq j 0 + ∫ s in (0 : ℝ)..t, G s) = x_seq j t := by
      rw [map_add, ← proj3L.intervalIntegral_comp_comm hii]
      have hy0 := (isSteroidStateSolution_iff.mp (hadm_seq j).2).2 0 (left_mem_Icc.mpr hT.le)
      rw [intervalIntegral.integral_same, add_zero] at hy0
      rw [show proj3L (y_seq j 0) = x₀ by rw [hproj, hy0],
        (isSteroidStateSolution_iff.mp (hadm_seq j).2).2 t ht]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simpa only [hproj s] using augField_proj3 (y := y_seq j s) (d₁ := D₁_seq j (s - τ))
        (d₂ := D₂_seq j (s - τ)) (d₃ := D₃_seq j (s - τ)) (c := C_seq j s) (w := w_seq j s)
        fun k ↦ Fin.snoc_castSucc _ _ k
    have hsol_c3 : (y_seq j 0 + ∫ s in (0 : ℝ)..t, G s) 3 = y_seq j t 3 := by
      let p3 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) (3 : Fin 4)
      change p3 (y_seq j 0 + ∫ s in (0 : ℝ)..t, G s) = y_seq j t 3
      rw [map_add, ← p3.intervalIntegral_comp_comm hii,
        show p3 (y_seq j 0) = 0 by simp [p3, y_seq, intervalIntegral.integral_same], zero_add]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        simp only [p3, PiLp.proj_apply]; dsimp only [G]
        rw [augField_coord3]; exact congr_arg _ (Fin.snoc_last _ _)
    have h012 (m : Fin 3) := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z m) hsol3
    ext i; fin_cases i <;> first | exact (h012 _).symm | exact hsol_c3.symm
  obtain ⟨φ, y_lim, w_lim, hφ_mono, hw_lim_meas, hw_lim_mem, hy_lim_ac, hy_unif, hy_lim_eq⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hT (epiSet_isCompact hP hQ hR hWC)
      (epiSet_convex hP hQ hR hWC) (continuous_augField0 ω β γ μ₁ δ α μ₂ d) continuous_augFieldK
      hw_meas hw_mem hy_bdd hy_eq
  let w_rep := hw_lim_meas.mk w_lim
  let u_clamp (t : ℝ) (k : Fin 9) : ℝ := min (max (w_rep t k.castSucc) 0) (M k)
  have hu_clamp_mem (t : ℝ) (k : Fin 9) : u_clamp t k ∈ Icc 0 (M k) :=
    ⟨le_min (le_max_right _ _) (hM k), min_le_right _ _⟩
  have hu_clamp_meas (k : Fin 9) : Measurable (fun t ↦ u_clamp t k) :=
    ((continuous_id.max continuous_const).min continuous_const).measurable.comp
      ((continuous_apply k.castSucc).measurable.comp hw_lim_meas.stronglyMeasurable_mk.measurable)
  let d₁Star (t : ℝ) := WithLp.toLp 2 ![u_clamp t 0, u_clamp t 1, Real.sqrt (u_clamp t 2)]
  let d₂Star (t : ℝ) := WithLp.toLp 2 ![u_clamp t 3, u_clamp t 4, Real.sqrt (u_clamp t 5)]
  let d₃Star (t : ℝ) := WithLp.toLp 2 ![u_clamp t 6, u_clamp t 7]
  let CStar (t : ℝ) := u_clamp t 8
  let D₁Star (s : ℝ) := d₁Star (s + τ); let D₂Star (s : ℝ) := d₂Star (s + τ)
  let D₃Star (s : ℝ) := d₃Star (s + τ)
  have hm3 (a b c : Fin 9) : AEStronglyMeasurable (fun s ↦ WithLp.toLp 2
      ![u_clamp (s + τ) a, u_clamp (s + τ) b, Real.sqrt (u_clamp (s + τ) c)])
      (volume.restrict (Icc (-τ) T)) :=
    aesm_toLp_shift τ T (f := fun t ↦ ![u_clamp t a, u_clamp t b, Real.sqrt (u_clamp t c)])
      fun i ↦ by fin_cases i <;>
        [exact hu_clamp_meas a; exact hu_clamp_meas b; exact (hu_clamp_meas c).sqrt]
  have hsq_mem {x Mv : ℝ} (hMv : 0 ≤ Mv) (hx : x ∈ Icc 0 (Mv ^ 2)) : Real.sqrt x ∈ Icc 0 Mv :=
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hx.2).trans_eq (Real.sqrt_sq hMv)⟩
  have hctrlStar : IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T
      D₁Star D₂Star D₃Star CStar := isAdmissibleSteroidMDTControl_iff.mpr
    ⟨hm3 0 1 2, hm3 3 4 5, aesm_toLp_shift τ T (f := fun t ↦ ![u_clamp t 6, u_clamp t 7])
      (fun j ↦ by fin_cases j <;> [exact hu_clamp_meas 6; exact hu_clamp_meas 7]),
     (hu_clamp_meas 8).stronglyMeasurable.aestronglyMeasurable, fun s _ ↦
      ⟨fun i ↦ by fin_cases i <;> [exact hu_clamp_mem (s + τ) 0; exact hu_clamp_mem (s + τ) 1;
         exact hsq_mem (hD₁ 2) (hu_clamp_mem (s + τ) 2)],
       fun i ↦ by fin_cases i <;> [exact hu_clamp_mem (s + τ) 3; exact hu_clamp_mem (s + τ) 4;
         exact hsq_mem (hD₂ 2) (hu_clamp_mem (s + τ) 5)],
       fun j ↦ by fin_cases j <;> [exact hu_clamp_mem (s + τ) 6; exact hu_clamp_mem (s + τ) 7]⟩,
     fun t _ ↦ hu_clamp_mem t 8⟩
  have hu_clamp_ctrl (t : ℝ) :
      ctrlToAffine (D₁Star (t - τ)) (D₂Star (t - τ)) (D₃Star (t - τ)) (CStar t) = u_clamp t := by
    ext k; simp only [D₁Star, D₂Star, D₃Star, sub_add_cancel]
    fin_cases k <;> simp [ctrlToAffine, d₁Star, d₂Star, d₃Star, CStar,
      Real.sq_sqrt (hu_clamp_mem t 2).1, Real.sq_sqrt (hu_clamp_mem t 5).1]
  have hw_clamp_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      u_clamp s = uOfEpi (w_lim s) ∧ Φ (u_clamp s) ≤ w_lim s 9 := by
    filter_upwards [hw_lim_mem, hw_lim_meas.ae_eq_mk] with s hws heq
    have huc : u_clamp s = uOfEpi (w_lim s) := by
      ext k; have hk := hws.1 k; dsimp only [u_clamp, uOfEpi, w_rep] at hk ⊢
      rw [← congr_fun heq k.castSucc, max_eq_left hk.1, min_eq_left hk.2]
    exact ⟨huc, huc ▸ hws.2.1⟩
  let xStar (t : ℝ) : EuclideanSpace ℝ (Fin 3) := proj3L (y_lim t)
  have hxStar_ac : AbsolutelyContinuousOnInterval xStar 0 T :=
    proj3L.lipschitzWith.comp_absolutelyContinuousOnInterval hy_lim_ac
  have hy_lim0 : y_lim 0 = WithLp.toLp 2 ![x₀ 0, x₀ 1, x₀ 2, 0] :=
    tendsto_nhds_unique (hy_unif.tendsto_at (left_mem_Icc.mpr hT.le)) <|
      tendsto_const_nhds.congr fun r ↦ Eq.symm <| by
        have hx0 := (isSteroidStateSolution_iff.mp (hadm_seq (φ r)).2).2 0
          (left_mem_Icc.mpr hT.le)
        rw [intervalIntegral.integral_same, add_zero] at hx0
        ext i; fin_cases i <;> simp [y_seq, hx0]
  let G_lim (s : ℝ) := augField0 ω β γ μ₁ δ α μ₂ d (y_lim s) +
    ∑ k : Fin 10, w_lim s k • augFieldK k (y_lim s)
  have hG_lim_int := augField_integrableOn ω β γ μ₁ δ α μ₂ d (epiSet_isCompact hP hQ hR hWC)
    (uIcc_of_le hT.le ▸ hy_lim_ac.continuousOn') hw_lim_meas hw_lim_mem
  have hxStar_sol : IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T
      D₁Star D₂Star D₃Star CStar xStar := by
    refine isSteroidStateSolution_iff.mpr ⟨hxStar_ac, fun t ht ↦ ?_⟩
    have hxStar_0 : proj3L (y_lim 0) = x₀ := by rw [hy_lim0]; ext i; fin_cases i <;> rfl
    have hproj := congr_arg proj3L (hy_lim_eq t ht)
    rw [map_add, ← proj3L.intervalIntegral_comp_comm
      (toII ht.1 (hG_lim_int.mono_set (Icc_subset_Icc_right ht.2))), hxStar_0] at hproj
    refine hproj.trans (congr_arg (x₀ + ·) (intervalIntegral.integral_congr_ae ?_))
    have hcongr : ∀ᵐ s ∂volume.restrict (Ioc 0 t), proj3L (G_lim s) = steroidControlledField ω β γ
        μ₁ δ α μ₂ d (D₁Star (s - τ)) (D₂Star (s - τ)) (D₃Star (s - τ)) (CStar s) (xStar s) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hw_clamp_ae] with s hs
      exact augField_proj3 fun k ↦ by rw [hu_clamp_ctrl, hs.1]; rfl
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hcongr] with s hs hst
    exact hs (uIoc_of_le ht.1 ▸ hst)
  have hy_lim_T3 : y_lim T 3 = J_inf := by
    have hy_eq_cost (j : ℕ) : y_seq j T 3 = genCost (x_seq j) (D₁_seq j) (D₂_seq j) (D₃_seq j)
        (C_seq j) := intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hT.le] at hs
      have h5 := (isAdmissibleSteroidMDTControl_iff.mp (hadm_seq j).1).2.2.2.2.1 (s - τ)
        ⟨by linarith [hs.1], by linarith [hs.2, hτ]⟩
      exact runningCostPhi_ctrlToAffine (h5.1 2).1 (h5.2.1 2).1
    have htop : Tendsto (fun j : ℕ ↦ J_inf + 1 / ((j : ℝ) + 1)) atTop (𝓝 J_inf) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := J_inf)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq : Tendsto (fun j ↦ y_seq j T 3) atTop (𝓝 J_inf) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
        (fun j ↦ (hy_eq_cost j).symm ▸ csInf_le hCosts_bdd ⟨_, _, _, _, _, hadm_seq j, rfl⟩)
        (fun j ↦ (hy_eq_cost j).symm ▸ (hcost_lt j).le)
    exact tendsto_nhds_unique (((EuclideanSpace.proj (3 : Fin 4)).continuous.tendsto _).comp
      (hy_unif.tendsto_at ⟨hT.le, le_rfl⟩)) (hseq.comp hφ_mono.tendsto_atTop)
  have hcost_star : genCost xStar D₁Star D₂Star D₃Star CStar ≤ J_inf := by
    let p3 := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
    have hcoord3 : y_lim T 3 = ∫ s in (0 : ℝ)..T, p3 (G_lim s) := by
      have h0 : p3 (y_lim 0) = 0 := by rw [hy_lim0]; rfl
      have hproj := congr_arg p3 (hy_lim_eq T ⟨hT.le, le_rfl⟩)
      rwa [map_add, ← p3.intervalIntegral_comp_comm (toII hT.le hG_lim_int), h0, zero_add] at
        hproj
    have hint_eq : genCost xStar D₁Star D₂Star D₃Star CStar =
        ∫ s in (0 : ℝ)..T, (xStar s 1 + xStar s 2 + Φ (u_clamp s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [genCost]
        rw [← runningCostPhi_ctrlToAffine (d₁ := D₁Star (s - τ)) (d₂ := D₂Star (s - τ))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hu_clamp_ctrl s]
    have hi_lhs : IntervalIntegrable (fun s ↦ xStar s 1 + xStar s 2 + Φ (u_clamp s)) volume 0 T :=
      toII hT.le <| (coord12_integrableOn (uIcc_of_le hT.le ▸ hxStar_ac.continuousOn')).add <|
        integrableOn_Icc_of_nonneg_le ((hΦc.measurable.comp
          (measurable_pi_iff.mpr hu_clamp_meas)).stronglyMeasurable.aestronglyMeasurable)
          (Eventually.of_forall fun s ↦ runningCostPhi_nonneg_le hP hQ hR hWC (hu_clamp_mem s))
    have hi_rhs : IntervalIntegrable (fun s ↦ p3 (G_lim s)) volume 0 T :=
      toII hT.le (p3.integrable_comp hG_lim_int)
    have hmono := intervalIntegral.integral_mono_ae_restrict hT.le hi_lhs hi_rhs
      (by filter_upwards [hw_clamp_ae] with s hs
          change y_lim s 1 + y_lim s 2 + Φ (u_clamp s) ≤ G_lim s 3
          dsimp only [G_lim]; rw [augField_coord3]; linarith [hs.2])
    rwa [← hint_eq, ← hcoord3, hy_lim_T3] at hmono
  exact ⟨D₁Star, D₂Star, D₃Star, CStar, xStar, hctrlStar, hxStar_sol, fun D₁ D₂ D₃ C x hD hx ↦
    hcost_star.trans (csInf_le hCosts_bdd ⟨D₁, D₂, D₃, C, x, ⟨hD, hx⟩, rfl⟩)⟩

private lemma exists_optimal_mdt_gen (isCubic : Bool)
    {ω β γ μ₁ δ α μ₂ P Q R T : ℝ} {d : Fin 7 → ℝ}
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hD₁ : ∀ i, 0 ≤ D₁_max i) (hD₂ : ∀ i, 0 ≤ D₂_max i) (hD₃ : ∀ j, 0 ≤ D₃_max j) :
    ∃ D₁Star D₂Star D₃Star xStar,
      IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁Star D₂Star D₃Star ∧
      IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁Star D₂Star D₃Star xStar ∧
      ∀ D₁ D₂ D₃ x, IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃ →
        IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁ D₂ D₃ x →
        (∫ t in (0 : ℝ)..T, genLagrangian isCubic P Q R 0 (xStar t) (D₁Star t) (D₂Star t)
          (D₃Star t) 0) ≤
        (∫ t in (0 : ℝ)..T, genLagrangian isCubic P Q R 0 (x t) (D₁ t) (D₂ t) (D₃ t) 0) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have hctrl0 : IsAdmissibleMDTControl D₁_max D₂_max D₃_max 0 0 0 0 :=
      isAdmissibleMDTControl_iff.mpr ⟨aestronglyMeasurable_zero, aestronglyMeasurable_zero,
        aestronglyMeasurable_zero, fun _ _ ↦ ⟨fun i ↦ ⟨le_rfl, hD₁ i⟩, fun i ↦ ⟨le_rfl, hD₂ i⟩,
          fun j ↦ ⟨le_rfl, hD₃ j⟩⟩⟩
    obtain ⟨x0, hx0, _⟩ := existsUnique_mdtStateSolution hω hβ hγ hμ₁ hδ hα hμ₂ hd le_rfl hx₀
      hburst hctrl0
    exact ⟨0, 0, 0, x0, hctrl0, hx0, fun _ _ _ _ _ _ ↦ by simp⟩
  obtain ⟨D₁Star, D₂Star, D₃Star, CStar, xStar, hctrlS, hxS, hminS⟩ :=
    exists_optimal_genSteroid isCubic hω hβ hγ hμ₁ hδ hα hμ₂ hd hP hQ hR le_rfl le_rfl hTpos
      hx₀ hburst hD₁ hD₂ hD₃ le_rfl
  rcases isAdmissibleSteroidMDTControl_iff.mp hctrlS with ⟨h1, h2, h3, _, h5, h6⟩
  simp only [neg_zero] at h1 h2 h3 h5
  refine ⟨D₁Star, D₂Star, D₃Star, xStar, isAdmissibleMDTControl_iff.mpr ⟨h1, h2, h3, h5⟩, ?_, ?_⟩
  · rcases isSteroidStateSolution_iff.mp hxS with ⟨hac, heq⟩
    refine isMDTStateSolution_iff.mpr ⟨hac, fun t ht ↦ ?_⟩
    rw [heq t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hc0 := le_antisymm (h6 s (Icc_subset_Icc_right ht.2 hs)).2
      (h6 s (Icc_subset_Icc_right ht.2 hs)).1
    rw [sub_zero, hc0]; ext i; fin_cases i <;> simp
  · intro D₁ D₂ D₃ x hD hx
    rcases isAdmissibleMDTControl_iff.mp hD with ⟨ha, hb, hc, hd_box⟩
    have hD' : IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max 0 0 T D₁ D₂ D₃ 0 := by
      refine isAdmissibleSteroidMDTControl_iff.mpr ?_; simp only [neg_zero]
      exact ⟨ha, hb, hc, aestronglyMeasurable_zero, hd_box, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
    have hx' : IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ 0 T D₁ D₂ D₃ 0 x := by
      rcases isMDTStateSolution_iff.mp hx with ⟨hac, heq⟩
      refine isSteroidStateSolution_iff.mpr ⟨hac, fun t ht ↦ ?_⟩
      rw [heq t ht]; congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [sub_zero]; ext i; fin_cases i <;> simp
    simpa only [sub_zero, genLagrangian, zero_mul, add_zero] using hminS D₁ D₂ D₃ 0 x hD' hx'

/-- Existence of an optimal 8-tuple MDT control minimizing `mdtCost` on `[0, T]`. -/
theorem exists_optimal_mdtControl {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} {P Q R : ℝ}
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hD₁ : ∀ i, 0 ≤ D₁_max i) (hD₂ : ∀ i, 0 ≤ D₂_max i) (hD₃ : ∀ j, 0 ≤ D₃_max j) :
    ∃ (D₁Star D₂Star : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃Star : ℝ → EuclideanSpace ℝ (Fin 2))
      (xStar : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁Star D₂Star D₃Star ∧
      IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁Star D₂Star D₃Star xStar ∧
      ∀ D₁ D₂ D₃ x, IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃ →
        IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁ D₂ D₃ x →
        mdtCost P Q R T xStar D₁Star D₂Star D₃Star ≤ mdtCost P Q R T x D₁ D₂ D₃ := by
  obtain ⟨D₁Star, D₂Star, D₃Star, xStar, hctrl, hsol, hmin⟩ :=
    exists_optimal_mdt_gen false hω hβ hγ hμ₁ hδ hα hμ₂ hd hP hQ hR hT hx₀ hburst hD₁ hD₂ hD₃
  exact ⟨D₁Star, D₂Star, D₃Star, xStar, hctrl, hsol, fun D₁ D₂ D₃ x hD hx ↦ by
    simpa only [mdtCost_def, mdtLagrangian_def, genLagrangian, cond, eucl3_norm_sq, zero_mul,
      add_zero] using hmin D₁ D₂ D₃ x hD hx⟩

/-- Existence of an optimal 8-tuple MDT control minimizing `mdtCubicCost` on `[0, T]`. -/
theorem exists_optimal_mdtCubicControl {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} {P Q R : ℝ}
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hD₁ : ∀ i, 0 ≤ D₁_max i) (hD₂ : ∀ i, 0 ≤ D₂_max i) (hD₃ : ∀ j, 0 ≤ D₃_max j) :
    ∃ (D₁Star D₂Star : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃Star : ℝ → EuclideanSpace ℝ (Fin 2))
      (xStar : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁Star D₂Star D₃Star ∧
      IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁Star D₂Star D₃Star xStar ∧
      ∀ D₁ D₂ D₃ x, IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃ →
        IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁ D₂ D₃ x →
        mdtCubicCost P Q R T xStar D₁Star D₂Star D₃Star ≤ mdtCubicCost P Q R T x D₁ D₂ D₃ := by
  obtain ⟨D₁Star, D₂Star, D₃Star, xStar, hctrl, hsol, hmin⟩ :=
    exists_optimal_mdt_gen true hω hβ hγ hμ₁ hδ hα hμ₂ hd hP hQ hR hT hx₀ hburst hD₁ hD₂ hD₃
  exact ⟨D₁Star, D₂Star, D₃Star, xStar, hctrl, hsol, fun D₁ D₂ D₃ x hD hx ↦ by
    simpa only [mdtCubicCost_def, mdtCubicLagrangian_def, genLagrangian, cond, zero_mul,
      add_zero] using hmin D₁ D₂ D₃ x hD hx⟩

/-- Existence of an optimal delayed MDT plus corticosteroid control minimizing `steroidCost`. -/
theorem exists_optimal_steroidMDTControl {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {P Q R W_C : ℝ} {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)}
    {D₃_max : EuclideanSpace ℝ (Fin 2)} {C_max τ T : ℝ}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hWC : 0 ≤ W_C)
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α) (hD₁ : ∀ i, 0 ≤ D₁_max i) (hD₂ : ∀ i, 0 ≤ D₂_max i)
    (hD₃ : ∀ j, 0 ≤ D₃_max j) (hC : 0 ≤ C_max) :
    ∃ (D₁Star D₂Star : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃Star : ℝ → EuclideanSpace ℝ (Fin 2))
      (CStar : ℝ → ℝ) (xStar : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁Star D₂Star D₃Star CStar ∧
      IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁Star D₂Star D₃Star CStar xStar ∧
      ∀ D₁ D₂ D₃ C x, IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C →
        IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁ D₂ D₃ C x →
        steroidCost P Q R W_C τ T xStar D₁Star D₂Star D₃Star CStar ≤
          steroidCost P Q R W_C τ T x D₁ D₂ D₃ C := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have hctrl0 := steroidZeroAdmissible (C_max := C_max) (τ := τ) (T := 0) hD₁ hD₂ hD₃ hC
    obtain ⟨x0, hx0, _⟩ := existsUnique_steroidStateSolution hω hβ hγ hμ₁ hδ hα hμ₂ hd hτ
      le_rfl hx₀ hburst hctrl0
    exact ⟨0, 0, 0, 0, x0, hctrl0, hx0, fun _ _ _ _ _ _ _ ↦ by simp [steroidCost_def]⟩
  obtain ⟨D₁Star, D₂Star, D₃Star, CStar, xStar, hctrl, hsol, hmin⟩ :=
    exists_optimal_genSteroid true hω hβ hγ hμ₁ hδ hα hμ₂ hd hP hQ hR hWC hτ hTpos hx₀ hburst
      hD₁ hD₂ hD₃ hC
  exact ⟨D₁Star, D₂Star, D₃Star, CStar, xStar, hctrl, hsol, fun D₁ D₂ D₃ C x hD hx ↦ by
    simpa only [steroidCost_def, steroidLagrangian_def, mdtCubicLagrangian_def, genLagrangian,
      cond] using hmin D₁ D₂ D₃ C x hD hx⟩

/-! ### Section 4: Boyarsky-proof analysis and errata counterexamples -/

/-- Counterexample falsifying the `F2` quotient and product inequalities for `f¹` and `g₁`:
there exist positive parameters, positive control bounds satisfying the burst-inhibition condition,
and a positive state `x` such that for EVERY real `η`, admissible controls violate both the
quotient and product `F2` bounds (`main.tex` L869–878). -/
theorem boyarsky_l869_g1_counterexample :
    ∃ (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (D₁_max D₂_max : EuclideanSpace ℝ (Fin 3))
      (D₃_max : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3)),
      0 < ω ∧ 0 < β ∧ 0 < γ ∧ 0 < μ₁ ∧ 0 < δ ∧ 0 < α ∧ 0 < μ₂ ∧ (∀ k, 0 < d k) ∧
      (∀ i, 0 < D₁_max i) ∧ (∀ i, 0 < D₂_max i) ∧ (∀ j, 0 < D₃_max j) ∧
      (D₂_max 2) ^ 2 + D₃_max 1 ≤ α ∧ x ∈ positiveOrthant ∧
      ∀ η : ℝ, ∃ (d₁₁ d₂₁ d₁₂ d₂₂ : EuclideanSpace ℝ (Fin 3))
        (d₃₁ d₃₂ : EuclideanSpace ℝ (Fin 2)),
        (∀ i, d₁₁ i ∈ Icc 0 (D₁_max i)) ∧ (∀ i, d₂₁ i ∈ Icc 0 (D₂_max i)) ∧
        (∀ j, d₃₁ j ∈ Icc 0 (D₃_max j)) ∧ (∀ i, d₁₂ i ∈ Icc 0 (D₁_max i)) ∧
        (∀ i, d₂₂ i ∈ Icc 0 (D₂_max i)) ∧ (∀ j, d₃₂ j ∈ Icc 0 (D₃_max j)) ∧
        let g₁ (u₁ : EuclideanSpace ℝ (Fin 3)) (u₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
          -u₁ 0 - u₁ 1 + u₃ 0
        let f₁ (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) (u₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
          mdtControlledField ω β γ μ₁ δ α μ₂ d u₁ u₂ u₃ x 0
        0 < g₁ d₁₁ d₃₁ - g₁ d₁₂ d₃₂ ∧
        η * x 0 < (f₁ d₁₁ d₂₁ d₃₁ - f₁ d₁₂ d₂₂ d₃₂) / (g₁ d₁₁ d₃₁ - g₁ d₁₂ d₃₂) ∧
        η * x 0 * (g₁ d₁₁ d₃₁ - g₁ d₁₂ d₃₂) < f₁ d₁₁ d₂₁ d₃₁ - f₁ d₁₂ d₂₂ d₃₂ := by
  let B3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ 1)
  let B2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  refine ⟨1, 1, 1, 1, 1, 2, 1, fun _ ↦ 1, B3, B3, B2, B3,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, fun i ↦ by fin_cases i <;> norm_num [B3],
    fun i ↦ by fin_cases i <;> norm_num [B3], fun j ↦ by fin_cases j <;> norm_num [B2],
    by norm_num [B3, B2],
    mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num [B3], fun η ↦ ?_⟩
  let M : ℝ := max η 0 + 2
  have hM : 1 < M := by dsimp [M]; linarith [le_max_right η 0]
  have hM_pos : 0 < M := by linarith
  have hη_lt : η < M := by dsimp [M]; linarith [le_max_left η 0]
  let ε : ℝ := 1 / M
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 := by dsimp [ε]; rw [div_le_one hM_pos]; linarith
  refine ⟨0, 0, WithLp.toLp 2 ![0, ε, 0], WithLp.toLp 2 ![1, 0, 0], 0, 0, ?_⟩
  simp only [mdtControlledField_apply_zero, PiLp.zero_apply, mem_Icc, B3, B2]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun j ↦ by fin_cases j <;> norm_num,
    fun i ↦ by fin_cases i <;> simp [hε_pos.le, hε_le],
    fun i ↦ by fin_cases i <;> norm_num, fun j ↦ by fin_cases j <;> norm_num, ?_, ?_, ?_⟩
  · simpa using hε_pos
  · have hnum : (1 - 1 * 1 * 1 - 1 * 1 - 1 * 1 - 0 * 1 - 0 * 1 + 0 * 1) -
        (1 - 1 * 1 * 1 - 1 * 1 - 1 * 1 - 0 * 1 - 1 * 1 + 0 * 1) = (1 : ℝ) := by norm_num
    have hden : (-0 - 0 + 0) - (-0 - ε + 0) = ε := by ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hnum, hden, mul_one, show (1 : ℝ) / ε = M by dsimp [ε]; field_simp]
    exact hη_lt
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hprod : η * ε < 1 := by
      dsimp [ε]; rw [mul_one_div, div_lt_one hM_pos]; exact hη_lt
    linarith

/-- On any nondegenerate control box with `D₁₁_max > 0` and `D₂₁_max > 0 ∨ D₁₂_max > 0`,
`g₁(D) = -D₁₁ - D₁₂ + D₃₁` takes strictly negative values and fails to be injective. -/
theorem boyarsky_l878_g1_not_injective_and_negative
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    (hD₁ : ∀ i, 0 ≤ D₁_max i) (hD₂ : ∀ i, 0 ≤ D₂_max i) (hD₃ : ∀ j, 0 ≤ D₃_max j)
    (hD11 : 0 < D₁_max 0) (hnondeg : 0 < D₂_max 0 ∨ 0 < D₁_max 1) :
    let inBox (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) : Prop :=
      (∀ i, d₁ i ∈ Icc 0 (D₁_max i)) ∧ (∀ i, d₂ i ∈ Icc 0 (D₂_max i)) ∧
      (∀ j, d₃ j ∈ Icc 0 (D₃_max j))
    let g₁ (d₁ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
      -d₁ 0 - d₁ 1 + d₃ 0
    (∃ d₁ d₂ d₃, inBox d₁ d₂ d₃ ∧ g₁ d₁ d₃ < 0) ∧
    (∃ d₁ d₂ d₃ d₁' d₂' d₃', inBox d₁ d₂ d₃ ∧ inBox d₁' d₂' d₃' ∧
      (d₁, d₂, d₃) ≠ (d₁', d₂', d₃') ∧ g₁ d₁ d₃ = g₁ d₁' d₃') := by
  intro inBox g₁
  let hz {n} (B : EuclideanSpace ℝ (Fin n)) (hB : ∀ i, 0 ≤ B i) (i) :
      (0 : EuclideanSpace ℝ (Fin n)) i ∈ Icc 0 (B i) := ⟨le_rfl, hB i⟩
  refine ⟨⟨WithLp.toLp 2 ![D₁_max 0, 0, 0], 0, 0,
    ⟨fun i ↦ by fin_cases i <;> simp [hD11.le, hD₁ 1, hD₁ 2], hz D₂_max hD₂, hz D₃_max hD₃⟩,
    by simp [g₁, hD11]⟩, ?_⟩
  rcases hnondeg with hD21 | hD12
  · let e20 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![D₂_max 0, 0, 0]
    refine ⟨0, 0, 0, 0, e20, 0, ⟨hz D₁_max hD₁, hz D₂_max hD₂, hz D₃_max hD₃⟩,
      ⟨hz D₁_max hD₁, fun i ↦ by fin_cases i <;> simp [e20, hD21.le, hD₂ 1, hD₂ 2],
        hz D₃_max hD₃⟩,
      fun h ↦ by have h0' := congr_arg (fun p ↦ p.2.1 0) h; simp [e20] at h0'; linarith,
      by simp [g₁]⟩
  · let a := min (D₁_max 0) (D₁_max 1); have ha : 0 < a := lt_min hD11 hD12
    have ha0 : a ≤ D₁_max 0 := min_le_left _ _
    have ha1 : a ≤ D₁_max 1 := min_le_right _ _
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, 0, 0]
    let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, a, 0]
    refine ⟨p₁, 0, 0, p₂, 0, 0, ⟨fun i ↦ by fin_cases i <;> simp [p₁, ha.le, ha0, hD₁ 1,
        hD₁ 2], hz D₂_max hD₂, hz D₃_max hD₃⟩,
      ⟨fun i ↦ by fin_cases i <;> simp [p₂, ha.le, ha1, hD₁ 0, hD₁ 2],
        hz D₂_max hD₂, hz D₃_max hD₃⟩,
      fun h ↦ by have h0' := congr_arg (fun p ↦ p.1 0) h; simp [p₁, p₂] at h0'; linarith,
      by simp [g₁, p₁, p₂]⟩

/-- Counterexample to the division and dropped-`D₁₃` numerator step for `f³` and `g₃`. -/
theorem boyarsky_l888_f3_dropped_D13_counterexample :
    ∃ (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (D₁_max D₂_max : EuclideanSpace ℝ (Fin 3))
      (D₃_max : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3))
      (d₁₁ d₂₁ d₁₂ d₂₂ : EuclideanSpace ℝ (Fin 3)) (d₃₁ d₃₂ : EuclideanSpace ℝ (Fin 2)),
      0 < ω ∧ 0 < β ∧ 0 < γ ∧ 0 < μ₁ ∧ 0 < δ ∧ 0 < α ∧ 0 < μ₂ ∧ (∀ k, 0 < d k) ∧
      (D₂_max 2) ^ 2 + D₃_max 1 ≤ α ∧ x ∈ positiveOrthant ∧
      (∀ i, d₁₁ i ∈ Icc 0 (D₁_max i)) ∧ (∀ i, d₂₁ i ∈ Icc 0 (D₂_max i)) ∧
      (∀ j, d₃₁ j ∈ Icc 0 (D₃_max j)) ∧ (∀ i, d₁₂ i ∈ Icc 0 (D₁_max i)) ∧
      (∀ i, d₂₂ i ∈ Icc 0 (D₂_max i)) ∧ (∀ j, d₃₂ j ∈ Icc 0 (D₃_max j)) ∧ d₁₂ 2 ≤ d₁₁ 2 ∧
      let g₃ (u₂ : EuclideanSpace ℝ (Fin 3)) (u₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
        -(u₂ 2) ^ 2 - u₃ 1
      let f₃ (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) (u₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
        mdtControlledField ω β γ μ₁ δ α μ₂ d u₁ u₂ u₃ x 2
      g₃ d₂₁ d₃₁ < g₃ d₂₂ d₃₂ ∧
      f₃ d₁₁ d₂₁ d₃₁ - f₃ d₁₂ d₂₂ d₃₂ < (g₃ d₂₁ d₃₁ - g₃ d₂₂ d₃₂) * x 1 ∧
      x 1 < (f₃ d₁₁ d₂₁ d₃₁ - f₃ d₁₂ d₂₂ d₃₂) / (g₃ d₂₁ d₃₁ - g₃ d₂₂ d₃₂) := by
  let B3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ 1)
  let B2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  refine ⟨1, 1, 1, 1, 1, 2, 1, fun _ ↦ 1, B3, B3, B2, B3,
    WithLp.toLp 2 ![0, 0, 1], 0, 0, 0, WithLp.toLp 2 ![0, 1], 0, ?_⟩
  simp only [mdtControlledField_apply_two, PiLp.zero_apply, mem_positiveOrthant_iff, mem_Icc,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, B3, B2]
  repeat' constructor <;> first | (norm_num; done) | (norm_num; ring_nf; norm_num)

/-- Counterexample falsifying the `C3` lower bound `C(t, x, D) ≥ min {I(0), B(0)}`. -/
theorem boyarsky_l904_c3_min_I0_B0_counterexample :
    ∃ (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (P Q R : ℝ)
      (x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)) (D₃_max : EuclideanSpace ℝ (Fin 2))
      (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2))
      (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < ω ∧ 0 < β ∧ 0 < γ ∧ 0 < μ₁ ∧ 0 < δ ∧ 0 < α ∧ 0 < μ₂ ∧ (∀ k, 0 < d k) ∧
      0 < P ∧ 0 < Q ∧ 0 < R ∧ x₀ ∈ positiveOrthant ∧ (D₂_max 2) ^ 2 + D₃_max 1 ≤ α ∧
      (∀ i, 0 < D₁_max i) ∧ (∀ i, 0 < D₂_max i) ∧ (∀ j, 0 < D₃_max j) ∧
      IsAdmissibleMDTControl D₁_max D₂_max D₃_max 1 D₁ D₂ D₃ ∧
      IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ 1 D₁ D₂ D₃ x ∧
      mdtLagrangian P Q R (x 1) (D₁ 1) (D₂ 1) (D₃ 1) < min (x₀ 1) (x₀ 2) ∧
      mdtCubicLagrangian P Q R (x 1) (D₁ 1) (D₂ 1) (D₃ 1) < min (x₀ 1) (x₀ 2) := by
  let d : Fin 7 → ℝ := fun _ ↦ 1 / 7
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 10, 10]
  let B3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ 1 / 2)
  let B2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1 / 2)
  have hctrl : IsAdmissibleMDTControl B3 B3 B2 1 0 0 0 := isAdmissibleMDTControl_iff.mpr
    ⟨aestronglyMeasurable_zero, aestronglyMeasurable_zero, aestronglyMeasurable_zero, fun _ _ ↦
      ⟨fun _ ↦ by norm_num [B3], fun _ ↦ by norm_num [B3], fun _ ↦ by norm_num [B2]⟩⟩
  have hx₀_pos : x₀ ∈ positiveOrthant :=
    mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x₀]
  obtain ⟨x, hsol, _⟩ := existsUnique_mdtStateSolution (ω := 1 / 100) (β := 1 / 10000) (γ := 1)
    (μ₁ := 6) (δ := 1) (α := 1) (μ₂ := 6) (d := d) (x₀ := x₀) (D₁_max := B3) (D₂_max := B3)
    (D₃_max := B2) (T := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ by norm_num) zero_le_one
    (positiveOrthant_subset_nonnegOrthant hx₀_pos) (by norm_num [B3, B2]) hctrl
  have hnn := mdtStateSolution_mem_nonnegOrthant (by norm_num) (by norm_num) zero_le_one
    (positiveOrthant_subset_nonnegOrthant hx₀_pos) (by norm_num [B3, B2]) hctrl hsol
  have hx_ac := (isMDTStateSolution_iff.mp hsol).1
  let F := mdtControlledField (1 / 100) (1 / 10000) 1 6 1 1 6 d 0 0 0
  have hx_eq := (isMDTStateSolution_iff.mp hsol).2
  have hx_0 : x 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      hx_eq 0 (left_mem_Icc.mpr zero_le_one)
  have hF_eq (z : EuclideanSpace ℝ (Fin 3)) : F z = WithLp.toLp 2
      ![1 / 100 - 1 / 10000 * z 0 * z 2 - 7 * z 0, 1 / 10000 * z 0 * z 2 - 7 * z 1,
        z 1 - 7 * z 2] := by ext i; fin_cases i <;> simp [F, cytokineRemovalSum_def, d] <;> ring
  have hFc : Continuous F := by
    rw [show F = fun z ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1 / 100 - 1 / 10000 * z 0 * z 2 -
        7 * z 0, 1 / 10000 * z 0 * z 2 - 7 * z 1, z 1 - 7 * z 2] from funext hF_eq]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
  have hf_int : IntegrableOn (fun s ↦ F (x s)) (Icc 0 1) := (hFc.comp_continuousOn
    (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx_ac.continuousOn')).integrableOn_Icc
  let p (k : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) k
  have hS_le : ∀ t ∈ Icc (0 : ℝ) 1, x t 0 ≤ 2 := fun t ht ↦ by
    have h0 : p 0 (x t) = p 0 (x₀ + ∫ s in (0 : ℝ)..t, F (x s)) :=
      congr_arg (p 0) (hx_eq t ht)
    have hFi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hf_int.mono_set (Icc_subset_Icc_right ht.2))
    rw [map_add, ← (p 0).intervalIntegral_comp_comm hFi] at h0
    have hint := (intervalIntegral.integral_mono_on ht.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((p 0).integrable_comp (hf_int.mono_set (Icc_subset_Icc_right ht.2))))
      (intervalIntegrable_const (c := 1 / 100)) fun s hs ↦ by
        have hs1 := Icc_subset_Icc_right ht.2 hs
        simp only [p, PiLp.proj_apply]
        rw [hF_eq]; dsimp; nlinarith [hnn s hs1 0, hnn s hs1 2]).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
    change x t 0 = 1 + ∫ s in (0 : ℝ)..t, p 0 (F (x s)) at h0; linarith [ht.2]
  let ψ : ℝ → ℝ := fun t ↦ (x t 1 + x t 2) * Real.exp (5 * t)
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 1 :=
    (((p 1).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac).add
      ((p 2).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac)).mul
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.comp_of_contDiffAt
        fun _ _ ↦ (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt)
  have hψ_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 1), deriv ψ s ≤ 0 := by
    have hx_deriv :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one hf_int).mpr fun t ht ↦ hx_0.symm ▸ hx_eq t ht).2
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hx_deriv] with s hxs hs
    have hψd : HasDerivAt ψ ((F (x s) 1 + F (x s) 2 + 5 * (x s 1 + x s 2)) *
        Real.exp (5 * s)) s :=
      ((((p 1).hasFDerivAt.comp_hasDerivAt s (hxs hs)).add
        ((p 2).hasFDerivAt.comp_hasDerivAt s (hxs hs))).mul (((hasDerivAt_id' s).const_mul
          5).exp.congr_deriv (by ring : Real.exp (5 * s) * (5 * 1) = 5 * Real.exp (5 * s)))
        ).congr_deriv (by
          simp only [p, PiLp.proj_apply, Pi.add_apply, Function.comp_apply]; ring)
    rw [hψd.deriv]; refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_nonneg _)
    rw [hF_eq]; dsimp; nlinarith [hS_le s hs, hnn s hs 1, hnn s hs 2]
  have hint_le := (intervalIntegral.integral_mono_ae_restrict zero_le_one
    hψ_ac.intervalIntegrable_deriv intervalIntegrable_const hψ_deriv).trans_eq
    intervalIntegral.integral_zero
  rw [hψ_ac.integral_deriv_eq_sub] at hint_le
  have hexp5 : (32 : ℝ) ≤ Real.exp 5 := by
    have h := pow_le_pow_left₀ (zero_le_two : (0 : ℝ) ≤ 2)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 5
    rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
  have h12_sum : x 1 1 + x 1 2 < 10 := by
    simp only [ψ, mul_one, mul_zero, Real.exp_zero, show x 0 1 = 10 by rw [hx_0]; rfl,
      show x 0 2 = 10 by rw [hx_0]; rfl] at hint_le
    nlinarith [hnn 1 ⟨zero_le_one, le_rfl⟩ 1, hnn 1 ⟨zero_le_one, le_rfl⟩ 2]
  refine ⟨1 / 100, 1 / 10000, 1, 6, 1, 1, 6, d, 1, 1, 1, x₀, B3, B3, B2, 0, 0, 0, x,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, by norm_num, by norm_num, by norm_num, hx₀_pos, by norm_num [B3, B2],
    fun _ ↦ by norm_num [B3], fun _ ↦ by norm_num [B3], fun _ ↦ by norm_num [B2], hctrl, hsol,
    ?_, ?_⟩
  all_goals simpa only [mdtLagrangian_def, mdtCubicLagrangian_def, Pi.zero_apply, PiLp.zero_apply,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
    show min (x₀ 1) (x₀ 2) = 10 by norm_num [x₀]] using h12_sum

/-- Convex functions on `[0, 1]` need not be monotone, and `mdtLagrangian` / `mdtCubicLagrangian`
are monotone in neither `‖D₁‖` nor `g₁(D) = -D₁₁ - D₁₂ + D₃₁`. -/
theorem boyarsky_l907_convex_not_mono_and_norm_counterexample
    {P Q R : ℝ} (hP : 0 < P) (x d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) :
    (ConvexOn ℝ (Icc (0 : ℝ) 1) (fun r ↦ (r - 1 / 2) ^ 2) ∧
      ¬ MonotoneOn (fun r ↦ (r - 1 / 2) ^ 2) (Icc (0 : ℝ) 1)) ∧
    (∃ d₁ d₁' : EuclideanSpace ℝ (Fin 3), (∀ i, 0 ≤ d₁ i) ∧ (∀ i, 0 ≤ d₁' i) ∧
      ‖d₁‖ < ‖d₁'‖ ∧ mdtLagrangian P Q R x d₁' d₂ d₃ < mdtLagrangian P Q R x d₁ d₂ d₃ ∧
      mdtCubicLagrangian P Q R x d₁' d₂ d₃ < mdtCubicLagrangian P Q R x d₁ d₂ d₃) ∧
    (∃ (d₁ d₁' : EuclideanSpace ℝ (Fin 3)) (d₃₀ d₃₀' : EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 ≤ d₁ i) ∧ (∀ i, 0 ≤ d₁' i) ∧ (∀ j, 0 ≤ d₃₀ j) ∧ (∀ j, 0 ≤ d₃₀' j) ∧
      (-d₁ 0 - d₁ 1 + d₃₀ 0 < -d₁' 0 - d₁' 1 + d₃₀' 0) ∧
      mdtLagrangian P Q R x d₁' d₂ d₃₀' < mdtLagrangian P Q R x d₁ d₂ d₃₀ ∧
      mdtCubicLagrangian P Q R x d₁' d₂ d₃₀' < mdtCubicLagrangian P Q R x d₁ d₂ d₃₀) := by
  refine ⟨⟨⟨convex_Icc 0 1, fun r₁ _ r₂ _ a b ha hb hab ↦ ?_⟩, fun hmono ↦ ?_⟩, ?_, ?_⟩
  · simp only [smul_eq_mul]
    rw [show a * r₁ + b * r₂ - 1 / 2 = a * (r₁ - 1 / 2) + b * (r₂ - 1 / 2) by
      linear_combination (1 / 2 : ℝ) * hab]
    exact (sq_convex_comb ha hb hab).trans (by linarith)
  · have := hmono ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    norm_num at this
  · let d₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 0, 0]
    let d₁' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 3 / 5]
    refine ⟨d₁, d₁', fun i ↦ by fin_cases i <;> norm_num [d₁],
      fun i ↦ by fin_cases i <;> norm_num [d₁'], (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [eucl3_norm_sq, eucl3_norm_sq]; norm_num [d₁, d₁']), ?_, ?_⟩
    all_goals simp only [mdtLagrangian_def, mdtCubicLagrangian_def, d₁, d₁']; norm_num; linarith
  · refine ⟨WithLp.toLp 2 ![1, 0, 0], 0, 0, 0, fun i ↦ by fin_cases i <;> norm_num,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, by norm_num, ?_, ?_⟩
    all_goals simp only [mdtLagrangian_def, mdtCubicLagrangian_def]; norm_num; linarith

end Papers.arxiv_2208_01980
