module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bock, Martin Georg Weiß,
   "Non-Convergence and Limit Cycles in the Adam optimizer", arXiv:2210.02070 (v1),
   https://arxiv.org/abs/2210.02070v1, DOI: https://doi.org/10.1007/978-3-030-30484-3_20. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02070.Defs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Explicit `ε = 0` 2-Limit-Cycle, Moment Uniqueness, and Jacobian Analysis

Formalizes Section 3 (Steps 1–2, lines 302–372) and Remark 1 (lines 624–639) of Bock and Weiß
(`arXiv:2210.02070v1`):
- Strict positivity of `ṽ`, non-degeneracy `x̃₁ ≠ x̃₂`, and exact 2-periodicity
  `T̄(x̃₁) = x̃₂`, `T̄(x̃₂) = x̃₁`, `T̄²(x̃₁) = x̃₁` for the explicit `ε = 0` cycle.
- Unique recovery of both exponential moving averages `(m_t, m_{t+1})` and `(v_t, v_{t+1})`
  from a 2-limit-cycle weight sequence `(w_t, w_{t+1})` (Remark 1).
- `C^∞` smoothness of `T̄` in `(x, ε)` away from `v' + ε = 0`, exact strict Fréchet derivatives
  `D(T̄²)(x̃₁)` and `D(T̄²)(x̃₂)`, diagonal similarity conjugacies to `reducedCycleJacobian β₁ β₂`,
  independence of the characteristic polynomial from `α` and `c`, and a concrete local
  attractivity witness at `(β₁, β₂) = (1 / 10, 1 / 5)`.
-/

public section

namespace Papers.arxiv_2210_02070

open Optimization Matrix

/-! ### Step 1: Explicit `ε = 0` 2-limit-cycle -/

/-- Strict positivity of the second-moment coordinate `ṽ` for `α > 0`, `c > 0`, and `β₁ ≠ ±1`. -/
theorem explicitCycleV_pos {α β₁ c : ℝ} (hα : 0 < α) (hc : 0 < c) (hb1 : β₁ ≠ 1)
    (hb1' : β₁ ≠ -1) : 0 < explicitCycleV α β₁ c := by
  have h1 : β₁ - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have h2 : β₁ + 1 ≠ 0 := by intro h; apply hb1'; linarith
  have hrew : explicitCycleV α β₁ c =
      (1 / 4 : ℝ) * (α ^ 2 * (β₁ - 1) ^ 2 * c ^ 2 / (β₁ + 1) ^ 2) := by
    rw [explicitCycleV_def]; ring
  rw [hrew]
  positivity

/-- Nonvanishing of the first-moment coordinate `m̃` for `α > 0`, `c > 0`, and `β₁ ≠ ±1`. -/
theorem explicitCycleM_ne_zero {α β₁ c : ℝ} (hα : 0 < α) (hc : 0 < c) (hb1 : β₁ ≠ 1)
    (hb1' : β₁ ≠ -1) : explicitCycleM α β₁ c ≠ 0 := by
  have h1 : β₁ - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have h2 : β₁ + 1 ≠ 0 := by intro h; apply hb1'; linarith
  rw [explicitCycleM_def]
  positivity

/-- Nonvanishing of the weight coordinate `w̃` for `α > 0` and `β₁ ≠ ±1`. -/
theorem explicitCycleW_ne_zero {α β₁ : ℝ} (hα : 0 < α) (hb1 : β₁ ≠ 1) (hb1' : β₁ ≠ -1) :
    explicitCycleW α β₁ ≠ 0 := by
  have h1 : β₁ - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have h2 : β₁ + 1 ≠ 0 := by intro h; apply hb1'; linarith
  rw [explicitCycleW_def]
  apply mul_ne_zero (by norm_num)
  exact div_ne_zero (mul_ne_zero hα.ne' h1) h2

/-- Distinctness of the two states `x̃₁ ≠ x̃₂` of the explicit `ε = 0` 2-limit-cycle. -/
theorem explicitCyclePt₁_ne_pt₂ {α β₁ c : ℝ} (hα : 0 < α) (hc : 0 < c) (hb1 : β₁ ≠ 1)
    (hb1' : β₁ ≠ -1) : explicitCyclePt₁ α β₁ c ≠ explicitCyclePt₂ α β₁ c := by
  intro h
  have h0 : explicitCycleM α β₁ c = -explicitCycleM α β₁ c := by
    simpa using congrFun h 0
  have hm0 : explicitCycleM α β₁ c = 0 := by linarith
  exact explicitCycleM_ne_zero hα hc hb1 hb1' hm0

private lemma sqrt_explicitCycleV {α β₁ c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hb1_low : -1 < β₁) (hb1_high : β₁ < 1) :
    Real.sqrt (explicitCycleV α β₁ c) = (1 / 2 : ℝ) * α * c * (1 - β₁) / (β₁ + 1) := by
  have h1 : 0 ≤ 1 - β₁ := by linarith
  have h2 : 0 < β₁ + 1 := by linarith
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * α * c * (1 - β₁) / (β₁ + 1) := by positivity
  have hsq : explicitCycleV α β₁ c = ((1 / 2 : ℝ) * α * c * (1 - β₁) / (β₁ + 1)) ^ 2 := by
    rw [explicitCycleV_def]
    field_simp
    ring
  rw [hsq, Real.sqrt_sq hnonneg]

/-- Half-period transition `T̄(x̃₁; p) = x̃₂` at `ε = 0`. -/
theorem quadAutonomousMap_explicitCyclePt₁ {α β₁ β₂ c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hb1_low : -1 < β₁) (hb1_high : β₁ < 1) :
    quadAutonomousMap { lr := α, beta1 := β₁, beta2 := β₂, eps := 0 } c
      (explicitCyclePt₁ α β₁ c) = explicitCyclePt₂ α β₁ c := by
  have hb1p : β₁ + 1 ≠ 0 := by linarith
  have h1mb1 : 1 - β₁ ≠ 0 := by linarith
  ext i
  fin_cases i
  · change quadAutonomousMap _ c (explicitCyclePt₁ α β₁ c) 0 = explicitCyclePt₂ α β₁ c 0
    rw [quadAutonomousMap_zero, explicitCyclePt₁_zero, explicitCyclePt₁_two,
      explicitCyclePt₂_zero, explicitCycleM_def, explicitCycleW_def]
    field_simp; ring
  · change quadAutonomousMap _ c (explicitCyclePt₁ α β₁ c) 1 = explicitCyclePt₂ α β₁ c 1
    rw [quadAutonomousMap_one, explicitCyclePt₁_one, explicitCyclePt₁_two,
      explicitCyclePt₂_one, explicitCycleV_def, explicitCycleW_def]
    field_simp; ring
  · change quadAutonomousMap _ c (explicitCyclePt₁ α β₁ c) 2 = explicitCyclePt₂ α β₁ c 2
    have hv' : β₂ * explicitCycleV α β₁ c + (1 - β₂) * (c * explicitCycleW α β₁) ^ 2 + 0 =
        explicitCycleV α β₁ c := by
      rw [explicitCycleV_def, explicitCycleW_def]; field_simp; ring
    rw [quadAutonomousMap_two, explicitCyclePt₁_zero, explicitCyclePt₁_one,
      explicitCyclePt₁_two, explicitCyclePt₂_two]
    dsimp only
    rw [hv', sqrt_explicitCycleV hα hc hb1_low hb1_high, explicitCycleM_def, explicitCycleW_def]
    field_simp [hα.ne', hc.ne']; ring

/-- Half-period transition `T̄(x̃₂; p) = x̃₁` at `ε = 0`. -/
theorem quadAutonomousMap_explicitCyclePt₂ {α β₁ β₂ c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hb1_low : -1 < β₁) (hb1_high : β₁ < 1) :
    quadAutonomousMap { lr := α, beta1 := β₁, beta2 := β₂, eps := 0 } c
      (explicitCyclePt₂ α β₁ c) = explicitCyclePt₁ α β₁ c := by
  have hb1p : β₁ + 1 ≠ 0 := by linarith
  have h1mb1 : 1 - β₁ ≠ 0 := by linarith
  ext i
  fin_cases i
  · change quadAutonomousMap _ c (explicitCyclePt₂ α β₁ c) 0 = explicitCyclePt₁ α β₁ c 0
    rw [quadAutonomousMap_zero, explicitCyclePt₂_zero, explicitCyclePt₂_two,
      explicitCyclePt₁_zero, explicitCycleM_def, explicitCycleW_def]
    field_simp; ring
  · change quadAutonomousMap _ c (explicitCyclePt₂ α β₁ c) 1 = explicitCyclePt₁ α β₁ c 1
    rw [quadAutonomousMap_one, explicitCyclePt₂_one, explicitCyclePt₂_two,
      explicitCyclePt₁_one, explicitCycleV_def, explicitCycleW_def]
    field_simp; ring
  · change quadAutonomousMap _ c (explicitCyclePt₂ α β₁ c) 2 = explicitCyclePt₁ α β₁ c 2
    have hv' : β₂ * explicitCycleV α β₁ c + (1 - β₂) * (c * -explicitCycleW α β₁) ^ 2 + 0 =
        explicitCycleV α β₁ c := by
      rw [explicitCycleV_def, explicitCycleW_def]; field_simp; ring
    rw [quadAutonomousMap_two, explicitCyclePt₂_zero, explicitCyclePt₂_one,
      explicitCyclePt₂_two, explicitCyclePt₁_two]
    dsimp only
    rw [hv', sqrt_explicitCycleV hα hc hb1_low hb1_high, explicitCycleM_def, explicitCycleW_def]
    field_simp [hα.ne', hc.ne']; ring

/-- Fixed-point property `T̄(T̄(x̃₁; p); p) = x̃₁` of the explicit `ε = 0` 2-limit-cycle. -/
theorem quadAutonomousMap_iter2_explicitCyclePt₁ {α β₁ β₂ c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hb1_low : -1 < β₁) (hb1_high : β₁ < 1) :
    let cfg : AdamParams := { lr := α, beta1 := β₁, beta2 := β₂, eps := 0 }
    quadAutonomousMap cfg c (quadAutonomousMap cfg c (explicitCyclePt₁ α β₁ c)) =
      explicitCyclePt₁ α β₁ c := by
  dsimp only
  rw [quadAutonomousMap_explicitCyclePt₁ hα hc hb1_low hb1_high,
    quadAutonomousMap_explicitCyclePt₂ hα hc hb1_low hb1_high]

/-! ### Remark 1: Unique moment determination along a 2-limit-cycle (`ICANN_2019.tex:624-639`) -/

/-- On a 2-limit-cycle (`m_{t+2} = m_t`), the EMA recurrence `m₁ = β m₀ + (1 - β) g₀`,
`m₀ = β m₁ + (1 - β) g₁` uniquely determines `(m₀, m₁)` in terms of `(g₀, g₁)` whenever `β ≠ ±1`.
Applying this to `(β₁, g)` and `(β₂, g ^ 2)` recovers both `m_t` and `v_t` from `(w_t, w_{t+1})`. -/
theorem twoCycle_moment_unique {β m₀ m₁ g₀ g₁ : ℝ} (hβ1 : β ≠ 1) (hβ2 : β ≠ -1)
    (hm₁ : m₁ = β * m₀ + (1 - β) * g₀) (hm₀ : m₀ = β * m₁ + (1 - β) * g₁) :
    m₀ = (β * g₀ + g₁) / (1 + β) ∧ m₁ = (g₀ + β * g₁) / (1 + β) := by
  have h1m : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have h1p : 1 + β ≠ 0 := by intro h; apply hβ2; linarith
  have hm0_eq : m₀ = (β * g₀ + g₁) / (1 + β) := by
    rw [eq_div_iff h1p]
    have hsub : m₀ * (1 - β ^ 2) = (1 - β) * (β * g₀ + g₁) := by
      calc
        m₀ * (1 - β ^ 2) = m₀ - β * (β * m₀ + (1 - β) * g₀) + β * (1 - β) * g₀ := by ring
        _ = m₀ - β * m₁ + β * (1 - β) * g₀ := by rw [← hm₁]
        _ = (1 - β) * (β * g₀ + g₁) := by linarith [hm₀]
    have hfac : (1 - β) * (m₀ * (1 + β)) = (1 - β) * (β * g₀ + g₁) := by
      calc
        (1 - β) * (m₀ * (1 + β)) = m₀ * (1 - β ^ 2) := by ring
        _ = (1 - β) * (β * g₀ + g₁) := hsub
    exact mul_left_cancel₀ h1m hfac
  refine ⟨hm0_eq, ?_⟩
  rw [hm₁, hm0_eq]
  field_simp; ring

/-! ### Step 2: Smoothness, Fréchet derivative, and Jacobian similarity -/

private lemma contDiffAt_quadAutMapProdAux (cfg : AdamParams) (c : ℝ) (p₀ : (Fin 3 → ℝ) × ℝ)
    (hv : 0 < cfg.beta2 * p₀.1 1 + (1 - cfg.beta2) * (c * p₀.1 2) ^ 2 + p₀.2) :
    ContDiffAt ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ quadAutonomousMap { cfg with eps := p.2 } c p.1)
      p₀ := by
  have hx0 : ContDiffAt ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 0) p₀ :=
    (contDiffAt_pi.mp contDiffAt_fst) 0
  have hx1 : ContDiffAt ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 1) p₀ :=
    (contDiffAt_pi.mp contDiffAt_fst) 1
  have hx2 : ContDiffAt ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 2) p₀ :=
    (contDiffAt_pi.mp contDiffAt_fst) 2
  have heps : ContDiffAt ℝ ⊤ (fun p : (Fin 3 → ℝ) × ℝ ↦ p.2) p₀ := contDiffAt_snd
  have hm' : ContDiffAt ℝ ⊤
      (fun p : (Fin 3 → ℝ) × ℝ ↦ cfg.beta1 * p.1 0 + (1 - cfg.beta1) * (c * p.1 2)) p₀ := by
    fun_prop
  have hv' : ContDiffAt ℝ ⊤
      (fun p : (Fin 3 → ℝ) × ℝ ↦
        cfg.beta2 * p.1 1 + (1 - cfg.beta2) * (c * p.1 2) ^ 2 + p.2) p₀ := by
    fun_prop
  have hsqrt : ContDiffAt ℝ ⊤
      (fun p : (Fin 3 → ℝ) × ℝ ↦
        Real.sqrt (cfg.beta2 * p.1 1 + (1 - cfg.beta2) * (c * p.1 2) ^ 2 + p.2)) p₀ :=
    hv'.sqrt hv.ne'
  have hsqrt_ne :
      Real.sqrt (cfg.beta2 * p₀.1 1 + (1 - cfg.beta2) * (c * p₀.1 2) ^ 2 + p₀.2) ≠ 0 :=
    (Real.sqrt_pos.mpr hv).ne'
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact hm'
  · have h1 : (fun p : (Fin 3 → ℝ) × ℝ ↦
        quadAutonomousMap { cfg with eps := p.2 } c p.1 ⟨1, by decide⟩) =
        fun p : (Fin 3 → ℝ) × ℝ ↦ cfg.beta2 * p.1 1 + (1 - cfg.beta2) * (c * p.1 2) ^ 2 := rfl
    rw [h1]; fun_prop
  · have h2 : (fun p : (Fin 3 → ℝ) × ℝ ↦
        quadAutonomousMap { cfg with eps := p.2 } c p.1 ⟨2, by decide⟩) =
        fun p : (Fin 3 → ℝ) × ℝ ↦
          p.1 2 - cfg.lr *
            ((cfg.beta1 * p.1 0 + (1 - cfg.beta1) * (c * p.1 2)) /
              Real.sqrt (cfg.beta2 * p.1 1 + (1 - cfg.beta2) * (c * p.1 2) ^ 2 + p.2)) := rfl
    rw [h2]
    exact hx2.sub (contDiffAt_const.mul (hm'.div hsqrt hsqrt_ne))

private lemma cycleJacobian_eq (α β₁ β₂ c : ℝ) :
    cycleJacobian α β₁ β₂ c =
      !![-(β₁ + 2) * β₁,
         2 * (β₁ + 1) * β₂ / (α * c),
         c * (β₁ - 1) * (β₁ + 2 * β₂ - 1);
         -2 * (β₂ - 1) * α * β₁ * c,
         3 * β₂ ^ 2 - 2 * β₂,
         2 * c ^ 2 * (β₁ - 1) * (β₁ + (3 / 2 : ℝ) * β₂ - (1 / 2 : ℝ)) * (β₂ - 1) * α / (β₁ + 1);
         2 * β₁ * (β₁ + 1) * (1 - β₁ - 2 * β₂) / (c * (β₁ - 1)),
         2 * (2 * β₁ + 3 * β₂ - 1) * (β₁ + 1) * β₂ / (c ^ 2 * α * (β₁ - 1)),
         2 * β₁ ^ 2 + (8 * β₂ - 6) * β₁ + 6 * β₂ ^ 2 - 6 * β₂ + 1] := rfl

private lemma reducedCycleJacobian_eq (β₁ β₂ : ℝ) :
    reducedCycleJacobian β₁ β₂ =
      !![-(β₁ + 2) * β₁,
         2 * (β₁ + 1) * β₂,
         (β₁ - 1) * (β₁ + 2 * β₂ - 1);
         -2 * (β₂ - 1) * β₁,
         3 * β₂ ^ 2 - 2 * β₂,
         2 * (β₁ - 1) * (β₁ + (3 / 2 : ℝ) * β₂ - (1 / 2 : ℝ)) * (β₂ - 1) / (β₁ + 1);
         2 * β₁ * (β₁ + 1) * (1 - β₁ - 2 * β₂) / (β₁ - 1),
         2 * (2 * β₁ + 3 * β₂ - 1) * (β₁ + 1) * β₂ / (β₁ - 1),
         2 * β₁ ^ 2 + (8 * β₂ - 6) * β₁ + 6 * β₂ ^ 2 - 6 * β₂ + 1] := rfl

private lemma similarityDiag_eq (α c : ℝ) :
    similarityDiag α c = Matrix.diagonal ![c, -(α * c ^ 2), 1] := rfl

private noncomputable def stepJacobian (α β₁ β₂ c m v w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let M := β₁ * m + (1 - β₁) * (c * w)
  let V := β₂ * v + (1 - β₂) * (c * w) ^ 2
  let sV := Real.sqrt V
  !![β₁, 0, (1 - β₁) * c;
     0, β₂, 2 * (1 - β₂) * c ^ 2 * w;
     -α * β₁ / sV,
     α * M * β₂ / (2 * V * sV),
     1 - α * (1 - β₁) * c / sV + α * M * (1 - β₂) * c ^ 2 * w / (V * sV)]

private lemma hasStrictFDerivAt_quadAutonomousMap_zero_eps {α β₁ β₂ c : ℝ} (x₀ : Fin 3 → ℝ)
    (hv : 0 < β₂ * x₀ 1 + (1 - β₂) * (c * x₀ 2) ^ 2) :
    let cfg : AdamParams := { lr := α, beta1 := β₁, beta2 := β₂, eps := 0 }
    HasStrictFDerivAt (quadAutonomousMap cfg c)
      (Matrix.toLin' (stepJacobian α β₁ β₂ c (x₀ 0) (x₀ 1) (x₀ 2))).toContinuousLinearMap x₀ := by
  dsimp only
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 3)
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 3)
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (2 : Fin 3)
  have hd0 : HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ x 0) p0 x₀ := p0.hasStrictFDerivAt
  have hd1 : HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ x 1) p1 x₀ := p1.hasStrictFDerivAt
  have hd2 : HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ x 2) p2 x₀ := p2.hasStrictFDerivAt
  let Mf : (Fin 3 → ℝ) → ℝ := fun x ↦ β₁ * x 0 + (1 - β₁) * (c * x 2)
  let M' : (Fin 3 → ℝ) →L[ℝ] ℝ := β₁ • p0 + ((1 - β₁) * c) • p2
  have hM : HasStrictFDerivAt Mf M' x₀ := by
    convert (hd0.const_mul β₁).add ((hd2.const_mul c).const_mul (1 - β₁)) using 1
    ext v; simp [M', p0, p2]; ring
  have hsq : HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ (c * x 2) ^ 2)
      ((2 * (c * x₀ 2) * c) • p2) x₀ := by
    convert (hd2.const_mul c).mul (hd2.const_mul c) using 1
    · ext y; simp [Pi.mul_apply]; ring
    · ext v; simp [p2]; ring
  let Vf : (Fin 3 → ℝ) → ℝ := fun x ↦ β₂ * x 1 + (1 - β₂) * (c * x 2) ^ 2
  let V' : (Fin 3 → ℝ) →L[ℝ] ℝ := β₂ • p1 + (2 * (1 - β₂) * c ^ 2 * x₀ 2) • p2
  have hV : HasStrictFDerivAt Vf V' x₀ := by
    convert (hd1.const_mul β₂).add (hsq.const_mul (1 - β₂)) using 1
    ext v; simp [V', p1, p2]; ring
  have hsV : HasStrictFDerivAt (fun x ↦ Real.sqrt (Vf x))
      ((1 / (2 * Real.sqrt (Vf x₀))) • V') x₀ :=
    hV.sqrt hv.ne'
  have hsV_ne : Real.sqrt (Vf x₀) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hinv : HasStrictFDerivAt (fun x ↦ (Real.sqrt (Vf x))⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(Real.sqrt (Vf x₀) ^ 2)⁻¹)).comp
        ((1 / (2 * Real.sqrt (Vf x₀))) • V')) x₀ :=
    (hasStrictFDerivAt_inv hsV_ne).comp x₀ hsV
  let Q' : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (Mf x₀) • ((ContinuousLinearMap.toSpanSingleton ℝ (-(Real.sqrt (Vf x₀) ^ 2)⁻¹)).comp
      ((1 / (2 * Real.sqrt (Vf x₀))) • V')) +
    (Real.sqrt (Vf x₀))⁻¹ • M'
  have hdiv : HasStrictFDerivAt (fun x ↦ Mf x / Real.sqrt (Vf x)) Q' x₀ := by
    convert hM.mul hinv using 1
    ext y; exact div_eq_mul_inv _ _
  have hw' : HasStrictFDerivAt
      (fun x ↦ x 2 - α * (Mf x / Real.sqrt (Vf x))) (p2 - α • Q') x₀ := by
    convert hd2.sub (hdiv.const_mul α) using 1
  have hpi : HasStrictFDerivAt (quadAutonomousMap { lr := α, beta1 := β₁, beta2 := β₂, eps := 0 } c)
      (ContinuousLinearMap.pi ![M', V', p2 - α • Q']) x₀ := by
    rw [hasStrictFDerivAt_pi']
    intro i
    fin_cases i
    · exact hM
    · exact hV
    · simpa [quadAutonomousMap_two, Mf, Vf] using hw'
  convert hpi using 1
  ext v i
  have hv_ne : Vf x₀ ≠ 0 := hv.ne'
  have hsq_sV : Real.sqrt (Vf x₀) ^ 2 = Vf x₀ := Real.sq_sqrt hv.le
  generalize hs : Real.sqrt (Vf x₀) = s at hsV_ne hsq_sV ⊢
  fin_cases i <;>
    simp [Matrix.toLin'_apply, stepJacobian, mulVec, dotProduct, Fin.sum_univ_three,
      Q', M', V', p0, p1, p2, Mf, Vf, hs, hsq_sV]
  field_simp [hsV_ne, hv_ne]; ring

private noncomputable def evalStepJacobianPt₁ (α β₁ β₂ c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![β₁, 0, (1 - β₁) * c;
     0, β₂, (1 - β₂) * c ^ 2 * α * (β₁ - 1) / (β₁ + 1);
     2 * β₁ * (β₁ + 1) / (c * (β₁ - 1)),
     2 * (β₁ + 1) * β₂ / (α * c ^ 2 * (β₁ - 1)),
     1 - 2 * β₁ - 2 * β₂]

private noncomputable def evalStepJacobianPt₂ (α β₁ β₂ c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![β₁, 0, (1 - β₁) * c;
     0, β₂, -(1 - β₂) * c ^ 2 * α * (β₁ - 1) / (β₁ + 1);
     2 * β₁ * (β₁ + 1) / (c * (β₁ - 1)),
     -2 * (β₁ + 1) * β₂ / (α * c ^ 2 * (β₁ - 1)),
     1 - 2 * β₁ - 2 * β₂]

private lemma stepJacobian_row2_apply (α β₁ β₂ c m v w : ℝ) :
    let M := β₁ * m + (1 - β₁) * (c * w)
    let V := β₂ * v + (1 - β₂) * (c * w) ^ 2
    let sV := Real.sqrt V
    stepJacobian α β₁ β₂ c m v w 1 2 = 2 * (1 - β₂) * c ^ 2 * w ∧
    stepJacobian α β₁ β₂ c m v w 2 0 = -α * β₁ / sV ∧
    stepJacobian α β₁ β₂ c m v w 2 1 = α * M * β₂ / (2 * V * sV) ∧
    stepJacobian α β₁ β₂ c m v w 2 2 =
      1 - α * (1 - β₁) * c / sV + α * M * (1 - β₂) * c ^ 2 * w / (V * sV) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [stepJacobian]

private lemma stepJacobian_eq_evalStepJacobianPt₁ {α β₁ β₂ c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hb1_low : 0 < β₁) (hb1_high : β₁ < 1) :
    stepJacobian α β₁ β₂ c (explicitCycleM α β₁ c) (explicitCycleV α β₁ c)
        (explicitCycleW α β₁) =
      evalStepJacobianPt₁ α β₁ β₂ c := by
  have hb1p : β₁ + 1 ≠ 0 := by linarith
  have hb1m : β₁ - 1 ≠ 0 := by linarith
  have h1mb1 : 1 - β₁ ≠ 0 := by linarith
  have hv_eq : explicitCycleV α β₁ c =
      (1 / 4 : ℝ) * (α ^ 2 * (β₁ - 1) ^ 2 * c ^ 2 / (β₁ + 1) ^ 2) := by
    rw [explicitCycleV_def]; ring
  have hsV : Real.sqrt (β₂ * explicitCycleV α β₁ c +
      (1 - β₂) * (c * explicitCycleW α β₁) ^ 2) =
      (1 / 2 : ℝ) * α * c * (1 - β₁) / (β₁ + 1) := by
    have heq : β₂ * explicitCycleV α β₁ c + (1 - β₂) * (c * explicitCycleW α β₁) ^ 2 =
        explicitCycleV α β₁ c := by
      rw [hv_eq, explicitCycleW_def]; field_simp; ring
    rw [heq, sqrt_explicitCycleV hα hc (by linarith) hb1_high]
  obtain ⟨h12, h20, h21, h22⟩ := stepJacobian_row2_apply α β₁ β₂ c
    (explicitCycleM α β₁ c) (explicitCycleV α β₁ c) (explicitCycleW α β₁)
  ext i j
  fin_cases i <;> fin_cases j
  · simp [stepJacobian, evalStepJacobianPt₁]
  · simp [stepJacobian, evalStepJacobianPt₁]
  · simp [stepJacobian, evalStepJacobianPt₁]
  · simp [stepJacobian, evalStepJacobianPt₁]
  · simp [stepJacobian, evalStepJacobianPt₁]
  · change stepJacobian α β₁ β₂ c _ _ _ 1 2 = evalStepJacobianPt₁ α β₁ β₂ c 1 2
    rw [h12, show evalStepJacobianPt₁ α β₁ β₂ c 1 2 =
      (1 - β₂) * c ^ 2 * α * (β₁ - 1) / (β₁ + 1) by simp [evalStepJacobianPt₁],
      explicitCycleW_def]
    field_simp [hb1p]
  · change stepJacobian α β₁ β₂ c _ _ _ 2 0 = evalStepJacobianPt₁ α β₁ β₂ c 2 0
    rw [h20, hsV, show evalStepJacobianPt₁ α β₁ β₂ c 2 0 =
      2 * β₁ * (β₁ + 1) / (c * (β₁ - 1)) by simp [evalStepJacobianPt₁]]
    field_simp [hα.ne', hc.ne', hb1p, hb1m, h1mb1]; ring
  · change stepJacobian α β₁ β₂ c _ _ _ 2 1 = evalStepJacobianPt₁ α β₁ β₂ c 2 1
    rw [h21, hsV, show evalStepJacobianPt₁ α β₁ β₂ c 2 1 =
      2 * (β₁ + 1) * β₂ / (α * c ^ 2 * (β₁ - 1)) by simp [evalStepJacobianPt₁],
      explicitCycleM_def, hv_eq, explicitCycleW_def]
    field_simp [hα.ne', hc.ne', hb1p, hb1m, h1mb1]; ring
  · change stepJacobian α β₁ β₂ c _ _ _ 2 2 = evalStepJacobianPt₁ α β₁ β₂ c 2 2
    rw [h22, hsV, show evalStepJacobianPt₁ α β₁ β₂ c 2 2 =
      1 - 2 * β₁ - 2 * β₂ by simp [evalStepJacobianPt₁],
      explicitCycleM_def, hv_eq, explicitCycleW_def]
    field_simp [hα.ne', hc.ne', hb1p, hb1m, h1mb1]; ring

private lemma stepJacobian_eq_evalStepJacobianPt₂ {α β₁ β₂ c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hb1_low : 0 < β₁) (hb1_high : β₁ < 1) :
    stepJacobian α β₁ β₂ c (-explicitCycleM α β₁ c) (explicitCycleV α β₁ c)
        (-explicitCycleW α β₁) =
      evalStepJacobianPt₂ α β₁ β₂ c := by
  have hb1p : β₁ + 1 ≠ 0 := by linarith
  have hb1m : β₁ - 1 ≠ 0 := by linarith
  have h1mb1 : 1 - β₁ ≠ 0 := by linarith
  have hv_eq : explicitCycleV α β₁ c =
      (1 / 4 : ℝ) * (α ^ 2 * (β₁ - 1) ^ 2 * c ^ 2 / (β₁ + 1) ^ 2) := by
    rw [explicitCycleV_def]; ring
  have hsV : Real.sqrt (β₂ * explicitCycleV α β₁ c +
      (1 - β₂) * (c * -explicitCycleW α β₁) ^ 2) =
      (1 / 2 : ℝ) * α * c * (1 - β₁) / (β₁ + 1) := by
    have heq : β₂ * explicitCycleV α β₁ c + (1 - β₂) * (c * -explicitCycleW α β₁) ^ 2 =
        explicitCycleV α β₁ c := by
      rw [hv_eq, explicitCycleW_def]; field_simp; ring
    rw [heq, sqrt_explicitCycleV hα hc (by linarith) hb1_high]
  obtain ⟨h12, h20, h21, h22⟩ := stepJacobian_row2_apply α β₁ β₂ c
    (-explicitCycleM α β₁ c) (explicitCycleV α β₁ c) (-explicitCycleW α β₁)
  ext i j
  fin_cases i <;> fin_cases j
  · simp [stepJacobian, evalStepJacobianPt₂]
  · simp [stepJacobian, evalStepJacobianPt₂]
  · simp [stepJacobian, evalStepJacobianPt₂]
  · simp [stepJacobian, evalStepJacobianPt₂]
  · simp [stepJacobian, evalStepJacobianPt₂]
  · change stepJacobian α β₁ β₂ c _ _ _ 1 2 = evalStepJacobianPt₂ α β₁ β₂ c 1 2
    rw [h12, show evalStepJacobianPt₂ α β₁ β₂ c 1 2 =
      -(1 - β₂) * c ^ 2 * α * (β₁ - 1) / (β₁ + 1) by simp [evalStepJacobianPt₂],
      explicitCycleW_def]
    field_simp [hb1p]
  · change stepJacobian α β₁ β₂ c _ _ _ 2 0 = evalStepJacobianPt₂ α β₁ β₂ c 2 0
    rw [h20, hsV, show evalStepJacobianPt₂ α β₁ β₂ c 2 0 =
      2 * β₁ * (β₁ + 1) / (c * (β₁ - 1)) by simp [evalStepJacobianPt₂]]
    field_simp [hα.ne', hc.ne', hb1p, hb1m, h1mb1]; ring
  · change stepJacobian α β₁ β₂ c _ _ _ 2 1 = evalStepJacobianPt₂ α β₁ β₂ c 2 1
    rw [h21, hsV, show evalStepJacobianPt₂ α β₁ β₂ c 2 1 =
      -2 * (β₁ + 1) * β₂ / (α * c ^ 2 * (β₁ - 1)) by simp [evalStepJacobianPt₂],
      explicitCycleM_def, hv_eq, explicitCycleW_def]
    field_simp [hα.ne', hc.ne', hb1p, hb1m, h1mb1]; ring
  · change stepJacobian α β₁ β₂ c _ _ _ 2 2 = evalStepJacobianPt₂ α β₁ β₂ c 2 2
    rw [h22, hsV, show evalStepJacobianPt₂ α β₁ β₂ c 2 2 =
      1 - 2 * β₁ - 2 * β₂ by simp [evalStepJacobianPt₂],
      explicitCycleM_def, hv_eq, explicitCycleW_def]
    field_simp [hα.ne', hc.ne', hb1p, hb1m, h1mb1]; ring

private lemma stepJacobian_pt₂_mul_pt₁ {α β₁ β₂ c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hb1_low : 0 < β₁) (hb1_high : β₁ < 1) :
    stepJacobian α β₁ β₂ c (-explicitCycleM α β₁ c) (explicitCycleV α β₁ c)
        (-explicitCycleW α β₁) *
      stepJacobian α β₁ β₂ c (explicitCycleM α β₁ c) (explicitCycleV α β₁ c)
        (explicitCycleW α β₁) =
      Matrix.diagonal ![1, -1, 1] * cycleJacobian α β₁ β₂ c * Matrix.diagonal ![1, -1, 1] := by
  rw [stepJacobian_eq_evalStepJacobianPt₂ hα hc hb1_low hb1_high,
    stepJacobian_eq_evalStepJacobianPt₁ hα hc hb1_low hb1_high]
  have hb1p : β₁ + 1 ≠ 0 := by linarith
  have hb1m : β₁ - 1 ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, evalStepJacobianPt₁, evalStepJacobianPt₂,
      cycleJacobian_eq, Matrix.diagonal_apply] <;>
    field_simp [hα.ne', hc.ne', hb1p, hb1m] <;>
    ring

private lemma stepJacobian_pt₁_mul_pt₂ {α β₁ β₂ c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hb1_low : 0 < β₁) (hb1_high : β₁ < 1) :
    stepJacobian α β₁ β₂ c (explicitCycleM α β₁ c) (explicitCycleV α β₁ c)
        (explicitCycleW α β₁) *
      stepJacobian α β₁ β₂ c (-explicitCycleM α β₁ c) (explicitCycleV α β₁ c)
        (-explicitCycleW α β₁) =
      cycleJacobian α β₁ β₂ c := by
  rw [stepJacobian_eq_evalStepJacobianPt₁ hα hc hb1_low hb1_high,
    stepJacobian_eq_evalStepJacobianPt₂ hα hc hb1_low hb1_high]
  have hb1p : β₁ + 1 ≠ 0 := by linarith
  have hb1m : β₁ - 1 ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, evalStepJacobianPt₁, evalStepJacobianPt₂,
      cycleJacobian_eq] <;>
    field_simp [hα.ne', hc.ne', hb1p, hb1m] <;>
    ring

/-- Strict Fréchet derivative `D(T̄²)(x̃₁)` at the first point `x̃₁` of the explicit `ε = 0`
2-limit-cycle, conjugate to `cycleJacobian α β₁ β₂ c` via `diag(1, -1, 1)`. -/
theorem hasStrictFDerivAt_quadAutonomousMap_iter2_explicitCyclePt₁
    {α β₁ β₂ c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hb1_low : 0 < β₁) (hb1_high : β₁ < 1) :
    let cfg : AdamParams := { lr := α, beta1 := β₁, beta2 := β₂, eps := 0 }
    HasStrictFDerivAt (fun x ↦ quadAutonomousMap cfg c (quadAutonomousMap cfg c x))
      (Matrix.toLin' (Matrix.diagonal ![1, -1, 1] * cycleJacobian α β₁ β₂ c *
        Matrix.diagonal ![1, -1, 1])).toContinuousLinearMap
      (explicitCyclePt₁ α β₁ c) := by
  dsimp only
  have hvpos := explicitCycleV_pos hα hc hb1_high.ne (by linarith)
  have hv1 : 0 < β₂ * explicitCyclePt₁ α β₁ c 1 +
      (1 - β₂) * (c * explicitCyclePt₁ α β₁ c 2) ^ 2 := by
    have heq : β₂ * explicitCyclePt₁ α β₁ c 1 +
        (1 - β₂) * (c * explicitCyclePt₁ α β₁ c 2) ^ 2 = explicitCycleV α β₁ c := by
      simp only [explicitCyclePt₁_one, explicitCyclePt₁_two, explicitCycleV_def,
        explicitCycleW_def]
      have : β₁ + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [heq]; exact hvpos
  have hv2 : 0 < β₂ * explicitCyclePt₂ α β₁ c 1 +
      (1 - β₂) * (c * explicitCyclePt₂ α β₁ c 2) ^ 2 := by
    simpa [explicitCyclePt₂_one, explicitCyclePt₂_two, explicitCyclePt₁_one,
      explicitCyclePt₁_two, neg_sq] using hv1
  have hd1 := hasStrictFDerivAt_quadAutonomousMap_zero_eps
    (α := α) (β₁ := β₁) (β₂ := β₂) (c := c) (explicitCyclePt₁ α β₁ c) hv1
  have hd2 := hasStrictFDerivAt_quadAutonomousMap_zero_eps
    (α := α) (β₁ := β₁) (β₂ := β₂) (c := c) (explicitCyclePt₂ α β₁ c) hv2
  rw [← quadAutonomousMap_explicitCyclePt₁ hα hc (by linarith) hb1_high] at hd2
  have hcomp := hd2.comp (explicitCyclePt₁ α β₁ c) hd1
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    quadAutonomousMap_explicitCyclePt₁ hα hc (by linarith) hb1_high,
    explicitCyclePt₁_zero, explicitCyclePt₁_one, explicitCyclePt₁_two,
    explicitCyclePt₂_zero, explicitCyclePt₂_one, explicitCyclePt₂_two,
    stepJacobian_pt₂_mul_pt₁ hα hc hb1_low hb1_high]

/-- Strict Fréchet derivative `D(T̄²)(x̃₂) = cycleJacobian α β₁ β₂ c` at `x̃₂` (`ε = 0`). -/
theorem hasStrictFDerivAt_quadAutonomousMap_iter2_explicitCyclePt₂
    {α β₁ β₂ c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hb1_low : 0 < β₁) (hb1_high : β₁ < 1) :
    let cfg : AdamParams := { lr := α, beta1 := β₁, beta2 := β₂, eps := 0 }
    HasStrictFDerivAt (fun x ↦ quadAutonomousMap cfg c (quadAutonomousMap cfg c x))
      (Matrix.toLin' (cycleJacobian α β₁ β₂ c)).toContinuousLinearMap
      (explicitCyclePt₂ α β₁ c) := by
  dsimp only
  have hvpos := explicitCycleV_pos hα hc hb1_high.ne (by linarith)
  have hv1 : 0 < β₂ * explicitCyclePt₁ α β₁ c 1 +
      (1 - β₂) * (c * explicitCyclePt₁ α β₁ c 2) ^ 2 := by
    have heq : β₂ * explicitCyclePt₁ α β₁ c 1 +
        (1 - β₂) * (c * explicitCyclePt₁ α β₁ c 2) ^ 2 = explicitCycleV α β₁ c := by
      simp only [explicitCyclePt₁_one, explicitCyclePt₁_two, explicitCycleV_def,
        explicitCycleW_def]
      have : β₁ + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [heq]; exact hvpos
  have hv2 : 0 < β₂ * explicitCyclePt₂ α β₁ c 1 +
      (1 - β₂) * (c * explicitCyclePt₂ α β₁ c 2) ^ 2 := by
    simpa [explicitCyclePt₂_one, explicitCyclePt₂_two, explicitCyclePt₁_one,
      explicitCyclePt₁_two, neg_sq] using hv1
  have hd1 := hasStrictFDerivAt_quadAutonomousMap_zero_eps
    (α := α) (β₁ := β₁) (β₂ := β₂) (c := c) (explicitCyclePt₁ α β₁ c) hv1
  have hd2 := hasStrictFDerivAt_quadAutonomousMap_zero_eps
    (α := α) (β₁ := β₁) (β₂ := β₂) (c := c) (explicitCyclePt₂ α β₁ c) hv2
  rw [← quadAutonomousMap_explicitCyclePt₂ hα hc (by linarith) hb1_high] at hd1
  have hcomp := hd1.comp (explicitCyclePt₂ α β₁ c) hd2
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    quadAutonomousMap_explicitCyclePt₂ hα hc (by linarith) hb1_high,
    explicitCyclePt₁_zero, explicitCyclePt₁_one, explicitCyclePt₁_two,
    explicitCyclePt₂_zero, explicitCyclePt₂_one, explicitCyclePt₂_two,
    stepJacobian_pt₁_mul_pt₂ hα hc hb1_low hb1_high]

private lemma inv_diagonal_fin3 {d₀ d₁ d₂ : ℝ} (h0 : d₀ ≠ 0) (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) :
    (Matrix.diagonal ![d₀, d₁, d₂])⁻¹ = Matrix.diagonal ![d₀⁻¹, d₁⁻¹, d₂⁻¹] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_inv_cancel₀ h0, mul_inv_cancel₀ h1,
      mul_inv_cancel₀ h2]

/-- Diagonal similarity conjugacy `(similarityDiag α c)⁻¹ * D(T̄²)(x̃₁) * similarityDiag α c =
reducedCycleJacobian β₁ β₂` eliminating `α` and `c`. -/
theorem similarityDiag_inv_mul_cycleJacobianPt₁_mul {α β₁ β₂ c : ℝ} (hα : α ≠ 0) (hc : c ≠ 0)
    (hb1 : β₁ ≠ 1) (hb1' : β₁ ≠ -1) :
    (similarityDiag α c)⁻¹ *
        (Matrix.diagonal ![1, -1, 1] * cycleJacobian α β₁ β₂ c * Matrix.diagonal ![1, -1, 1]) *
        similarityDiag α c =
      reducedCycleJacobian β₁ β₂ := by
  have hb1m : β₁ - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hb1p : β₁ + 1 ≠ 0 := by intro h; apply hb1'; linarith
  have hmid : -(α * c ^ 2) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hα (pow_ne_zero 2 hc))
  rw [similarityDiag_eq, inv_diagonal_fin3 hc hmid one_ne_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, cycleJacobian_eq, reducedCycleJacobian_eq] <;>
    field_simp [hα, hc, hb1m, hb1p];
    ring

/-- Diagonal similarity conjugacy `diag(c, α c², 1)⁻¹ * cycleJacobian α β₁ β₂ c * diag(c, α c², 1)
= reducedCycleJacobian β₁ β₂`. -/
theorem similarityDiag_inv_mul_cycleJacobian_mul {α β₁ β₂ c : ℝ} (hα : α ≠ 0) (hc : c ≠ 0)
    (hb1 : β₁ ≠ 1) (hb1' : β₁ ≠ -1) :
    (Matrix.diagonal ![c, α * c ^ 2, 1])⁻¹ * cycleJacobian α β₁ β₂ c *
        Matrix.diagonal ![c, α * c ^ 2, 1] =
      reducedCycleJacobian β₁ β₂ := by
  have hb1m : β₁ - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hb1p : β₁ + 1 ≠ 0 := by intro h; apply hb1'; linarith
  have hmid : α * c ^ 2 ≠ 0 := mul_ne_zero hα (pow_ne_zero 2 hc)
  rw [inv_diagonal_fin3 hc hmid one_ne_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, cycleJacobian_eq, reducedCycleJacobian_eq] <;>
    field_simp [hα, hc, hb1m, hb1p]

/-- Characteristic polynomial independence: `(cycleJacobian α β₁ β₂ c).charpoly =
(reducedCycleJacobian β₁ β₂).charpoly` for `α ≠ 0`, `c ≠ 0`, `β₁ ≠ ±1` (so the eigenvalues
depend only on `β₁` and `β₂`). -/
theorem cycleJacobian_charpoly_eq {α β₁ β₂ c : ℝ} (hα : α ≠ 0) (hc : c ≠ 0)
    (hb1 : β₁ ≠ 1) (hb1' : β₁ ≠ -1) :
    (cycleJacobian α β₁ β₂ c).charpoly = (reducedCycleJacobian β₁ β₂).charpoly := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![c, α * c ^ 2, 1]
  have hP : IsUnit P.det := by
    have hdet : P.det = c * (α * c ^ 2) * 1 := by
      simp [P, Matrix.det_diagonal, Fin.prod_univ_three]
    rw [hdet, isUnit_iff_ne_zero]
    positivity [hα, hc]
  have hsim : P⁻¹ * cycleJacobian α β₁ β₂ c * P = reducedCycleJacobian β₁ β₂ :=
    similarityDiag_inv_mul_cycleJacobian_mul hα hc hb1 hb1'
  have hconj : cycleJacobian α β₁ β₂ c * P = P * reducedCycleJacobian β₁ β₂ := by
    rw [← hsim, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP,
      Matrix.one_mul]
  exact Matrix.charpoly_eq_of_mul_eq_mul hP.ne_zero hconj

/-- Characteristic polynomial of `D(T̄²)(x̃₁)` equals `(reducedCycleJacobian β₁ β₂).charpoly`. -/
theorem cycleJacobianPt₁_charpoly_eq {α β₁ β₂ c : ℝ} (hα : α ≠ 0) (hc : c ≠ 0)
    (hb1 : β₁ ≠ 1) (hb1' : β₁ ≠ -1) :
    (Matrix.diagonal ![1, -1, 1] * cycleJacobian α β₁ β₂ c *
        Matrix.diagonal ![1, -1, 1]).charpoly =
      (reducedCycleJacobian β₁ β₂).charpoly := by
  let P := similarityDiag α c
  have hP : IsUnit P.det := by
    have hdet : P.det = c * (-(α * c ^ 2)) * 1 := by
      simp [P, similarityDiag_eq, Matrix.det_diagonal, Fin.prod_univ_three]
    rw [hdet, isUnit_iff_ne_zero]
    have h1 : α * c ^ 2 ≠ 0 := mul_ne_zero hα (pow_ne_zero 2 hc)
    exact mul_ne_zero (mul_ne_zero hc (neg_ne_zero.mpr h1)) one_ne_zero
  have hsim :
      P⁻¹ *
        (Matrix.diagonal ![1, -1, 1] * cycleJacobian α β₁ β₂ c * Matrix.diagonal ![1, -1, 1]) *
        P =
      reducedCycleJacobian β₁ β₂ :=
    similarityDiag_inv_mul_cycleJacobianPt₁_mul hα hc hb1 hb1'
  have hconj :
      (Matrix.diagonal ![1, -1, 1] * cycleJacobian α β₁ β₂ c *
        Matrix.diagonal ![1, -1, 1]) * P =
      P * reducedCycleJacobian β₁ β₂ := by
    rw [← hsim, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP,
      Matrix.one_mul]
  exact Matrix.charpoly_eq_of_mul_eq_mul hP.ne_zero hconj

/-- Concrete non-vacuity witness for `IsLocallyAttractiveCycle`: at `(β₁, β₂) = (1 / 10, 1 / 5)`,
the rescaled reduced Jacobian `W⁻¹ * J₀(1 / 10, 1 / 5) * W` with `W = diag(1, 1, 1 / 2)` has
`ℓ∞` operator norm `7 / 8 ≤ 9 / 10 < 1`. -/
theorem isLocallyAttractiveCycle_one_tenth_one_fifth :
    IsLocallyAttractiveCycle (1 / 10) (1 / 5) := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 1, 1 / 2]
  refine ⟨W, 9 / 10, ?_, by norm_num, ?_⟩
  · have hdet : W.det = 1 / 2 := by
      simp [W, Matrix.det_diagonal, Fin.prod_univ_three]
    rw [hdet, isUnit_iff_ne_zero]
    norm_num
  · have hWinv : W⁻¹ = Matrix.diagonal ![(1 : ℝ), 1, 2] := by
      rw [show W = Matrix.diagonal ![(1 : ℝ), 1, 1 / 2] from rfl,
        inv_diagonal_fin3 (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    rw [hWinv]
    intro i
    fin_cases i <;>
      simp [W, reducedCycleJacobian_eq, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.diagonal_apply] <;>
      norm_num

end Papers.arxiv_2210_02070
