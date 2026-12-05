module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, Baoyu Zhou, Lin Xiao,
   "Grad-GradaGrad? A Non-Monotone Adaptive Stochastic Gradient Method", arXiv:2206.06900 (v1),
   https://arxiv.org/abs/2206.06900. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Positivity

/-!
# GradaGrad Algorithms, Reparameterization Identities, and Trajectory Invariants

Formalizes the scalar and coordinate-wise diagonal GradaGrad stochastic optimization algorithms
from Defazio, Zhou, and Xiao (*Grad-GradaGrad? A Non-Monotone Adaptive Stochastic Gradient Method*,
`arXiv:2206.06900v1`), together with their reparameterization algebra, special-case `ρ = 1`
gradient-difference identity, and trajectory invariants:

1. **Scalar GradaGrad** (`ScalarGradaGradState`, `scalarGradaGradStep`, `scalarGradaGradTraj`,
   `scalarGradaGradA`): the simplified scalar variant without momentum, including denominator
   positivity and monotonicity invariants.
2. **Reparameterization & `ρ = 1` identities** (`reparam_gamma_eq`, `rho_one_alpha_identity`):
   the multiplicative `γ`-update reparameterization and the exact algebraic decomposition of the
   `ρ = 1` cumulative sum into squared gradient increments.
3. **Diagonal GradaGrad with momentum & projection** (`DiagGradaGradState`,
   `diagGradaGradGenTraj`, `diagGradaGradPaperTraj`, `diagGradaGradTraj`, `diagGradaGradA`,
   `ergodicIterate`): both the original `γ_{i,k} = D_∞` branch (`diagGradaGradPaperTraj`) and the
   uniform momentum-augmented update (`diagGradaGradTraj`), together with positivity, monotonicity,
   feasibility, normalized momentum `|m_{i,k}| ≤ √(α_{i,k+1})`, and linear-in-`n` accumulator
   growth bounds.

## Main declarations

- `Papers.arxiv_2206_06900.prevGrad`
- `Papers.arxiv_2206_06900.ScalarGradaGradState`,
  `Papers.arxiv_2206_06900.scalarGradaGradStep`,
  `Papers.arxiv_2206_06900.scalarGradaGradTraj`,
  `Papers.arxiv_2206_06900.scalarGradaGradA`,
  `Papers.arxiv_2206_06900.scalarGradaGradA_pos`
- `Papers.arxiv_2206_06900.reparam_gamma_eq`,
  `Papers.arxiv_2206_06900.rho_one_alpha_identity`
- `Papers.arxiv_2206_06900.DiagGradaGradState`,
  `Papers.arxiv_2206_06900.diagGradaGradGenTraj`,
  `Papers.arxiv_2206_06900.diagGradaGradPaperTraj`,
  `Papers.arxiv_2206_06900.diagGradaGradTraj`,
  `Papers.arxiv_2206_06900.diagGradaGradA`,
  `Papers.arxiv_2206_06900.ergodicIterate`
- `Papers.arxiv_2206_06900.diagGradaGrad_alpha_one`,
  `Papers.arxiv_2206_06900.diagGradaGrad_alpha_mono`,
  `Papers.arxiv_2206_06900.diagGradaGrad_Ginf_sq_le_alpha_succ`,
  `Papers.arxiv_2206_06900.diagGradaGrad_gamma_pos_and_le_Dinf`,
  `Papers.arxiv_2206_06900.diagGradaGrad_A_pos`,
  `Papers.arxiv_2206_06900.diagGradaGrad_z_mem`,
  `Papers.arxiv_2206_06900.diagGradaGrad_x_mem`,
  `Papers.arxiv_2206_06900.diagGradaGrad_m_sq_le_alpha_succ`,
  `Papers.arxiv_2206_06900.diagGradaGrad_abs_m_le_of_not_cap`,
  `Papers.arxiv_2206_06900.diagGradaGrad_alpha_le_of_not_cap`,
  `Papers.arxiv_2206_06900.diagGradaGrad_alpha_le_paper_of_nonneg_prod`

## Source correspondence

- Algorithm 1 (`alg:gradagrad-scalar`, `adaptive2022.tex:114–135`) → `ScalarGradaGradState`,
  `scalarGradaGradStep`, `scalarGradaGradTraj`, `scalarGradaGradA`.
- Reparameterization equivalence (`eq:reparam`–`eq:negupdate`, `adaptive2022.tex:367–380`) →
  `reparam_gamma_eq`.
- Algorithm 2 (`alg:gradagrad-diagonal`, `adaptive2022.tex:383–419`) → `DiagGradaGradState`,
  `diagGradaGradGenTraj`, `diagGradaGradPaperTraj`, `diagGradaGradTraj`, `diagGradaGradA`,
  `ergodicIterate`.
- Section 4.4 identity (`sec:rho`, `adaptive2022.tex:476–480`) → `rho_one_alpha_identity`.

## Formalization notes

- `diagGradaGradPaperTraj` (`useCapBranch = true`) captures the verbatim `ELSIF γ_{i,k} = D_∞`
  override of Algorithm 2 (`adaptive2022.tex:395–396`), while `diagGradaGradTraj`
  (`useCapBranch = false`) implements the repaired uniform `v_{i,k}` update satisfying
  `diagGradaGrad_alpha_le_of_not_cap` (`α_{i,n+1} ≤ C_α (n + 1) G_∞²`).
-/

@[expose] public section

open Set Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2206_06900

/-! ### Auxiliary shifted gradient sequence and diagonal helpers -/

/-- Shifted stochastic gradient sequence `g_{k-1}` with the standing convention `g_{-1} = 0`. -/
def prevGrad {E : Type*} [Zero E] (g : ℕ → E) : ℕ → E
  | 0 => 0
  | k + 1 => g k

@[simp, grind =]
theorem prevGrad_zero {E : Type*} [Zero E] (g : ℕ → E) : prevGrad g 0 = 0 := rfl

@[simp, grind =]
theorem prevGrad_succ {E : Type*} [Zero E] (g : ℕ → E) (k : ℕ) :
    prevGrad g (k + 1) = g k := rfl

/-- Coordinatewise diagonal multiplication `(diagMul w x) i = w i * x i` on
`EuclideanSpace ℝ (Fin d)`. -/
def diagMul {d : ℕ} (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ w i * x i

@[simp, grind =]
theorem diagMul_apply {d : ℕ} (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    diagMul w x i = w i * x i := rfl

/-- Coordinatewise reciprocal diagonal weight `i ↦ (w i)⁻¹`. -/
noncomputable def diagInv {d : ℕ} (w : Fin d → ℝ) : Fin d → ℝ := fun i ↦ (w i)⁻¹

@[simp, grind =]
theorem diagInv_apply {d : ℕ} (w : Fin d → ℝ) (i : Fin d) : diagInv w i = (w i)⁻¹ := rfl

/-! ### Algorithm 1: Simplified Scalar GradaGrad -/

section ScalarGradaGrad

/-- State `(α_k, γ_k, x_k)` of the simplified scalar GradaGrad algorithm. -/
@[ext]
structure ScalarGradaGradState (E : Type*) where
  /-- Cumulative nonnegative denominator state `α_k`. -/
  alpha : ℝ
  /-- Adaptive numerator scale `γ_k`. -/
  gamma : ℝ
  /-- Current iterate `x_k`. -/
  x : E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unclipped scalar hyper-gradient increment `v_k = ‖g_k‖² - ρ ⟨g_k, g_{k-1}⟩`. -/
def scalarGradaGradRawV (ρ : ℝ) (gPrev gCurr : E) : ℝ :=
  ‖gCurr‖ ^ 2 - ρ * ⟪gCurr, gPrev⟫_ℝ

/-- Clipped scalar increment `v_k`: equals `rawV` when `rawV ≥ 0`, and `max rawV (-r * α_k)`
otherwise. -/
noncomputable def scalarGradaGradClipV (ρ r α : ℝ) (gPrev gCurr : E) : ℝ :=
  let rawV := scalarGradaGradRawV ρ gPrev gCurr
  if 0 ≤ rawV then rawV else max rawV (-r * α)

/-- Single step of the simplified scalar GradaGrad algorithm. -/
noncomputable def scalarGradaGradStep (ρ r : ℝ) (gPrev gCurr : E) (st : ScalarGradaGradState E) :
    ScalarGradaGradState E :=
  let rawV := scalarGradaGradRawV ρ gPrev gCurr
  let v := scalarGradaGradClipV ρ r st.alpha gPrev gCurr
  let γNext := if 0 ≤ rawV then st.gamma else st.gamma * Real.sqrt (1 - v / st.alpha)
  let αNext := if 0 ≤ rawV then st.alpha + v else st.alpha
  let ANext := Real.sqrt αNext / γNext
  { alpha := αNext
    gamma := γNext
    x := st.x - ANext⁻¹ • gCurr }

/-- Trajectory `(α_k, γ_k, x_k)` generated by simplified scalar GradaGrad starting from
`α_0 = 0`, `γ_0`, and `x_0`. -/
noncomputable def scalarGradaGradTraj (γ₀ ρ r : ℝ) (x₀ : E) (g : ℕ → E) :
    ℕ → ScalarGradaGradState E
  | 0 => { alpha := 0, gamma := γ₀, x := x₀ }
  | k + 1 =>
    scalarGradaGradStep ρ r (prevGrad g k) (g k) (scalarGradaGradTraj γ₀ ρ r x₀ g k)

/-- Effective scalar proximal weight `A_{k+1} = √(α_{k+1}) / γ_{k+1}` in scalar GradaGrad. -/
noncomputable def scalarGradaGradA (γ₀ ρ r : ℝ) (x₀ : E) (g : ℕ → E) (k : ℕ) : ℝ :=
  let st := scalarGradaGradTraj γ₀ ρ r x₀ g (k + 1)
  Real.sqrt st.alpha / st.gamma

@[simp, grind =]
theorem scalarGradaGradTraj_zero (γ₀ ρ r : ℝ) (x₀ : E) (g : ℕ → E) :
    scalarGradaGradTraj γ₀ ρ r x₀ g 0 = { alpha := 0, gamma := γ₀, x := x₀ } := rfl

@[simp]
theorem scalarGradaGradTraj_succ (γ₀ ρ r : ℝ) (x₀ : E) (g : ℕ → E) (k : ℕ) :
    scalarGradaGradTraj γ₀ ρ r x₀ g (k + 1) =
      scalarGradaGradStep ρ r (prevGrad g k) (g k) (scalarGradaGradTraj γ₀ ρ r x₀ g k) := rfl

theorem scalarGradaGradTraj_x_succ (γ₀ ρ r : ℝ) (x₀ : E) (g : ℕ → E) (k : ℕ) :
    (scalarGradaGradTraj γ₀ ρ r x₀ g (k + 1)).x =
      (scalarGradaGradTraj γ₀ ρ r x₀ g k).x -
        (scalarGradaGradA γ₀ ρ r x₀ g k)⁻¹ • g k := rfl

/-- In simplified scalar GradaGrad, `α_k ≥ 0` and `α_k ≤ α_{k+1}` at every iteration `k`, and
`α_k = 0` forces `prevGrad g k = 0` so division by `α_k = 0` never occurs in the `rawV < 0`
branch. -/
theorem scalarGradaGradTraj_alpha_invariants (γ₀ ρ r : ℝ) (x₀ : E) (g : ℕ → E) (k : ℕ) :
    0 ≤ (scalarGradaGradTraj γ₀ ρ r x₀ g k).alpha ∧
      (scalarGradaGradTraj γ₀ ρ r x₀ g k).alpha ≤
        (scalarGradaGradTraj γ₀ ρ r x₀ g (k + 1)).alpha ∧
      ((scalarGradaGradTraj γ₀ ρ r x₀ g k).alpha = 0 → prevGrad g k = 0) := by
  induction k with
  | zero =>
    simp only [scalarGradaGradTraj_zero, prevGrad_zero, le_refl, true_and, forall_const]
    rw [scalarGradaGradTraj_succ, scalarGradaGradStep]
    dsimp only
    have hraw : 0 ≤ scalarGradaGradRawV ρ 0 (g 0) := by
      simp [scalarGradaGradRawV]
    simp [hraw, scalarGradaGradClipV]
  | succ m ih =>
    rcases ih with ⟨hm_nn, hm_le, hm_zero⟩
    have hm1_nn : 0 ≤ (scalarGradaGradTraj γ₀ ρ r x₀ g (m + 1)).alpha := hm_nn.trans hm_le
    have hm1_zero : (scalarGradaGradTraj γ₀ ρ r x₀ g (m + 1)).alpha = 0 →
        prevGrad g (m + 1) = 0 := by
      intro hα
      have hm_eq : (scalarGradaGradTraj γ₀ ρ r x₀ g m).alpha = 0 := le_antisymm (hα ▸ hm_le) hm_nn
      have hprev : prevGrad g m = 0 := hm_zero hm_eq
      rw [scalarGradaGradTraj_succ, scalarGradaGradStep] at hα
      dsimp only at hα
      have hraw : 0 ≤ scalarGradaGradRawV ρ (prevGrad g m) (g m) := by
        simp [scalarGradaGradRawV, hprev]
      simp only [hraw, ↓reduceIte, scalarGradaGradClipV, hm_eq, zero_add] at hα
      have hg_zero : ‖g m‖ = 0 := by
        have hsq : ‖g m‖ ^ 2 = 0 := by simpa [scalarGradaGradRawV, hprev] using hα
        exact sq_eq_zero_iff.mp hsq
      simpa [prevGrad_succ] using norm_eq_zero.mp hg_zero
    refine ⟨hm1_nn, ?_, hm1_zero⟩
    conv_rhs => rw [scalarGradaGradTraj_succ, scalarGradaGradStep]; dsimp only
    by_cases hraw : 0 ≤ scalarGradaGradRawV ρ (prevGrad g (m + 1)) (g (m + 1))
    · simp only [hraw, ↓reduceIte, scalarGradaGradClipV]
      linarith
    · simp only [hraw, ↓reduceIte, le_refl]

theorem scalarGradaGradTraj_alpha_nonneg (γ₀ ρ r : ℝ) (x₀ : E) (g : ℕ → E) (k : ℕ) :
    0 ≤ (scalarGradaGradTraj γ₀ ρ r x₀ g k).alpha :=
  (scalarGradaGradTraj_alpha_invariants γ₀ ρ r x₀ g k).1

theorem scalarGradaGradTraj_alpha_mono (γ₀ ρ r : ℝ) (x₀ : E) (g : ℕ → E) (k : ℕ) :
    (scalarGradaGradTraj γ₀ ρ r x₀ g k).alpha ≤
      (scalarGradaGradTraj γ₀ ρ r x₀ g (k + 1)).alpha :=
  (scalarGradaGradTraj_alpha_invariants γ₀ ρ r x₀ g k).2.1

/-- When `0 < γ₀` and `0 ≤ r`, `γ_k` is positive and nondecreasing in scalar GradaGrad. -/
theorem scalarGradaGradTraj_gamma_pos_and_mono {γ₀ ρ r : ℝ} (hγ₀ : 0 < γ₀) (hr : 0 ≤ r)
    (x₀ : E) (g : ℕ → E) (k : ℕ) :
    0 < (scalarGradaGradTraj γ₀ ρ r x₀ g k).gamma ∧
      (scalarGradaGradTraj γ₀ ρ r x₀ g k).gamma ≤
        (scalarGradaGradTraj γ₀ ρ r x₀ g (k + 1)).gamma := by
  induction k with
  | zero =>
    refine ⟨hγ₀, ?_⟩
    conv_rhs => rw [scalarGradaGradTraj_succ, scalarGradaGradStep]; dsimp only
    simp [scalarGradaGradRawV]
  | succ m ih =>
    rcases ih with ⟨hm_pos, hm_le⟩
    have hm1_pos : 0 < (scalarGradaGradTraj γ₀ ρ r x₀ g (m + 1)).gamma := hm_pos.trans_le hm_le
    refine ⟨hm1_pos, ?_⟩
    conv_rhs => rw [scalarGradaGradTraj_succ, scalarGradaGradStep]; dsimp only
    by_cases hraw : 0 ≤ scalarGradaGradRawV ρ (prevGrad g (m + 1)) (g (m + 1))
    · simp only [hraw, ↓reduceIte, le_refl]
    · simp only [hraw, ↓reduceIte, scalarGradaGradClipV]
      set α := (scalarGradaGradTraj γ₀ ρ r x₀ g (m + 1)).alpha
      have hα_nn := scalarGradaGradTraj_alpha_nonneg γ₀ ρ r x₀ g (m + 1)
      have hα_ne : α ≠ 0 := fun h0 ↦ hraw (by
        have hprev : prevGrad g (m + 1) = 0 :=
          (scalarGradaGradTraj_alpha_invariants γ₀ ρ r x₀ g (m + 1)).2.2 h0
        rw [scalarGradaGradRawV, hprev, inner_zero_right, mul_zero, sub_zero]
        exact sq_nonneg _)
      have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα_ne)
      have hv_nonpos :
          max (scalarGradaGradRawV ρ (prevGrad g (m + 1)) (g (m + 1))) (-r * α) ≤ 0 :=
        max_le (le_of_not_ge hraw) (by nlinarith)
      have hdiv_nonpos :
          max (scalarGradaGradRawV ρ (prevGrad g (m + 1)) (g (m + 1))) (-r * α) / α ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hv_nonpos hα_nn
      have hsqrt_ge_one : 1 ≤ Real.sqrt (1 -
          max (scalarGradaGradRawV ρ (prevGrad g (m + 1)) (g (m + 1))) (-r * α) / α) :=
        Real.one_le_sqrt.mpr (by linarith)
      exact le_mul_of_one_le_right hm1_pos.le hsqrt_ge_one

/-- When `0 < γ₀`, `0 ≤ r`, and `g 0 ≠ 0`, the effective scalar proximal weight
`A_{k+1} = √(α_{k+1}) / γ_{k+1}` is strictly positive for every `k : ℕ`. -/
theorem scalarGradaGradA_pos {γ₀ ρ r : ℝ} (hγ₀ : 0 < γ₀) (hr : 0 ≤ r) (x₀ : E) (g : ℕ → E)
    (hg₀ : g 0 ≠ 0) (k : ℕ) :
    0 < scalarGradaGradA γ₀ ρ r x₀ g k := by
  have hα_pos : 0 < (scalarGradaGradTraj γ₀ ρ r x₀ g (k + 1)).alpha := by
    induction k with
    | zero =>
      have hα1 : (scalarGradaGradTraj γ₀ ρ r x₀ g 1).alpha = ‖g 0‖ ^ 2 := by
        rw [scalarGradaGradTraj_succ, scalarGradaGradStep]
        simp [scalarGradaGradClipV, scalarGradaGradRawV]
      rw [hα1]
      exact sq_pos_of_pos (norm_pos_iff.mpr hg₀)
    | succ m ih =>
      exact ih.trans_le (scalarGradaGradTraj_alpha_mono γ₀ ρ r x₀ g (m + 1))
  have hγ_pos : 0 < (scalarGradaGradTraj γ₀ ρ r x₀ g (k + 1)).gamma :=
    (scalarGradaGradTraj_gamma_pos_and_mono hγ₀ hr x₀ g (k + 1)).1
  exact div_pos (Real.sqrt_pos.mpr hα_pos) hγ_pos

end ScalarGradaGrad

/-! ### Reparameterization and `ρ = 1` identities -/

/-- Reparameterization equivalence (Equations `eq:reparam` and `eq:negupdate`): when `0 < α`,
`0 < α'`, and `α' = α - v`, the scale-preserving condition `γ' / √α' = γ / √α` is equivalent to
`γ' = γ * √(1 - v / α)`. -/
theorem reparam_gamma_eq {γ γ' α α' v : ℝ} (hα : 0 < α) (hα' : 0 < α') (hsub : α' = α - v) :
    γ' / Real.sqrt α' = γ / Real.sqrt α ↔ γ' = γ * Real.sqrt (1 - v / α) := by
  have hsqα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsqα' : 0 < Real.sqrt α' := Real.sqrt_pos.mpr hα'
  have hdiv : 1 - v / α = α' / α := by
    rw [hsub]
    field_simp [hα.ne']
  rw [hdiv, Real.sqrt_div hα'.le, div_eq_div_iff hsqα'.ne' hsqα.ne']
  constructor
  · intro h
    calc γ' = (γ' * Real.sqrt α) / Real.sqrt α := by field_simp [hsqα.ne']
      _ = (γ * Real.sqrt α') / Real.sqrt α := by rw [h]
      _ = γ * (Real.sqrt α' / Real.sqrt α) := by ring
  · intro h
    rw [h]
    field_simp [hsqα.ne']

/-- Exact algebraic decomposition for `ρ = 1` (Section `sec:rho`): for any scalar sequence
`g : ℕ → ℝ` and horizon `n : ℕ`,
`g 0 ^ 2 + ∑ k ∈ Finset.Icc 1 n, (g k ^ 2 - g k * g (k - 1)) =
  (1 / 2) * g 0 ^ 2 + (1 / 2) * g n ^ 2 + (1 / 2) * ∑ k ∈ Finset.range n, (g (k + 1) - g k) ^ 2`.
-/
theorem rho_one_alpha_identity (g : ℕ → ℝ) (n : ℕ) :
    g 0 ^ 2 + ∑ k ∈ Finset.Icc 1 n, (g k ^ 2 - g k * g (k - 1)) =
      (1 / 2 : ℝ) * g 0 ^ 2 + (1 / 2 : ℝ) * g n ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (g (k + 1) - g k) ^ 2 := by
  induction n with
  | zero => simp; ring
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]
    linarith [show g (m + 1) ^ 2 - g (m + 1) * g m =
      (1 / 2 : ℝ) * g (m + 1) ^ 2 - (1 / 2 : ℝ) * g m ^ 2 +
        (1 / 2 : ℝ) * (g (m + 1) - g m) ^ 2 by ring]

/-! ### Algorithm 2: Diagonal GradaGrad with Momentum and Projection -/

section DiagGradaGrad

/-- State `(α_k, γ_k, z_k, x_k, m_k)` of the coordinate-wise diagonal GradaGrad algorithm with
momentum on `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure DiagGradaGradState (d : ℕ) where
  /-- Coordinatewise nonnegative denominator accumulators `α_{i,k}`. -/
  alpha : Fin d → ℝ
  /-- Coordinatewise adaptive step-scale numerators `γ_{i,k}`. -/
  gamma : Fin d → ℝ
  /-- Auxiliary mirror-descent iterate `z_k`. -/
  z : EuclideanSpace ℝ (Fin d)
  /-- Averaged primal iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Momentum vector `m_k = A_{k+1} (x_k - x_{k+1})`. -/
  m : EuclideanSpace ℝ (Fin d)

/-- Unclipped coordinate increment `v_{i,k}` in diagonal GradaGrad. When `useCapBranch = true`,
this matches Algorithm 2 verbatim (`v_{i,k} = g_{i,k}²` when `γ_{i,k} = D_∞`); when
`useCapBranch = false`, it uses `v_{i,k} = g_{i,k}² - ρ g_{i,k} m_{i,k-1}` uniformly for `k ≥ 1`.
-/
noncomputable def diagGradaGradRawV (useCapBranch : Bool) (ρ Dinf Ginf : ℝ) (k : ℕ)
    (γ_ik g_ik m_prev_ik : ℝ) : ℝ :=
  if k = 0 then Ginf ^ 2
  else if useCapBranch ∧ γ_ik = Dinf then g_ik ^ 2
  else g_ik ^ 2 - ρ * g_ik * m_prev_ik

theorem diagGradaGradRawV_def (useCapBranch : Bool) (ρ Dinf Ginf : ℝ) (k : ℕ)
    (γ_ik g_ik m_prev_ik : ℝ) :
    diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik =
      if k = 0 then Ginf ^ 2
      else if useCapBranch ∧ γ_ik = Dinf then g_ik ^ 2
      else g_ik ^ 2 - ρ * g_ik * m_prev_ik := rfl

/-- Clipped coordinate increment `v_{i,k}` in diagonal GradaGrad. -/
noncomputable def diagGradaGradClipV (useCapBranch : Bool) (ρ Dinf Ginf : ℝ) (k : ℕ)
    (α_ik γ_ik g_ik m_prev_ik : ℝ) : ℝ :=
  let rawV := diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik
  if 0 ≤ rawV then rawV
  else
    let r_ik := (ρ * m_prev_ik / g_ik) ^ 2 - 1
    max rawV (-r_ik * α_ik)

theorem diagGradaGradClipV_def (useCapBranch : Bool) (ρ Dinf Ginf : ℝ) (k : ℕ)
    (α_ik γ_ik g_ik m_prev_ik : ℝ) :
    diagGradaGradClipV useCapBranch ρ Dinf Ginf k α_ik γ_ik g_ik m_prev_ik =
      let rawV := diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik
      if 0 ≤ rawV then rawV
      else max rawV (-((ρ * m_prev_ik / g_ik) ^ 2 - 1) * α_ik) := rfl

/-- Coordinatewise `α_{i,k+1}` update in diagonal GradaGrad. -/
noncomputable def diagGradaGradNextAlpha (useCapBranch : Bool) (ρ Dinf Ginf : ℝ) (k : ℕ)
    (α_ik γ_ik g_ik m_prev_ik : ℝ) : ℝ :=
  let rawV := diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik
  if 0 ≤ rawV then α_ik + rawV else α_ik

/-- Coordinatewise `γ_{i,k+1}` update in diagonal GradaGrad. -/
noncomputable def diagGradaGradNextGamma (useCapBranch : Bool) (ρ Dinf Ginf : ℝ) (k : ℕ)
    (α_ik γ_ik g_ik m_prev_ik : ℝ) : ℝ :=
  let rawV := diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik
  let v := diagGradaGradClipV useCapBranch ρ Dinf Ginf k α_ik γ_ik g_ik m_prev_ik
  if 0 ≤ rawV then γ_ik else min (γ_ik * Real.sqrt (1 - v / α_ik)) Dinf

/-- Single step of coordinate-wise diagonal GradaGrad with momentum and Euclidean projection onto
`X : Set (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def diagGradaGradStep {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (ρ β Ginf Dinf : ℝ) (k : ℕ)
    (g_k : EuclideanSpace ℝ (Fin d)) (st : DiagGradaGradState d) : DiagGradaGradState d :=
  let αNext : Fin d → ℝ := fun i ↦
    diagGradaGradNextAlpha useCapBranch ρ Dinf Ginf k (st.alpha i) (st.gamma i) (g_k i) (st.m i)
  let γNext : Fin d → ℝ := fun i ↦
    diagGradaGradNextGamma useCapBranch ρ Dinf Ginf k (st.alpha i) (st.gamma i) (g_k i) (st.m i)
  let ANext : Fin d → ℝ := fun i ↦ Real.sqrt (αNext i) / γNext i
  let zNext := Optimization.metricProj X (st.z - diagMul (diagInv ANext) g_k)
  let xNext := β • st.x + (1 - β) • zNext
  let mNext := diagMul ANext (st.x - xNext)
  { alpha := αNext
    gamma := γNext
    z := zNext
    x := xNext
    m := mNext }

/-- Trajectory generated by diagonal GradaGrad starting from `α_0 = 0`, `γ_0`, `z_0 = x_0`,
`m_{-1} = 0`. -/
noncomputable def diagGradaGradGenTraj {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → DiagGradaGradState d
  | 0 => { alpha := fun _ ↦ 0, gamma := fun _ ↦ γ₀, z := x₀, x := x₀, m := 0 }
  | k + 1 =>
    diagGradaGradStep useCapBranch X ρ β Ginf Dinf k (g k)
      (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k)

/-- Verbatim Algorithm 2 trajectory (`alg:gradagrad-diagonal`), including the `γ_{i,k} = D_∞`
branch `v_{i,k} = g_{i,k}²`. -/
noncomputable abbrev diagGradaGradPaperTraj {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → DiagGradaGradState d :=
  diagGradaGradGenTraj true X γ₀ ρ β Ginf Dinf x₀ g

theorem diagGradaGradPaperTraj_def {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    diagGradaGradPaperTraj X γ₀ ρ β Ginf Dinf x₀ g =
      diagGradaGradGenTraj true X γ₀ ρ β Ginf Dinf x₀ g := rfl

/-- Repaired Algorithm 2 trajectory using `v_{i,k} = g_{i,k}² - ρ g_{i,k} m_{i,k-1}` uniformly
for all `k ≥ 1`. -/
noncomputable abbrev diagGradaGradTraj {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → DiagGradaGradState d :=
  diagGradaGradGenTraj false X γ₀ ρ β Ginf Dinf x₀ g

theorem diagGradaGradTraj_def {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ g =
      diagGradaGradGenTraj false X γ₀ ρ β Ginf Dinf x₀ g := rfl

theorem diagGradaGradTraj_succ {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ g (k + 1) =
      diagGradaGradStep false X ρ β Ginf Dinf k (g k)
        (diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ g k) :=
  rfl

/-- Effective diagonal proximal weights `A_{i,k+1} = √(α_{i,k+1}) / γ_{i,k+1}` at step `k`. -/
noncomputable def diagGradaGradA {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) : ℝ :=
  let st := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)
  Real.sqrt (st.alpha i) / st.gamma i

theorem diagGradaGradA_def {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k i =
      Real.sqrt ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)).alpha i) /
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)).gamma i := rfl

/-- Ergodic average iterate `x̄_{n+1} = (1 / (n + 1)) ∑_{k=0}^n x_k`. -/
noncomputable def ergodicIterate {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : ℕ → E) (n : ℕ) : E :=
  ((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), x k

theorem ergodicIterate_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : ℕ → E) (n : ℕ) :
    ergodicIterate x n = ((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), x k := rfl

@[simp, grind =]
theorem diagGradaGradGenTraj_zero {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g 0 =
      { alpha := fun _ ↦ 0, gamma := fun _ ↦ γ₀, z := x₀, x := x₀, m := 0 } := rfl

theorem diagGradaGradGenTraj_succ {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1) =
      diagGradaGradStep useCapBranch X ρ β Ginf Dinf k (g k)
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k) := rfl

theorem diagGradaGrad_z_succ {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)).z =
      Optimization.metricProj X
        ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).z -
          diagMul (diagInv (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k)) (g k)) :=
  rfl

theorem diagGradaGrad_x_succ {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)).x =
      β • (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).x +
        (1 - β) • (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)).z :=
  rfl

theorem diagGradaGrad_m_succ {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)).m =
      diagMul (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k)
        ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).x -
          (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)).x) :=
  rfl

theorem diagGradaGradStep_alpha {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (ρ β Ginf Dinf : ℝ) (k : ℕ)
    (g_k : EuclideanSpace ℝ (Fin d)) (st : DiagGradaGradState d) (i : Fin d) :
    (diagGradaGradStep useCapBranch X ρ β Ginf Dinf k g_k st).alpha i =
      diagGradaGradNextAlpha useCapBranch ρ Dinf Ginf k
        (st.alpha i) (st.gamma i) (g_k i) (st.m i) :=
  rfl

theorem diagGradaGradStep_gamma {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (ρ β Ginf Dinf : ℝ) (k : ℕ)
    (g_k : EuclideanSpace ℝ (Fin d)) (st : DiagGradaGradState d) (i : Fin d) :
    (diagGradaGradStep useCapBranch X ρ β Ginf Dinf k g_k st).gamma i =
      diagGradaGradNextGamma useCapBranch ρ Dinf Ginf k
        (st.alpha i) (st.gamma i) (g_k i) (st.m i) :=
  rfl

theorem diagGradaGradRawV_false_succ (ρ Dinf Ginf : ℝ) (k : ℕ)
    (γ_ik g_ik m_prev_ik : ℝ) :
    diagGradaGradRawV false ρ Dinf Ginf (k + 1) γ_ik g_ik m_prev_ik =
      g_ik ^ 2 - ρ * g_ik * m_prev_ik :=
  rfl

theorem diagGradaGradNextAlpha_of_nonneg {useCapBranch : Bool} {ρ Dinf Ginf : ℝ} {k : ℕ}
    {α_ik γ_ik g_ik m_prev_ik : ℝ}
    (h : 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik) :
    diagGradaGradNextAlpha useCapBranch ρ Dinf Ginf k α_ik γ_ik g_ik m_prev_ik =
      α_ik + diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik := by
  simp [diagGradaGradNextAlpha, h]

theorem diagGradaGradNextAlpha_of_neg {useCapBranch : Bool} {ρ Dinf Ginf : ℝ} {k : ℕ}
    {α_ik γ_ik g_ik m_prev_ik : ℝ}
    (h : ¬ 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik) :
    diagGradaGradNextAlpha useCapBranch ρ Dinf Ginf k α_ik γ_ik g_ik m_prev_ik = α_ik := by
  simp [diagGradaGradNextAlpha, h]

theorem diagGradaGradNextGamma_of_nonneg {useCapBranch : Bool} {ρ Dinf Ginf : ℝ} {k : ℕ}
    {α_ik γ_ik g_ik m_prev_ik : ℝ}
    (h : 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik) :
    diagGradaGradNextGamma useCapBranch ρ Dinf Ginf k α_ik γ_ik g_ik m_prev_ik = γ_ik := by
  simp [diagGradaGradNextGamma, h]

theorem diagGradaGradNextGamma_of_neg {useCapBranch : Bool} {ρ Dinf Ginf : ℝ} {k : ℕ}
    {α_ik γ_ik g_ik m_prev_ik : ℝ}
    (h : ¬ 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik) :
    diagGradaGradNextGamma useCapBranch ρ Dinf Ginf k α_ik γ_ik g_ik m_prev_ik =
      min (γ_ik * Real.sqrt (1 - diagGradaGradClipV useCapBranch ρ Dinf Ginf k
        α_ik γ_ik g_ik m_prev_ik / α_ik)) Dinf := by
  simp [diagGradaGradNextGamma, h]

@[simp, grind =]
theorem diagGradaGrad_alpha_one {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g 1).alpha i = Ginf ^ 2 := by
  have h0 : 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf 0 γ₀ (g 0 i) 0 := by
    simp [diagGradaGradRawV, sq_nonneg]
  rw [diagGradaGradGenTraj_succ, diagGradaGradStep_alpha]
  simp only [diagGradaGradGenTraj_zero, PiLp.zero_apply]
  rw [diagGradaGradNextAlpha_of_nonneg h0, diagGradaGradRawV]
  simp

@[simp, grind =]
theorem diagGradaGrad_gamma_one {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g 1).gamma i = γ₀ := by
  have h0 : 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf 0 γ₀ (g 0 i) 0 := by
    simp [diagGradaGradRawV, sq_nonneg]
  rw [diagGradaGradGenTraj_succ, diagGradaGradStep_gamma]
  simp only [diagGradaGradGenTraj_zero, PiLp.zero_apply]
  exact diagGradaGradNextGamma_of_nonneg h0

theorem diagGradaGrad_alpha_mono {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).alpha i ≤
      (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)).alpha i := by
  conv_rhs => rw [diagGradaGradGenTraj_succ, diagGradaGradStep_alpha]
  by_cases hraw : 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf k
      ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).gamma i) (g k i)
      ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).m i)
  · rw [diagGradaGradNextAlpha_of_nonneg hraw]
    linarith
  · rw [diagGradaGradNextAlpha_of_neg hraw]

theorem diagGradaGrad_Ginf_sq_le_alpha_succ {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    Ginf ^ 2 ≤
      (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)).alpha i := by
  induction k with
  | zero => simp
  | succ m ih =>
    exact ih.trans (diagGradaGrad_alpha_mono useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i)

theorem diagGradaGrad_alpha_succ_pos {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (hG : 0 < Ginf) (k : ℕ) (i : Fin d) :
    0 < (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)).alpha i :=
  lt_of_lt_of_le (sq_pos_of_pos hG)
    (diagGradaGrad_Ginf_sq_le_alpha_succ useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k i)

/-- In the negative-increment branch (`rawV < 0` at `k ≥ 1`), the reparameterization radicand
`1 - v_{i,k} / α_{i,k}` is strictly positive whenever `0 < Ginf` and `0 < ρ`. -/
theorem diagGradaGrad_one_sub_div_alpha_pos (useCapBranch : Bool)
    {ρ Dinf Ginf : ℝ} (hρ : 0 < ρ) {k : ℕ} {α_ik γ_ik g_ik m_prev_ik : ℝ}
    (hα : 0 < α_ik)
    (hraw : diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik < 0) :
    0 < 1 - diagGradaGradClipV useCapBranch ρ Dinf Ginf k α_ik γ_ik g_ik m_prev_ik / α_ik := by
  have hk_ne : k ≠ 0 := by
    intro hk
    subst hk
    simp [diagGradaGradRawV] at hraw
    linarith [sq_nonneg Ginf]
  have hnot_cap : ¬ (useCapBranch ∧ γ_ik = Dinf) := by
    intro hcap
    simp [diagGradaGradRawV, hk_ne, hcap] at hraw
    linarith [sq_nonneg g_ik]
  have hraw_eq :
      diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik =
        g_ik ^ 2 - ρ * g_ik * m_prev_ik := by
    simp [diagGradaGradRawV, hk_ne, hnot_cap]
  have hm_ne : m_prev_ik ≠ 0 := by
    intro hm0
    rw [hraw_eq, hm0, mul_zero, sub_zero] at hraw
    linarith [sq_nonneg g_ik]
  have hg_ne : g_ik ≠ 0 := by
    intro hg0
    rw [hraw_eq, hg0] at hraw
    linarith
  have hr_gt : -1 < (ρ * m_prev_ik / g_ik) ^ 2 - 1 := by
    have hpos : 0 < (ρ * m_prev_ik / g_ik) ^ 2 := sq_pos_of_ne_zero (by positivity)
    linarith
  have hclip_eq :
      diagGradaGradClipV useCapBranch ρ Dinf Ginf k α_ik γ_ik g_ik m_prev_ik =
        max (diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik)
          (-((ρ * m_prev_ik / g_ik) ^ 2 - 1) * α_ik) := by
    simp [diagGradaGradClipV, hraw.not_ge]
  rw [hclip_eq]
  have hclip_lt :
      max (diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik)
        (-((ρ * m_prev_ik / g_ik) ^ 2 - 1) * α_ik) < α_ik :=
    max_lt (hraw.trans hα) (by nlinarith)
  have hdiv_lt :
      max (diagGradaGradRawV useCapBranch ρ Dinf Ginf k γ_ik g_ik m_prev_ik)
        (-((ρ * m_prev_ik / g_ik) ^ 2 - 1) * α_ik) / α_ik < 1 :=
    (div_lt_one hα).mpr hclip_lt
  linarith

/-- Under `0 < γ₀ ≤ D_∞`, `0 < G_∞`, and `0 < ρ`, the adaptive numerator `γ_{i,k}` remains in
`[γ₀, D_∞]` and is nondecreasing in `k` for both diagonal GradaGrad variants. -/
theorem diagGradaGrad_gamma_pos_and_le_Dinf {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) {γ₀ ρ Dinf Ginf : ℝ} (β : ℝ)
    (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    γ₀ ≤ (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).gamma i ∧
      (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).gamma i ≤ Dinf ∧
      (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).gamma i ≤
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)).gamma i := by
  induction k with
  | zero =>
    refine ⟨le_rfl, hγD, ?_⟩
    simp
  | succ m ih =>
    rcases ih with ⟨hm_ge, hm_le, hm_mono⟩
    have hm1_ge :
        γ₀ ≤ (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1)).gamma i :=
      hm_ge.trans hm_mono
    have hm1_le :
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1)).gamma i ≤ Dinf := by
      rw [diagGradaGradGenTraj_succ, diagGradaGradStep_gamma]
      by_cases hraw : 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf m
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g m).gamma i) (g m i)
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g m).m i)
      · rw [diagGradaGradNextGamma_of_nonneg hraw]
        exact hm_le
      · rw [diagGradaGradNextGamma_of_neg hraw]
        exact min_le_right _ _
    refine ⟨hm1_ge, hm1_le, ?_⟩
    conv_rhs => rw [diagGradaGradGenTraj_succ, diagGradaGradStep_gamma]
    set st := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1)
    by_cases hraw : 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf (m + 1)
        (st.gamma i) (g (m + 1) i) (st.m i)
    · rw [diagGradaGradNextGamma_of_nonneg hraw]
    · rw [diagGradaGradNextGamma_of_neg hraw]
      refine le_min ?_ hm1_le
      have hα_pos : 0 < st.alpha i :=
        diagGradaGrad_alpha_succ_pos useCapBranch X γ₀ ρ β Ginf Dinf x₀ g hG m i
      have hraw_lt :
          diagGradaGradRawV useCapBranch ρ Dinf Ginf (m + 1) (st.gamma i) (g (m + 1) i) (st.m i) <
            0 := lt_of_not_ge hraw
      have hrad_pos : 0 < 1 - diagGradaGradClipV useCapBranch ρ Dinf Ginf (m + 1)
          (st.alpha i) (st.gamma i) (g (m + 1) i) (st.m i) / st.alpha i :=
        diagGradaGrad_one_sub_div_alpha_pos useCapBranch hρ hα_pos hraw_lt
      have hnot_cap : ¬ (useCapBranch ∧ st.gamma i = Dinf) := by
        intro hcap
        simp [diagGradaGradRawV, hcap] at hraw_lt
        linarith [sq_nonneg (g (m + 1) i)]
      have hraw_eq :
          diagGradaGradRawV useCapBranch ρ Dinf Ginf (m + 1) (st.gamma i) (g (m + 1) i) (st.m i) =
            g (m + 1) i ^ 2 - ρ * g (m + 1) i * st.m i := by
        simp [diagGradaGradRawV, hnot_cap]
      have hg_sq_lt : g (m + 1) i ^ 2 < ρ * g (m + 1) i * st.m i := by linarith
      have hg_ne : g (m + 1) i ≠ 0 := by
        intro hg0
        rw [hg0] at hg_sq_lt
        linarith
      have hg_sq_pos : 0 < g (m + 1) i ^ 2 := sq_pos_of_ne_zero hg_ne
      have hr_pos : 0 < (ρ * st.m i / g (m + 1) i) ^ 2 - 1 := by
        have hsq_gt : (g (m + 1) i ^ 2) ^ 2 < (ρ * g (m + 1) i * st.m i) ^ 2 :=
          pow_lt_pow_left₀ hg_sq_lt (sq_nonneg _) (by norm_num)
        have hdiv_gt : 1 < (ρ * st.m i / g (m + 1) i) ^ 2 := by
          have h1 : (ρ * st.m i / g (m + 1) i) ^ 2 =
              (ρ * g (m + 1) i * st.m i) ^ 2 / (g (m + 1) i ^ 2) ^ 2 := by
            field_simp [hg_ne]
          rw [h1, one_lt_div (sq_pos_of_pos hg_sq_pos)]
          exact hsq_gt
        linarith
      have hv_nonpos :
          diagGradaGradClipV useCapBranch ρ Dinf Ginf (m + 1)
            (st.alpha i) (st.gamma i) (g (m + 1) i) (st.m i) ≤ 0 := by
        simp only [diagGradaGradClipV, hraw_lt.not_ge, ↓reduceIte]
        exact max_le hraw_lt.le (by nlinarith)
      have hdiv_nonpos :
          diagGradaGradClipV useCapBranch ρ Dinf Ginf (m + 1)
            (st.alpha i) (st.gamma i) (g (m + 1) i) (st.m i) / st.alpha i ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hv_nonpos hα_pos.le
      have hsqrt_ge_one :
          1 ≤ Real.sqrt (1 - diagGradaGradClipV useCapBranch ρ Dinf Ginf (m + 1)
            (st.alpha i) (st.gamma i) (g (m + 1) i) (st.m i) / st.alpha i) :=
        Real.one_le_sqrt.mpr (by linarith)
      exact le_mul_of_one_le_right (hγ₀.le.trans hm1_ge) hsqrt_ge_one

/-- Under `0 < γ₀ ≤ D_∞`, `0 < ρ`, and `0 < G_∞`, every effective diagonal weight
`A_{i,k+1} = √(α_{i,k+1}) / γ_{i,k+1}` is strictly positive. -/
theorem diagGradaGrad_A_pos {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) {γ₀ ρ Dinf Ginf : ℝ} (β : ℝ)
    (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    0 < diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k i := by
  have hα := diagGradaGrad_alpha_succ_pos useCapBranch X γ₀ ρ β Ginf Dinf x₀ g hG k i
  have hγ := (diagGradaGrad_gamma_pos_and_le_Dinf useCapBranch X β hγ₀ hγD hρ hG x₀ g (k + 1) i).1
  exact div_pos (Real.sqrt_pos.mpr hα) (hγ₀.trans_le hγ)

/-- When `X` is nonempty, closed, and convex, `x₀ ∈ X`, and `β ∈ [0, 1)`, both `z_k` and `x_k`
remain in `X` at every step `k`. -/
theorem diagGradaGrad_z_and_x_mem {d : ℕ} (useCapBranch : Bool)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (γ₀ ρ : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (Ginf Dinf : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).z ∈ X ∧
      (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).x ∈ X := by
  induction k with
  | zero => exact ⟨hx₀, hx₀⟩
  | succ m ih =>
    have hz : (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1)).z ∈ X := by
      rw [diagGradaGrad_z_succ]
      exact Optimization.metricProj_mem hne hclosed hconv _
    have hx : (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1)).x ∈ X := by
      rw [diagGradaGrad_x_succ]
      exact hconv ih.2 hz hβ0 (sub_nonneg.mpr hβ1.le) (add_sub_cancel β 1)
    exact ⟨hz, hx⟩

theorem diagGradaGrad_z_mem {d : ℕ} (useCapBranch : Bool)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (γ₀ ρ : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (Ginf Dinf : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).z ∈ X :=
  (diagGradaGrad_z_and_x_mem useCapBranch hne hclosed hconv γ₀ ρ hβ0 hβ1 Ginf Dinf hx₀ g k).1

theorem diagGradaGrad_x_mem {d : ℕ} (useCapBranch : Bool)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (γ₀ ρ : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (Ginf Dinf : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k).x ∈ X :=
  (diagGradaGrad_z_and_x_mem useCapBranch hne hclosed hconv γ₀ ρ hβ0 hβ1 Ginf Dinf hx₀ g k).2

private lemma abs_metricProj_real_sub_le {Ω : Set ℝ} {x : ℝ} (hx : x ∈ Ω) (y : ℝ) :
    |Optimization.metricProj Ω y - x| ≤ |y - x| := by
  have hlip := (Optimization.lipschitzWith_one_metricProj Ω).dist_le_mul y x
  rw [Optimization.metricProj_eq_self hx] at hlip
  simpa [Real.dist_eq] using hlip

private lemma diagGradaGrad_ratio_A_le {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) {γ₀ ρ Dinf Ginf : ℝ} (β : ℝ)
    (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1) i /
        diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k i ≤
      Real.sqrt
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 2)).alpha i) /
        Real.sqrt
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)).alpha i) := by
  set st1 := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)
  set st2 := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 2)
  have hα1_pos : 0 < st1.alpha i :=
    diagGradaGrad_alpha_succ_pos useCapBranch X γ₀ ρ β Ginf Dinf x₀ g hG k i
  have hα2_pos : 0 < st2.alpha i :=
    diagGradaGrad_alpha_succ_pos useCapBranch X γ₀ ρ β Ginf Dinf x₀ g hG (k + 1) i
  have hγ1_pos : 0 < st1.gamma i := hγ₀.trans_le
    (diagGradaGrad_gamma_pos_and_le_Dinf useCapBranch X β hγ₀ hγD hρ hG x₀ g (k + 1) i).1
  have hγ2_pos : 0 < st2.gamma i := hγ₀.trans_le
    (diagGradaGrad_gamma_pos_and_le_Dinf useCapBranch X β hγ₀ hγD hρ hG x₀ g (k + 2) i).1
  have hA1 : diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k i =
      Real.sqrt (st1.alpha i) / st1.gamma i := rfl
  have hA2 : diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1) i =
      Real.sqrt (st2.alpha i) / st2.gamma i := rfl
  rw [hA1, hA2]
  by_cases hraw : 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf (k + 1)
      (st1.gamma i) (g (k + 1) i) (st1.m i)
  · have hγ_eq : st2.gamma i = st1.gamma i := by
      dsimp only [st2]
      rw [diagGradaGradGenTraj_succ, diagGradaGradStep_gamma, diagGradaGradNextGamma_of_nonneg hraw]
    rw [hγ_eq]
    have hdiv : (Real.sqrt (st2.alpha i) / st1.gamma i) / (Real.sqrt (st1.alpha i) / st1.gamma i) =
        Real.sqrt (st2.alpha i) / Real.sqrt (st1.alpha i) := by
      field_simp [hγ1_pos.ne']
    rw [hdiv]
  · have hα_eq : st2.alpha i = st1.alpha i := by
      dsimp only [st2]
      rw [diagGradaGradGenTraj_succ, diagGradaGradStep_alpha, diagGradaGradNextAlpha_of_neg hraw]
    have hγ_le : st1.gamma i ≤ st2.gamma i :=
      (diagGradaGrad_gamma_pos_and_le_Dinf useCapBranch X β hγ₀ hγD hρ hG x₀ g (k + 1) i).2.2
    rw [hα_eq, div_self (Real.sqrt_pos.mpr hα1_pos).ne']
    rw [div_le_one (div_pos (Real.sqrt_pos.mpr hα1_pos) hγ1_pos)]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hγ1_pos hγ_le

private lemma diagGradaGrad_abs_m_step_le {d : ℕ} (useCapBranch : Bool)
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {γ₀ ρ β Dinf Ginf : ℝ} (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Optimization.productSet Ω)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    |(diagGradaGradGenTraj useCapBranch (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g
        (k + 2)).m i| ≤
      β * (diagGradaGradA useCapBranch (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g (k + 1) i /
        diagGradaGradA useCapBranch (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g k i) *
        |(diagGradaGradGenTraj useCapBranch (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g
          (k + 1)).m i| +
      (1 - β) * |g (k + 1) i| := by
  set X := Optimization.productSet Ω
  set st0 := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k
  set st1 := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1)
  set st2 := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 2)
  set A0 := diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k i
  set A1 := diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1) i
  have hA0_pos : 0 < A0 := diagGradaGrad_A_pos useCapBranch X β hγ₀ hγD hρ hG x₀ g k i
  have hA1_pos : 0 < A1 := diagGradaGrad_A_pos useCapBranch X β hγ₀ hγD hρ hG x₀ g (k + 1) i
  have hx1_mem : st1.x ∈ X := diagGradaGrad_x_mem useCapBranch
    (Optimization.nonempty_productSet_iff.mpr hne) (Optimization.isClosed_productSet hclosed)
    (Optimization.convex_productSet hconv) γ₀ ρ hβ0 hβ1 Ginf Dinf hx₀ g (k + 1)
  have hz2_eq : st2.z i = Optimization.metricProj (Ω i) (st1.z i - g (k + 1) i / A1) := by
    change (Optimization.metricProj X (st1.z - diagMul (diagInv (diagGradaGradA useCapBranch X
      γ₀ ρ β Ginf Dinf x₀ g (k + 1))) (g (k + 1)))) i = _
    rw [Optimization.metricProj_productSet hne hclosed hconv]
    simp [A1, div_eq_inv_mul]
  have hz2_dist : |st2.z i - st1.x i| ≤ |st1.z i - st1.x i| + |g (k + 1) i| / A1 := by
    rw [hz2_eq]
    have h1 := abs_metricProj_real_sub_le (hx1_mem i) (st1.z i - g (k + 1) i / A1)
    have h2 : |st1.z i - g (k + 1) i / A1 - st1.x i| ≤
        |st1.z i - st1.x i| + |g (k + 1) i| / A1 := by
      rw [show st1.z i - g (k + 1) i / A1 - st1.x i =
        (st1.z i - st1.x i) - g (k + 1) i / A1 by ring]
      calc |(st1.z i - st1.x i) - g (k + 1) i / A1|
          ≤ |st1.z i - st1.x i| + |g (k + 1) i / A1| := abs_sub _ _
        _ = |st1.z i - st1.x i| + |g (k + 1) i| / A1 := by
          rw [abs_div, abs_of_pos hA1_pos]
    exact h1.trans h2
  have hm2_eq : st2.m i = (1 - β) * A1 * (st1.x i - st2.z i) := by
    have hx2 : st2.x i = β * st1.x i + (1 - β) * st2.z i := by
      change (β • st1.x + (1 - β) • st2.z) i = _; simp
    have hm2 : st2.m i = A1 * (st1.x i - st2.x i) := by
      change diagMul (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (k + 1))
        (st1.x - st2.x) i = _; simp [A1]
    rw [hm2, hx2]
    ring
  have hm1_eq : (1 - β) * (st1.z i - st1.x i) = -(β * (st1.m i / A0)) := by
    have hx1 : st1.x i = β * st0.x i + (1 - β) * st1.z i := by
      change (β • st0.x + (1 - β) • st1.z) i = _; simp
    have hm1 : st1.m i = A0 * (st0.x i - st1.x i) := by
      change diagMul (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g k)
        (st0.x - st1.x) i = _; simp [A0]
    rw [hm1]
    have hdiv : A0 * (st0.x i - st1.x i) / A0 = st0.x i - st1.x i := by
      field_simp [hA0_pos.ne']
    rw [hdiv, hx1]
    ring
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  calc |st2.m i|
      = |(1 - β) * A1 * (st1.x i - st2.z i)| := by rw [hm2_eq]
    _ = (1 - β) * A1 * |st2.z i - st1.x i| := by
      rw [abs_mul, abs_mul, abs_of_pos h1β_pos, abs_of_pos hA1_pos, abs_sub_comm]
    _ ≤ (1 - β) * A1 * (|st1.z i - st1.x i| + |g (k + 1) i| / A1) :=
      mul_le_mul_of_nonneg_left hz2_dist (mul_nonneg h1β_pos.le hA1_pos.le)
    _ = A1 * ((1 - β) * |st1.z i - st1.x i|) + (1 - β) * |g (k + 1) i| := by
      field_simp [hA1_pos.ne']
    _ = A1 * |(1 - β) * (st1.z i - st1.x i)| + (1 - β) * |g (k + 1) i| := by
      rw [abs_mul, abs_of_pos h1β_pos]
    _ = A1 * |-(β * (st1.m i / A0))| + (1 - β) * |g (k + 1) i| := by rw [hm1_eq]
    _ = β * (A1 / A0) * |st1.m i| + (1 - β) * |g (k + 1) i| := by
      rw [abs_neg, abs_mul, abs_div, abs_of_nonneg hβ0, abs_of_pos hA0_pos]
      ring

/-- Normalized momentum invariant on separable closed convex sets `X = productSet Ω`:
when `‖g_t‖_∞ ≤ G_∞` for `t ≤ k`, `|m_{i,k}| ≤ √(α_{i,k+1})` at every step `k` and coordinate
`i`. -/
theorem diagGradaGrad_m_sq_le_alpha_succ {d : ℕ} (useCapBranch : Bool)
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {γ₀ ρ β Dinf Ginf : ℝ} (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Optimization.productSet Ω)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d)
    (hg : ∀ t ≤ k, |g t i| ≤ Ginf) :
    |(diagGradaGradGenTraj useCapBranch (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g
        (k + 1)).m i| ≤
      Real.sqrt ((diagGradaGradGenTraj useCapBranch (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf
        x₀ g (k + 1)).alpha i) := by
  set X := Optimization.productSet Ω
  induction k with
  | zero =>
    set st1 := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g 1
    set A0 := diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g 0 i
    have hA0_pos : 0 < A0 := diagGradaGrad_A_pos useCapBranch X β hγ₀ hγD hρ hG x₀ g 0 i
    have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
    have hz1_eq : st1.z i = Optimization.metricProj (Ω i) (x₀ i - g 0 i / A0) := by
      change (Optimization.metricProj X (x₀ - diagMul (diagInv (diagGradaGradA useCapBranch X
        γ₀ ρ β Ginf Dinf x₀ g 0)) (g 0))) i = _
      rw [Optimization.metricProj_productSet hne hclosed hconv]
      simp [A0, div_eq_inv_mul]
    have hz1_dist : |st1.z i - x₀ i| ≤ |g 0 i| / A0 := by
      rw [hz1_eq]
      have h1 := abs_metricProj_real_sub_le (hx₀ i) (x₀ i - g 0 i / A0)
      simpa [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hA0_pos] using h1
    have hm1_eq : st1.m i = (1 - β) * A0 * (x₀ i - st1.z i) := by
      have hx1 : st1.x i = β * x₀ i + (1 - β) * st1.z i := by
        change (β • x₀ + (1 - β) • st1.z) i = _; simp
      have hm1 : st1.m i = A0 * (x₀ i - st1.x i) := by
        change diagMul (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g 0)
          (x₀ - st1.x) i = _; simp [A0]
      rw [hm1, hx1]
      ring
    rw [diagGradaGrad_alpha_one, Real.sqrt_sq hG.le]
    calc |st1.m i|
        = (1 - β) * A0 * |st1.z i - x₀ i| := by
          rw [hm1_eq, abs_mul, abs_mul, abs_of_pos h1β_pos, abs_of_pos hA0_pos, abs_sub_comm]
      _ ≤ (1 - β) * A0 * (|g 0 i| / A0) :=
          mul_le_mul_of_nonneg_left hz1_dist (mul_nonneg h1β_pos.le hA0_pos.le)
      _ = (1 - β) * |g 0 i| := by field_simp [hA0_pos.ne']
      _ ≤ 1 * Ginf := mul_le_mul (by linarith) (hg 0 le_rfl) (abs_nonneg _) zero_le_one
      _ = Ginf := one_mul Ginf
  | succ m ih =>
    have ih' := ih fun t ht ↦ hg t (Nat.le_succ_of_le ht)
    set st1 := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1)
    set st2 := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 2)
    have hα1_pos : 0 < st1.alpha i :=
      diagGradaGrad_alpha_succ_pos useCapBranch X γ₀ ρ β Ginf Dinf x₀ g hG m i
    have hsq1_pos : 0 < Real.sqrt (st1.alpha i) := Real.sqrt_pos.mpr hα1_pos
    have hstep := diagGradaGrad_abs_m_step_le useCapBranch hne hclosed hconv hγ₀ hγD hρ hG
      hβ0 hβ1 hx₀ g m i
    have hratio := diagGradaGrad_ratio_A_le useCapBranch X β hγ₀ hγD hρ hG x₀ g m i
    have hg_le : |g (m + 1) i| ≤ Real.sqrt (st2.alpha i) := by
      have hG_le : Ginf ^ 2 ≤ st2.alpha i :=
        diagGradaGrad_Ginf_sq_le_alpha_succ useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i
      exact (hg (m + 1) le_rfl).trans (Real.le_sqrt_of_sq_le hG_le)
    calc |st2.m i|
        ≤ β * (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i /
            diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g m i) * |st1.m i| +
            (1 - β) * |g (m + 1) i| := hstep
      _ ≤ β * (Real.sqrt (st2.alpha i) / Real.sqrt (st1.alpha i)) * Real.sqrt (st1.alpha i) +
            (1 - β) * Real.sqrt (st2.alpha i) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hg_le (sub_nonneg.mpr hβ1.le))
          have h1 : β * (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i /
              diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ g m i) ≤
              β * (Real.sqrt (st2.alpha i) / Real.sqrt (st1.alpha i)) :=
            mul_le_mul_of_nonneg_left hratio hβ0
          exact mul_le_mul h1 ih' (abs_nonneg _)
            (mul_nonneg hβ0 (div_nonneg (Real.sqrt_nonneg _) hsq1_pos.le))
      _ = Real.sqrt (st2.alpha i) := by
          field_simp [hsq1_pos.ne']
          ring

/-- Uniform momentum bound for the repaired diagonal GradaGrad trajectory (`useCapBranch = false`):
on separable closed convex sets `X = productSet Ω`, `|m_{i,k}| ≤ ((1 + β ρ / 2) / (1 - β)) G_∞`.
-/
theorem diagGradaGrad_abs_m_le_of_not_cap {d : ℕ}
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {γ₀ ρ β Dinf Ginf : ℝ} (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Optimization.productSet Ω)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d)
    (hg : ∀ t ≤ k, |g t i| ≤ Ginf) :
    |(diagGradaGradTraj (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g (k + 1)).m i| ≤
      ((1 + β * ρ / 2) / (1 - β)) * Ginf := by
  set X := Optimization.productSet Ω
  set M := ((1 + β * ρ / 2) / (1 - β)) * Ginf
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hM_nn : 0 ≤ M := by positivity
  induction k with
  | zero =>
    have h0 := diagGradaGrad_m_sq_le_alpha_succ false hne hclosed hconv hγ₀ hγD hρ hG
      hβ0 hβ1 hx₀ g 0 i hg
    rw [diagGradaGrad_alpha_one, Real.sqrt_sq hG.le] at h0
    have hle : Ginf ≤ M := by
      calc Ginf = 1 * Ginf := (one_mul Ginf).symm
        _ ≤ ((1 + β * ρ / 2) / (1 - β)) * Ginf :=
          mul_le_mul_of_nonneg_right ((one_le_div h1β_pos).mpr (by nlinarith)) hG.le
    exact h0.trans hle
  | succ m ih =>
    have ih' := ih fun t ht ↦ hg t (Nat.le_succ_of_le ht)
    set st1 := diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ g (m + 1)
    set st2 := diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ g (m + 2)
    set A0 := diagGradaGradA false X γ₀ ρ β Ginf Dinf x₀ g m i
    set A1 := diagGradaGradA false X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i
    have hA0_pos : 0 < A0 := diagGradaGrad_A_pos false X β hγ₀ hγD hρ hG x₀ g m i
    have hA1_pos : 0 < A1 := diagGradaGrad_A_pos false X β hγ₀ hγD hρ hG x₀ g (m + 1) i
    have hstep := diagGradaGrad_abs_m_step_le false hne hclosed hconv hγ₀ hγD hρ hG
      hβ0 hβ1 hx₀ g m i
    have hprod_le : (A1 / A0) * |st1.m i| ≤ M + (ρ / 2 + 1) * Ginf := by
      by_cases hraw : 0 ≤ diagGradaGradRawV false ρ Dinf Ginf (m + 1)
          (st1.gamma i) (g (m + 1) i) (st1.m i)
      · have hα1_pos : 0 < st1.alpha i :=
          diagGradaGrad_alpha_succ_pos false X γ₀ ρ β Ginf Dinf x₀ g hG m i
        have hγ_eq : st2.gamma i = st1.gamma i := by
          dsimp only [st2]
          rw [diagGradaGradTraj_succ, diagGradaGradStep_gamma,
            diagGradaGradNextGamma_of_nonneg hraw]
        have hγ1_pos : 0 < st1.gamma i := hγ₀.trans_le
          (diagGradaGrad_gamma_pos_and_le_Dinf false X β hγ₀ hγD hρ hG x₀ g (m + 1) i).1
        have hα2_eq :
            st2.alpha i = st1.alpha i + (g (m + 1) i ^ 2 - ρ * g (m + 1) i * st1.m i) := by
          dsimp only [st2]
          rw [diagGradaGradTraj_succ, diagGradaGradStep_alpha,
            diagGradaGradNextAlpha_of_nonneg hraw, diagGradaGradRawV_false_succ]
        have hm_sq : st1.m i ^ 2 ≤ st1.alpha i := by
          have hm_le : |st1.m i| ≤ Real.sqrt (st1.alpha i) :=
            diagGradaGrad_m_sq_le_alpha_succ false hne hclosed hconv hγ₀ hγD hρ hG
              hβ0 hβ1 hx₀ g m i (fun t ht ↦ hg t (Nat.le_succ_of_le ht))
          rw [← abs_of_nonneg (Real.sqrt_nonneg (st1.alpha i))] at hm_le
          exact (sq_le_sq.mpr hm_le).trans_eq (Real.sq_sqrt hα1_pos.le)
        have hA_ratio : A1 / A0 = Real.sqrt (st2.alpha i) / Real.sqrt (st1.alpha i) := by
          have h1 : A0 = Real.sqrt (st1.alpha i) / st1.gamma i := rfl
          have h2 : A1 = Real.sqrt (st2.alpha i) / st2.gamma i := rfl
          rw [h1, h2, hγ_eq]
          field_simp [hγ1_pos.ne']
        have hsq_bound : ((A1 / A0) * |st1.m i|) ^ 2 ≤ (M + (ρ / 2 + 1) * Ginf) ^ 2 := by
          rw [hA_ratio, mul_pow, div_pow, Real.sq_sqrt (hα1_pos.le.trans (diagGradaGrad_alpha_mono
            false X γ₀ ρ β Ginf Dinf x₀ g (m + 1) i)), Real.sq_sqrt hα1_pos.le, sq_abs, hα2_eq]
          have hv_nn : 0 ≤ g (m + 1) i ^ 2 - ρ * g (m + 1) i * st1.m i := by
            simpa [diagGradaGradRawV] using hraw
          have hfrac_le : (g (m + 1) i ^ 2 - ρ * g (m + 1) i * st1.m i) *
              (st1.m i ^ 2 / st1.alpha i) ≤ g (m + 1) i ^ 2 - ρ * g (m + 1) i * st1.m i :=
            mul_le_of_le_one_right hv_nn ((div_le_one hα1_pos).mpr hm_sq)
          have h_eq : (st1.alpha i + (g (m + 1) i ^ 2 - ρ * g (m + 1) i * st1.m i)) / st1.alpha i *
              st1.m i ^ 2 = st1.m i ^ 2 + (g (m + 1) i ^ 2 - ρ * g (m + 1) i * st1.m i) *
              (st1.m i ^ 2 / st1.alpha i) := by
            field_simp [hα1_pos.ne']
          have hg1 : |g (m + 1) i| ≤ Ginf := hg (m + 1) le_rfl
          have hg_sq : g (m + 1) i ^ 2 ≤ Ginf ^ 2 :=
            sq_le_sq.mpr (by simpa [abs_of_pos hG] using hg1)
          have hcross : -(ρ * g (m + 1) i * st1.m i) ≤ ρ * Ginf * M := by
            calc -(ρ * g (m + 1) i * st1.m i)
                ≤ |-(ρ * g (m + 1) i * st1.m i)| := le_abs_self _
              _ = ρ * |g (m + 1) i| * |st1.m i| := by
                rw [abs_neg, abs_mul, abs_mul, abs_of_pos hρ]
              _ ≤ ρ * Ginf * M := by
                gcongr
          have hm1_sq : st1.m i ^ 2 ≤ M ^ 2 :=
            sq_le_sq.mpr (by simpa [abs_of_nonneg hM_nn] using ih')
          rw [h_eq]
          nlinarith [sq_nonneg ρ, sq_nonneg Ginf]
        have hrhs_nn : 0 ≤ M + (ρ / 2 + 1) * Ginf := by positivity
        exact (abs_le_of_sq_le_sq' hsq_bound hrhs_nn).2
      · have hratio := diagGradaGrad_ratio_A_le false X β hγ₀ hγD hρ hG x₀ g m i
        have hα_eq : st2.alpha i = st1.alpha i := by
          dsimp only [st2]
          rw [diagGradaGradTraj_succ, diagGradaGradStep_alpha, diagGradaGradNextAlpha_of_neg hraw]
        have hα1_pos : 0 < st1.alpha i :=
          diagGradaGrad_alpha_succ_pos false X γ₀ ρ β Ginf Dinf x₀ g hG m i
        dsimp only [st1, st2] at hα_eq
        dsimp only [st1] at hα1_pos
        rw [hα_eq, div_self (Real.sqrt_pos.mpr hα1_pos).ne'] at hratio
        calc (A1 / A0) * |st1.m i|
            ≤ 1 * |st1.m i| := mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
          _ = |st1.m i| := one_mul _
          _ ≤ M := ih'
          _ ≤ M + (ρ / 2 + 1) * Ginf := by linarith [show 0 ≤ (ρ / 2 + 1) * Ginf by positivity]
    calc |st2.m i|
        ≤ β * (A1 / A0) * |st1.m i| + (1 - β) * |g (m + 1) i| := hstep
      _ = β * ((A1 / A0) * |st1.m i|) + (1 - β) * |g (m + 1) i| := by ring
      _ ≤ β * (M + (ρ / 2 + 1) * Ginf) + (1 - β) * Ginf :=
          add_le_add (mul_le_mul_of_nonneg_left hprod_le hβ0)
            (mul_le_mul_of_nonneg_left (hg (m + 1) le_rfl) h1β_pos.le)
      _ = M := by
          dsimp only [M]
          field_simp [h1β_pos.ne']
          ring

/-- Linear-in-`n` upper bound on the accumulator `α_{i,n+1}` for the repaired diagonal GradaGrad
trajectory (`useCapBranch = false`). -/
theorem diagGradaGrad_alpha_le_of_not_cap {d : ℕ}
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {γ₀ ρ β Dinf Ginf : ℝ} (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Optimization.productSet Ω)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin d)
    (hg : ∀ t ≤ n, |g t i| ≤ Ginf) :
    (diagGradaGradTraj (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀ g (n + 1)).alpha i ≤
      (1 + ρ * ((1 + β * ρ / 2) / (1 - β))) * (n + 1) * Ginf ^ 2 := by
  set X := Optimization.productSet Ω
  set C := 1 + ρ * ((1 + β * ρ / 2) / (1 - β))
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hC_ge_one : 1 ≤ C := by
    dsimp only [C]
    have hnn : 0 ≤ ρ * ((1 + β * ρ / 2) / (1 - β)) := by positivity
    linarith
  induction n with
  | zero =>
    rw [diagGradaGrad_alpha_one]
    simp only [CharP.cast_eq_zero, zero_add, mul_one]
    exact le_mul_of_one_le_left (sq_nonneg Ginf) hC_ge_one
  | succ m ih =>
    have ih' := ih fun t ht ↦ hg t (Nat.le_succ_of_le ht)
    set st1 := diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ g (m + 1)
    set st2 := diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ g (m + 2)
    have hstep_le : st2.alpha i ≤ st1.alpha i + C * Ginf ^ 2 := by
      by_cases hraw : 0 ≤ diagGradaGradRawV false ρ Dinf Ginf (m + 1)
          (st1.gamma i) (g (m + 1) i) (st1.m i)
      · have hα_eq : st2.alpha i = st1.alpha i + (g (m + 1) i ^ 2 - ρ * g (m + 1) i * st1.m i) := by
          dsimp only [st2]
          rw [diagGradaGradTraj_succ, diagGradaGradStep_alpha,
            diagGradaGradNextAlpha_of_nonneg hraw, diagGradaGradRawV_false_succ]
        have hm_le : |st1.m i| ≤ ((1 + β * ρ / 2) / (1 - β)) * Ginf :=
          diagGradaGrad_abs_m_le_of_not_cap hne hclosed hconv hγ₀ hγD hρ hG
            hβ0 hβ1 hx₀ g m i (fun t ht ↦ hg t (Nat.le_succ_of_le ht))
        have hg_le : |g (m + 1) i| ≤ Ginf := hg (m + 1) le_rfl
        have hg_sq : g (m + 1) i ^ 2 ≤ Ginf ^ 2 :=
          sq_le_sq.mpr (by simpa [abs_of_pos hG] using hg_le)
        have hcross : -(ρ * g (m + 1) i * st1.m i) ≤
            ρ * (((1 + β * ρ / 2) / (1 - β)) * Ginf) * Ginf := by
          calc -(ρ * g (m + 1) i * st1.m i)
              ≤ |-(ρ * g (m + 1) i * st1.m i)| := le_abs_self _
            _ = ρ * |st1.m i| * |g (m + 1) i| := by
              rw [abs_neg, abs_mul, abs_mul, abs_of_pos hρ]; ring
            _ ≤ ρ * (((1 + β * ρ / 2) / (1 - β)) * Ginf) * Ginf := by gcongr
        rw [hα_eq]
        dsimp only [C]
        linarith
      · have hα_eq : st2.alpha i = st1.alpha i := by
          dsimp only [st2]
          rw [diagGradaGradTraj_succ, diagGradaGradStep_alpha, diagGradaGradNextAlpha_of_neg hraw]
        rw [hα_eq]
        have hCG : 0 ≤ C * Ginf ^ 2 := mul_nonneg (zero_le_one.trans hC_ge_one) (sq_nonneg Ginf)
        linarith
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- When consecutive gradient and momentum coordinates are non-negatively correlated
(`0 ≤ g_{t,i} m_{t-1,i}` for `1 ≤ t ≤ n`) and `|g_{t,i}| ≤ G_∞`, the accumulator satisfies
the Appendix A.3 bound `α_{i,n+1} ≤ (n + 1) G_∞²` for both diagonal GradaGrad variants. -/
theorem diagGradaGrad_alpha_le_paper_of_nonneg_prod {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) {γ₀ ρ β Dinf Ginf : ℝ} (hρ : 0 < ρ) (hG : 0 < Ginf)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin d)
    (hg : ∀ t ≤ n, |g t i| ≤ Ginf)
    (hprod : ∀ t ∈ Finset.Icc 1 n,
      0 ≤ g t i * (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g t).m i) :
    (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (n + 1)).alpha i ≤
      ((n : ℝ) + 1) * Ginf ^ 2 := by
  induction n with
  | zero =>
    rw [diagGradaGrad_alpha_one]
    simp
  | succ m ih =>
    have ih' := ih (fun t ht ↦ hg t (Nat.le_succ_of_le ht))
      (fun t ht ↦ hprod t (Finset.Icc_subset_Icc_right (Nat.le_succ m) ht))
    set st1 := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 1)
    set st2 := diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ g (m + 2)
    have hstep_le : st2.alpha i ≤ st1.alpha i + Ginf ^ 2 := by
      by_cases hraw : 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf (m + 1)
          (st1.gamma i) (g (m + 1) i) (st1.m i)
      · have hα_eq : st2.alpha i = st1.alpha i +
            diagGradaGradRawV useCapBranch ρ Dinf Ginf (m + 1)
              (st1.gamma i) (g (m + 1) i) (st1.m i) := by
          dsimp only [st2]
          rw [diagGradaGradGenTraj_succ, diagGradaGradStep_alpha,
            diagGradaGradNextAlpha_of_nonneg hraw]
        have hg_sq : g (m + 1) i ^ 2 ≤ Ginf ^ 2 :=
          sq_le_sq.mpr (by simpa [abs_of_pos hG] using hg (m + 1) le_rfl)
        have hraw_le : diagGradaGradRawV useCapBranch ρ Dinf Ginf (m + 1)
            (st1.gamma i) (g (m + 1) i) (st1.m i) ≤ Ginf ^ 2 := by
          rw [diagGradaGradRawV_def]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          split_ifs
          · exact hg_sq
          · have hprod_m : 0 ≤ g (m + 1) i * st1.m i :=
              hprod (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩)
            have hρprod : 0 ≤ ρ * g (m + 1) i * st1.m i := by
              rw [mul_assoc]
              exact mul_nonneg hρ.le hprod_m
            linarith
        rw [hα_eq]
        linarith
      · have hα_eq : st2.alpha i = st1.alpha i := by
          dsimp only [st2]
          rw [diagGradaGradGenTraj_succ, diagGradaGradStep_alpha,
            diagGradaGradNextAlpha_of_neg hraw]
        rw [hα_eq]
        linarith [sq_nonneg Ginf]
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast]
    linarith

end DiagGradaGrad

end Papers.arxiv_2206_06900
