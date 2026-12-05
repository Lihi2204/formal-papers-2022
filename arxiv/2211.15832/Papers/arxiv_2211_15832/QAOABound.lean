module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunok Bae, Soojoon Lee, "Recursive QAOA
   outperforms the original QAOA for the MAX-CUT problem on complete graphs", arXiv:2211.15832,
   https://arxiv.org/abs/2211.15832, DOI: https://doi.org/10.1007/s11128-024-04286-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Analytic Upper Bound for Level-1 QAOA on Complete Graphs `K_{2n}`

This module formalizes the analytic optimization and positivity proofs from Section 4
(`main.tex:298-433`) and Appendix A (`main.tex:464-540`) of Eunok Bae and Soojoon Lee,
"Recursive QAOA outperforms the original QAOA for the MAX-CUT problem on complete graphs"
(`arXiv:2211.15832`):

- The per-edge QAOA₁ surplus function `edgeSurplus n γ β` (`f(γ, β)` in `main.tex:300`) and its
  exact maximum over `β`, `edgeSurplusMaxBeta n γ` (`f(γ)` in `main.tex:343-345`), proved globally
  via Cauchy–Schwarz and unit-circle argument without dividing by `1 - cos^{2n-2}(2γ)`.
- Existence of a global maximizer `(γ*, β*)` and strict positivity `0 < edgeSurplus n γ* β*` for
  every `n ≥ 1`.
- The auxiliary polynomial `auxPolyG n t` (`g(t)` in `main.tex:429`, `main.tex:468`) and the exact
  equivalence `edgeSurplusMaxBeta n γ < 1 / (4n - 1) ↔ 0 < auxPolyG n (cos γ ^ 2)`.
- Appendix A's derivative/critical-point proof that `0 < auxPolyG n t` on `[0, 1]` for all `n ≥ 4`,
  together with direct polynomial verification for `n = 2, 3`, yielding the sharp ratio upper bound
  `< 1 - 1 / (2n(4n - 1)) < 1 - 1 / (8n^2) < 1`.
-/

public section

namespace Papers.arxiv_2211_15832

open Real

/-! ### Edge Surplus Function `f(γ, β)` and Exact Maximization over `β` -/

/-- The per-edge level-1 QAOA surplus `f(γ, β) = ⟨C_{ij}⟩ - 1/2` on `K_{2n}`
(`main.tex:300`):
`f(γ, β) = (1/2) sin(4β) sin(γ) cos^{2n-2}(γ) - (1/4) sin²(2β) (1 - cos^{2n-2}(2γ))`. -/
noncomputable def edgeSurplus (n : ℕ) (γ β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sin (4 * β) * Real.sin γ * Real.cos γ ^ (2 * n - 2) -
    (1 / 4 : ℝ) * Real.sin (2 * β) ^ 2 * (1 - Real.cos (2 * γ) ^ (2 * n - 2))

/-- Relation between `edgeSurplus` and the two-qubit correlation `-2 * f(γ, β)`. -/
theorem neg_two_mul_edgeSurplus (n : ℕ) (γ β : ℝ) :
    -(2 : ℝ) * edgeSurplus n γ β =
      -Real.sin (4 * β) * Real.sin γ * Real.cos γ ^ (2 * n - 2) +
        (1 / 2 : ℝ) * Real.sin (2 * β) ^ 2 * (1 - Real.cos (2 * γ) ^ (2 * n - 2)) := by
  unfold edgeSurplus
  ring

/-- The closed-form maximum `f(γ) = max_β f(γ, β)` over `β ∈ ℝ` (`main.tex:343-345`). -/
noncomputable def edgeSurplusMaxBeta (n : ℕ) (γ : ℝ) : ℝ :=
  (1 / 8 : ℝ) *
    (Real.sqrt ((1 - (2 * Real.cos γ ^ 2 - 1) ^ (2 * n - 2)) ^ 2 +
        16 * Real.sin γ ^ 2 * Real.cos γ ^ (2 * (2 * n - 2))) -
      (1 - (2 * Real.cos γ ^ 2 - 1) ^ (2 * n - 2)))

private lemma cos_two_mul_pow_even_le_one (n : ℕ) (γ : ℝ) :
    (2 * Real.cos γ ^ 2 - 1) ^ (2 * n - 2) ≤ 1 := by
  have heven : Even (2 * n - 2) := by
    refine ⟨n - 1, ?_⟩
    omega
  obtain ⟨k, hk⟩ := heven
  rw [hk, ← two_mul, pow_mul]
  have h1 : (2 * Real.cos γ ^ 2 - 1) ^ 2 ≤ 1 := by
    rw [← Real.cos_two_mul]
    nlinarith [Real.neg_one_le_cos (2 * γ), Real.cos_le_one (2 * γ)]
  exact pow_le_one₀ (sq_nonneg _) h1

private lemma one_sub_cos_two_mul_pow_nonneg (n : ℕ) (γ : ℝ) :
    0 ≤ 1 - (2 * Real.cos γ ^ 2 - 1) ^ (2 * n - 2) :=
  sub_nonneg.mpr (cos_two_mul_pow_even_le_one n γ)

private lemma edgeSurplus_eq_linear_trig (n : ℕ) (γ β : ℝ) :
    edgeSurplus n γ β =
      ((1 / 2 : ℝ) * Real.sin γ * Real.cos γ ^ (2 * n - 2)) * Real.sin (4 * β) +
      ((1 / 8 : ℝ) * (1 - (2 * Real.cos γ ^ 2 - 1) ^ (2 * n - 2))) * Real.cos (4 * β) -
      (1 / 8 : ℝ) * (1 - (2 * Real.cos γ ^ 2 - 1) ^ (2 * n - 2)) := by
  unfold edgeSurplus
  have hcos4 : Real.cos (4 * β) = 1 - 2 * Real.sin (2 * β) ^ 2 := by
    have h := Real.cos_two_mul' (2 * β)
    have h4 : 2 * (2 * β) = 4 * β := by ring
    rw [h4] at h
    linarith [Real.sin_sq_add_cos_sq (2 * β)]
  have hcos2 : Real.cos (2 * γ) = 2 * Real.cos γ ^ 2 - 1 := Real.cos_two_mul γ
  rw [hcos2]
  have hsin2 : Real.sin (2 * β) ^ 2 = (1 - Real.cos (4 * β)) / 2 := by linarith
  rw [hsin2]
  ring

private lemma edgeSurplusMaxBeta_eq_sqrt (n : ℕ) (γ : ℝ) :
    edgeSurplusMaxBeta n γ =
      Real.sqrt (((1 / 2 : ℝ) * Real.sin γ * Real.cos γ ^ (2 * n - 2)) ^ 2 +
        ((1 / 8 : ℝ) * (1 - (2 * Real.cos γ ^ 2 - 1) ^ (2 * n - 2))) ^ 2) -
      (1 / 8 : ℝ) * (1 - (2 * Real.cos γ ^ 2 - 1) ^ (2 * n - 2)) := by
  unfold edgeSurplusMaxBeta
  set A : ℝ := (1 / 2 : ℝ) * Real.sin γ * Real.cos γ ^ (2 * n - 2)
  set U : ℝ := 1 - (2 * Real.cos γ ^ 2 - 1) ^ (2 * n - 2)
  have hrad : U ^ 2 + 16 * Real.sin γ ^ 2 * Real.cos γ ^ (2 * (2 * n - 2)) =
      64 * (A ^ 2 + ((1 / 8 : ℝ) * U) ^ 2) := by
    have hpow : Real.cos γ ^ (2 * (2 * n - 2)) = (Real.cos γ ^ (2 * n - 2)) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [hpow]
    simp only [A]
    ring
  rw [hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64)]
  have h64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h64]
  ring

/-- Global upper bound in `β`: for every `γ, β ∈ ℝ`, `f(γ, β) ≤ f(γ)` (`main.tex:303-346`). -/
theorem edgeSurplus_le_maxBeta (n : ℕ) (γ β : ℝ) :
    edgeSurplus n γ β ≤ edgeSurplusMaxBeta n γ := by
  rw [edgeSurplus_eq_linear_trig, edgeSurplusMaxBeta_eq_sqrt]
  set A : ℝ := (1 / 2 : ℝ) * Real.sin γ * Real.cos γ ^ (2 * n - 2)
  set B : ℝ := (1 / 8 : ℝ) * (1 - (2 * Real.cos γ ^ 2 - 1) ^ (2 * n - 2))
  have hcs : A * Real.sin (4 * β) + B * Real.cos (4 * β) ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
    have hsq : (A * Real.sin (4 * β) + B * Real.cos (4 * β)) ^ 2 ≤ A ^ 2 + B ^ 2 := by
      have h1 : (A * Real.cos (4 * β) - B * Real.sin (4 * β)) ^ 2 ≥ 0 := sq_nonneg _
      have htrig := Real.sin_sq_add_cos_sq (4 * β)
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  linarith

/-- Attainment of the `β`-maximum: for every `γ ∈ ℝ`, there exists `β ∈ ℝ` with
`edgeSurplus n γ β = edgeSurplusMaxBeta n γ`. -/
theorem exists_beta_edgeSurplus_eq_maxBeta (n : ℕ) (γ : ℝ) :
    ∃ β : ℝ, edgeSurplus n γ β = edgeSurplusMaxBeta n γ := by
  set A : ℝ := (1 / 2 : ℝ) * Real.sin γ * Real.cos γ ^ (2 * n - 2)
  set B : ℝ := (1 / 8 : ℝ) * (1 - (2 * Real.cos γ ^ 2 - 1) ^ (2 * n - 2))
  by_cases hr : A ^ 2 + B ^ 2 = 0
  · have hA : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hB : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    refine ⟨0, ?_⟩
    rw [edgeSurplus_eq_linear_trig, edgeSurplusMaxBeta_eq_sqrt]
    change A * Real.sin (4 * 0) + B * Real.cos (4 * 0) - B = Real.sqrt (A ^ 2 + B ^ 2) - B
    simp [hA, hB]
  · have hrpos : 0 < Real.sqrt (A ^ 2 + B ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hr))
    let z : ℂ := ⟨B, A⟩
    have hnorm : ‖z‖ = Real.sqrt (A ^ 2 + B ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1
      change B * B + A * A = A ^ 2 + B ^ 2
      ring
    refine ⟨z.arg / 4, ?_⟩
    rw [edgeSurplus_eq_linear_trig, edgeSurplusMaxBeta_eq_sqrt]
    change A * Real.sin (4 * (z.arg / 4)) + B * Real.cos (4 * (z.arg / 4)) - B =
      Real.sqrt (A ^ 2 + B ^ 2) - B
    have h4 : 4 * (z.arg / 4) = z.arg := by ring
    rw [h4]
    have hcos : Real.cos z.arg = B / ‖z‖ := by
      simpa [z] using Complex.cos_arg (show z ≠ 0 by
        intro hz
        have : ‖z‖ = 0 := by simp [hz]
        linarith)
    have hsin : Real.sin z.arg = A / ‖z‖ := by
      simpa [z] using Complex.sin_arg z
    rw [hcos, hsin, hnorm]
    have hsq : Real.sqrt (A ^ 2 + B ^ 2) ^ 2 = A ^ 2 + B ^ 2 :=
      Real.sq_sqrt (by positivity)
    field_simp [hrpos.ne']
    nlinarith

/-- `edgeSurplusMaxBeta n` is continuous in `γ`. -/
@[fun_prop]
theorem continuous_edgeSurplusMaxBeta (n : ℕ) : Continuous (edgeSurplusMaxBeta n) := by
  unfold edgeSurplusMaxBeta
  fun_prop

/-- `edgeSurplusMaxBeta n` is `2π`-periodic in `γ`. -/
theorem edgeSurplusMaxBeta_periodic (n : ℕ) (γ : ℝ) :
    edgeSurplusMaxBeta n (γ + 2 * Real.pi) = edgeSurplusMaxBeta n γ := by
  unfold edgeSurplusMaxBeta
  simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Strict positivity of `edgeSurplusMaxBeta n` at `γ = π / 4`, for every `n : ℕ`. -/
theorem edgeSurplusMaxBeta_pi_div_four_pos (n : ℕ) :
    0 < edgeSurplusMaxBeta n (Real.pi / 4) := by
  rw [edgeSurplusMaxBeta_eq_sqrt]
  set A : ℝ := (1 / 2 : ℝ) * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) ^ (2 * n - 2)
  set B : ℝ := (1 / 8 : ℝ) * (1 - (2 * Real.cos (Real.pi / 4) ^ 2 - 1) ^ (2 * n - 2))
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (one_sub_cos_two_mul_pow_nonneg n (Real.pi / 4))
  have hA : 0 < A := by
    simp only [A, Real.sin_pi_div_four, Real.cos_pi_div_four]
    positivity
  have hlt : B ^ 2 < A ^ 2 + B ^ 2 := by nlinarith
  have hsqrt : B < Real.sqrt (A ^ 2 + B ^ 2) := Real.lt_sqrt_of_sq_lt hlt
  linarith

/-- For every `n : ℕ`, there exist parameters `(γ, β)` achieving strictly positive surplus
`0 < edgeSurplus n γ β`. -/
theorem exists_pos_edgeSurplus (n : ℕ) : ∃ γ β : ℝ, 0 < edgeSurplus n γ β := by
  obtain ⟨β, hβ⟩ := exists_beta_edgeSurplus_eq_maxBeta n (Real.pi / 4)
  exact ⟨Real.pi / 4, β, hβ ▸ edgeSurplusMaxBeta_pi_div_four_pos n⟩

/-- Existence of a global maximizer `(γ*, β*)` for `edgeSurplus n` over `ℝ × ℝ`. -/
theorem exists_global_max_edgeSurplus (n : ℕ) :
    ∃ γ β : ℝ, ∀ γ' β' : ℝ, edgeSurplus n γ' β' ≤ edgeSurplus n γ β := by
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, Set.left_mem_Icc.mpr (by positivity)⟩
  obtain ⟨γ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_edgeSurplusMaxBeta n).continuousOn
  obtain ⟨β₀, hβ₀⟩ := exists_beta_edgeSurplus_eq_maxBeta n γ₀
  refine ⟨γ₀, β₀, fun γ' β' ↦ ?_⟩
  have hper : Function.Periodic (edgeSurplusMaxBeta n) (2 * Real.pi) :=
    edgeSurplusMaxBeta_periodic n
  let k : ℤ := ⌊γ' / (2 * Real.pi)⌋
  let γ₁ : ℝ := γ' - k * (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hγ₁_mem : γ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    constructor
    · have hk : (k : ℝ) ≤ γ' / (2 * Real.pi) := Int.floor_le _
      have := (le_div_iff₀ h2pi).mp hk
      dsimp only [γ₁]
      linarith
    · have hk : γ' / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ h2pi).mp hk
      dsimp only [γ₁]
      linarith
  have hEq : edgeSurplusMaxBeta n γ' = edgeSurplusMaxBeta n γ₁ := by
    have hshift : γ' = γ₁ + k * (2 * Real.pi) := by dsimp only [γ₁]; ring
    rw [hshift]
    simpa [mul_comm] using hper.int_mul k γ₁
  calc edgeSurplus n γ' β'
      ≤ edgeSurplusMaxBeta n γ' := edgeSurplus_le_maxBeta n γ' β'
    _ = edgeSurplusMaxBeta n γ₁ := hEq
    _ ≤ edgeSurplusMaxBeta n γ₀ := hmax hγ₁_mem
    _ = edgeSurplus n γ₀ β₀ := hβ₀.symm

/-! ### Auxiliary Polynomial `g(t)` and Appendix A Positivity Proof -/

/-- The auxiliary polynomial
`g(t) = 4 / (4n - 1)^2 + (1 - (2t - 1)^{2n-2}) / (4n - 1) - (1 - t) t^{2n-2}`
on `[0, 1]` (`main.tex:429`, `main.tex:468`). -/
noncomputable def auxPolyG (n : ℕ) (t : ℝ) : ℝ :=
  4 / (4 * (n : ℝ) - 1) ^ 2 +
    (1 - (2 * t - 1) ^ (2 * n - 2)) / (4 * (n : ℝ) - 1) -
    (1 - t) * t ^ (2 * n - 2)

/-- Equivalence (`main.tex:422-432`): `f(γ) < 1 / (4n - 1)` holds if and only if
`g(cos² γ) > 0`. -/
theorem edgeSurplusMaxBeta_lt_iff_auxPolyG_pos (n : ℕ) (hn : 1 ≤ n) (γ : ℝ) :
    edgeSurplusMaxBeta n γ < 1 / (4 * (n : ℝ) - 1) ↔ 0 < auxPolyG n (Real.cos γ ^ 2) := by
  have h4n : (0 : ℝ) < 4 * (n : ℝ) - 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set u : ℝ := 1 - (2 * Real.cos γ ^ 2 - 1) ^ (2 * n - 2)
  set v : ℝ := 16 * Real.sin γ ^ 2 * Real.cos γ ^ (2 * (2 * n - 2))
  set c : ℝ := 1 / (4 * (n : ℝ) - 1)
  have hu : 0 ≤ u := one_sub_cos_two_mul_pow_nonneg n γ
  have hpow : Real.cos γ ^ (2 * (2 * n - 2)) = (Real.cos γ ^ 2) ^ (2 * n - 2) := by
    rw [pow_mul]
  have hv : 0 ≤ v := by
    dsimp only [v]
    rw [hpow]
    positivity
  have hc : 0 < c := one_div_pos.mpr h4n
  have hsin : Real.sin γ ^ 2 = 1 - Real.cos γ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq γ]
  have hg : auxPolyG n (Real.cos γ ^ 2) = 4 * c ^ 2 + c * u - v / 16 := by
    unfold auxPolyG
    simp only [c, u, v, hsin, hpow]
    field_simp [h4n.ne']
  rw [hg]
  unfold edgeSurplusMaxBeta
  change (1 / 8 : ℝ) * (Real.sqrt (u ^ 2 + v) - u) < c ↔ 0 < 4 * c ^ 2 + c * u - v / 16
  constructor
  · intro hlt
    have h1 : Real.sqrt (u ^ 2 + v) < u + 8 * c := by linarith
    have hsq : u ^ 2 + v < (u + 8 * c) ^ 2 := by
      have hnonneg : 0 ≤ u ^ 2 + v := by positivity
      calc u ^ 2 + v = Real.sqrt (u ^ 2 + v) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ < (u + 8 * c) ^ 2 := by nlinarith [Real.sqrt_nonneg (u ^ 2 + v)]
    linarith
  · intro hpos
    have hsq : u ^ 2 + v < (u + 8 * c) ^ 2 := by linarith
    have hsqrt : Real.sqrt (u ^ 2 + v) < u + 8 * c := by
      rw [Real.sqrt_lt' (by linarith)]
      exact hsq
    linarith

/-- Endpoint value `g(0) = 4 / (4n - 1)^2` for `n ≥ 2` (note: `main.tex:492` has a typo writing
`1 / (4n - 1)^2`). -/
theorem auxPolyG_zero (n : ℕ) (hn : 2 ≤ n) :
    auxPolyG n 0 = 4 / (4 * (n : ℝ) - 1) ^ 2 := by
  unfold auxPolyG
  have hd : 2 * n - 2 ≠ 0 := by omega
  have heven : Even (2 * n - 2) := ⟨n - 1, by omega⟩
  rw [zero_pow hd, mul_zero, zero_sub, heven.neg_one_pow]
  ring

/-- Endpoint value `g(1) = 4 / (4n - 1)^2` for `n ≥ 2`. -/
theorem auxPolyG_one (n : ℕ) (_hn : 2 ≤ n) :
    auxPolyG n 1 = 4 / (4 * (n : ℝ) - 1) ^ 2 := by
  unfold auxPolyG
  norm_num

/-- Exact derivative of `auxPolyG n` (`main.tex:473`):
`g'(t) = -((4n - 4)/(4n - 1)) (2t - 1)^{2n - 3} + t^{2n - 3} (-(2n - 2) + (2n - 1) t)`. -/
theorem hasDerivAt_auxPolyG (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (auxPolyG n)
      (-((4 * (n : ℝ) - 4) / (4 * (n : ℝ) - 1)) * (2 * t - 1) ^ (2 * n - 3) +
        t ^ (2 * n - 3) * (-(2 * (n : ℝ) - 2) + (2 * (n : ℝ) - 1) * t)) t := by
  have hd_eq : 2 * n - 2 = (2 * n - 3) + 1 := by omega
  have h1 : HasDerivAt (fun x : ℝ ↦ (2 * x - 1) ^ (2 * n - 2))
      (((2 * n - 2 : ℕ) : ℝ) * (2 * t - 1) ^ (2 * n - 3) * 2) t := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    have hcomp : HasDerivAt (fun x : ℝ ↦ (2 * x - 1) ^ (2 * n - 2))
        (((2 * n - 2 : ℕ) : ℝ) * (2 * t - 1) ^ (2 * n - 2 - 1) * 2) t :=
      (hasDerivAt_pow (2 * n - 2) (2 * t - 1)).comp t hlin
    simpa [hd_eq] using hcomp
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * x ^ (2 * n - 2))
      ((-1) * t ^ (2 * n - 2) + (1 - t) * (((2 * n - 2 : ℕ) : ℝ) * t ^ (2 * n - 3))) t := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (2 * n - 2))
        (((2 * n - 2 : ℕ) : ℝ) * t ^ (2 * n - 3)) t := by
      simpa [hd_eq] using hasDerivAt_pow (2 * n - 2) t
    exact hsub.mul hpow
  have h3 : HasDerivAt (auxPolyG n)
      (0 + (0 - (((2 * n - 2 : ℕ) : ℝ) * (2 * t - 1) ^ (2 * n - 3) * 2)) / (4 * (n : ℝ) - 1) -
        ((-1) * t ^ (2 * n - 2) + (1 - t) * (((2 * n - 2 : ℕ) : ℝ) * t ^ (2 * n - 3)))) t := by
    unfold auxPolyG
    exact ((hasDerivAt_const t _).add
      (((hasDerivAt_const t (1 : ℝ)).sub h1).div_const (4 * (n : ℝ) - 1))).sub h2
  convert h3 using 1
  have hcast : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast, hd_eq, pow_succ]
  ring

/-- The third term in the Appendix A critical-point expansion of `g(t*)` (`main.tex:513-516`). -/
private noncomputable def criticalTerm (n : ℕ) (t : ℝ) : ℝ :=
  t ^ (2 * n - 3) / (2 * (n : ℝ) - 2) *
    (-t ^ 2 + (2 * (n : ℝ) - 1) / 2 * t - ((n : ℝ) - 1))

/-- Algebraic identity at critical points `g'(t) = 0` (`main.tex:503-517`). -/
private theorem auxPolyG_eq_criticalTerm_of_deriv_eq_zero {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (hderiv : -((4 * (n : ℝ) - 4) / (4 * (n : ℝ) - 1)) * (2 * t - 1) ^ (2 * n - 3) +
      t ^ (2 * n - 3) * (-(2 * (n : ℝ) - 2) + (2 * (n : ℝ) - 1) * t) = 0) :
    auxPolyG n t =
      4 / (4 * (n : ℝ) - 1) ^ 2 + 1 / (4 * (n : ℝ) - 1) + criticalTerm n t := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4n1 : (4 * (n : ℝ) - 1) ≠ 0 := by linarith
  have h4n4 : (4 * (n : ℝ) - 4) ≠ 0 := by linarith
  have h2n2 : (2 * (n : ℝ) - 2) ≠ 0 := by linarith
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by linarith
  have hcrit : (2 * t - 1) ^ (2 * n - 3) / (4 * (n : ℝ) - 1) =
      t ^ (2 * n - 3) * (-(2 * (n : ℝ) - 2) + (2 * (n : ℝ) - 1) * t) / (4 * (n : ℝ) - 4) := by
    have hmul : (4 * (n : ℝ) - 4) * ((2 * t - 1) ^ (2 * n - 3) / (4 * (n : ℝ) - 1)) =
        t ^ (2 * n - 3) * (-(2 * (n : ℝ) - 2) + (2 * (n : ℝ) - 1) * t) := by
      have heq : (4 * (n : ℝ) - 4) * ((2 * t - 1) ^ (2 * n - 3) / (4 * (n : ℝ) - 1)) =
          ((4 * (n : ℝ) - 4) / (4 * (n : ℝ) - 1)) * (2 * t - 1) ^ (2 * n - 3) := by ring
      linarith
    exact eq_div_of_mul_eq h4n4 (by linarith)
  have hd_eq : 2 * n - 2 = (2 * n - 3) + 1 := by omega
  unfold auxPolyG criticalTerm
  rw [hd_eq, pow_succ (2 * t - 1), pow_succ t]
  have hsub : (1 - (2 * t - 1) ^ (2 * n - 3) * (2 * t - 1)) / (4 * (n : ℝ) - 1) =
      1 / (4 * (n : ℝ) - 1) -
        ((2 * t - 1) ^ (2 * n - 3) / (4 * (n : ℝ) - 1)) * (2 * t - 1) := by
    field_simp [h4n1]
  rw [hsub, hcrit]
  field_simp [h4n1, h4n4, h2n2, hn1]
  ring

/-- The critical-point term is strictly decreasing on `[0, 1]` for `n ≥ 2` (`main.tex:519`). -/
private theorem strictAntiOn_criticalTerm (n : ℕ) (hn : 2 ≤ n) :
    StrictAntiOn (criticalTerm n) (Set.Icc 0 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n2 : (0 : ℝ) < 2 * (n : ℝ) - 2 := by linarith
  have hcont : ContinuousOn (criticalTerm n) (Set.Icc 0 1) := by
    unfold criticalTerm
    fun_prop
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont ?_
  intro t ht
  rw [interior_Icc] at ht
  obtain ⟨ht0, ht1⟩ := ht
  have hd_eq : 2 * n - 3 = (2 * n - 4) + 1 := by omega
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (2 * n - 3))
      (((2 * n - 3 : ℕ) : ℝ) * t ^ (2 * n - 4)) t := by
    simpa [hd_eq] using hasDerivAt_pow (2 * n - 3) t
  have hquad : HasDerivAt (fun x : ℝ ↦ -x ^ 2 + (2 * (n : ℝ) - 1) / 2 * x - ((n : ℝ) - 1))
      (-(2 * t) + (2 * (n : ℝ) - 1) / 2) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-(2 * t)) t := by
      have h1' : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-(((2 : ℕ) : ℝ) * t ^ (2 - 1))) t :=
        (hasDerivAt_pow 2 t).neg
      convert h1' using 1
      norm_num
    have h2 : HasDerivAt (fun x : ℝ ↦ (2 * (n : ℝ) - 1) / 2 * x)
        ((2 * (n : ℝ) - 1) / 2) t := by
      simpa using (hasDerivAt_id t).const_mul ((2 * (n : ℝ) - 1) / 2)
    simpa using (h1.add h2).sub_const ((n : ℝ) - 1)
  have hderiv : HasDerivAt (criticalTerm n)
      ((((2 * n - 3 : ℕ) : ℝ) * t ^ (2 * n - 4) / (2 * (n : ℝ) - 2)) *
          (-t ^ 2 + (2 * (n : ℝ) - 1) / 2 * t - ((n : ℝ) - 1)) +
        (t ^ (2 * n - 3) / (2 * (n : ℝ) - 2)) * (-(2 * t) + (2 * (n : ℝ) - 1) / 2)) t := by
    unfold criticalTerm
    exact (hpow.div_const (2 * (n : ℝ) - 2)).mul hquad
  rw [hderiv.deriv]
  have hcast : ((2 * n - 3 : ℕ) : ℝ) = 2 * (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * n)]
    push_cast
    rfl
  have hval : (((2 * n - 3 : ℕ) : ℝ) * t ^ (2 * n - 4) / (2 * (n : ℝ) - 2)) *
      (-t ^ 2 + (2 * (n : ℝ) - 1) / 2 * t - ((n : ℝ) - 1)) +
      (t ^ (2 * n - 3) / (2 * (n : ℝ) - 2)) * (-(2 * t) + (2 * (n : ℝ) - 1) / 2) =
      t ^ (2 * n - 4) / (2 * (n : ℝ) - 2) *
        (-(2 * (n : ℝ) - 1) * t ^ 2 + ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) * t -
          (2 * (n : ℝ) - 3) * ((n : ℝ) - 1)) := by
    rw [hcast, hd_eq, pow_succ t]
    field_simp [h2n2.ne']
    ring
  rw [hval]
  have htpow : 0 < t ^ (2 * n - 4) := pow_pos ht0 _
  have hpoly : -(2 * (n : ℝ) - 1) * t ^ 2 + ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) * t -
      (2 * (n : ℝ) - 3) * ((n : ℝ) - 1) < 0 := by
    rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
    · push_cast
      nlinarith [sq_nonneg (t - 1 / 2)]
    · have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have hdiff : -(2 * (n : ℝ) - 1) * t ^ 2 + ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) * t -
          (2 * (n : ℝ) - 3) * ((n : ℝ) - 1) =
          -1 + (2 * (n : ℝ) - 1) * (1 - t) * (t + 2 - (n : ℝ)) := by ring
      rw [hdiff]
      have hle : (2 * (n : ℝ) - 1) * (1 - t) * (t + 2 - (n : ℝ)) ≤ 0 := by
        have h1 : 0 ≤ (2 * (n : ℝ) - 1) * (1 - t) := by nlinarith
        have h2 : t + 2 - (n : ℝ) ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos h1 h2
      linarith
  exact mul_neg_of_pos_of_neg (div_pos htpow h2n2) hpoly

/-- Appendix A positivity (`main.tex:464-540`): `g(t) > 0` for all `t ∈ [0, 1]` and `n ≥ 4`. -/
theorem auxPolyG_pos_of_four_le (n : ℕ) (hn : 4 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < auxPolyG n t := by
  have hn2 : 2 ≤ n := by omega
  have hcont : ContinuousOn (auxPolyG n) (Set.Icc 0 1) := by
    unfold auxPolyG
    fun_prop
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hcont
  suffices hpos : 0 < auxPolyG n t₀ from lt_of_lt_of_le hpos (ht₀_min ht)
  have h4n1 : (0 : ℝ) < 4 * (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rcases eq_or_lt_of_le ht₀_mem.1 with rfl | ht0
  · rw [auxPolyG_zero n hn2]
    positivity
  rcases eq_or_lt_of_le ht₀_mem.2 with rfl | ht1
  · rw [auxPolyG_one n hn2]
    positivity
  have hlocal : IsLocalMin (auxPolyG n) t₀ :=
    ht₀_min.isLocalMin (Icc_mem_nhds ht0 ht1)
  have hderiv0 : deriv (auxPolyG n) t₀ = 0 := hlocal.deriv_eq_zero
  rw [(hasDerivAt_auxPolyG n hn2 t₀).deriv] at hderiv0
  rw [auxPolyG_eq_criticalTerm_of_deriv_eq_zero hn2 hderiv0]
  have hdec := strictAntiOn_criticalTerm n hn2 ht₀_mem (Set.right_mem_Icc.mpr zero_le_one) ht1
  have hc1 : criticalTerm n 1 = -(1 / (4 * ((n : ℝ) - 1))) := by
    unfold criticalTerm
    have h2n2 : (2 * (n : ℝ) - 2) ≠ 0 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn1 : ((n : ℝ) - 1) ≠ 0 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [one_pow]
    field_simp [h2n2, hn1]
    ring
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hbound : 4 / (4 * (n : ℝ) - 1) ^ 2 + 1 / (4 * (n : ℝ) - 1) + criticalTerm n 1 =
      (4 * (n : ℝ) - 13) / (4 * ((n : ℝ) - 1) * (4 * (n : ℝ) - 1) ^ 2) := by
    rw [hc1]
    field_simp [h4n1.ne', hn1pos.ne']
    ring
  have hbound_pos : 0 < (4 * (n : ℝ) - 13) / (4 * ((n : ℝ) - 1) * (4 * (n : ℝ) - 1) ^ 2) := by
    apply div_pos
    · linarith
    · positivity
  linarith

/-- Direct positivity of `auxPolyG 2` on `[0, 1]`. -/
theorem auxPolyG_pos_two {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < auxPolyG 2 t := by
  unfold auxPolyG
  have ht0 : 0 ≤ t := ht.1
  have h49 : 49 * (4 / (4 * (2 : ℝ) - 1) ^ 2 +
      (1 - (2 * t - 1) ^ (2 * 2 - 2)) / (4 * (2 : ℝ) - 1) - (1 - t) * t ^ (2 * 2 - 2)) =
      49 * t * (t - 4 / 5) ^ 2 + 7 / 5 * (t - 6 / 5) ^ 2 + 248 / 125 := by
    norm_num
    ring
  have hpos : 0 < 49 * t * (t - 4 / 5) ^ 2 + 7 / 5 * (t - 6 / 5) ^ 2 + 248 / 125 := by
    have h1 : 0 ≤ 49 * t * (t - 4 / 5) ^ 2 := by positivity
    have h2 : 0 ≤ 7 / 5 * (t - 6 / 5) ^ 2 := by positivity
    linarith
  linarith

/-- Direct positivity of `auxPolyG 3` on `[0, 1]`. -/
theorem auxPolyG_pos_three {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < auxPolyG 3 t := by
  unfold auxPolyG
  obtain ⟨ht0, ht1⟩ := ht
  have hpoly : auxPolyG 3 t =
      4 / 121 + (1 - (2 * t - 1) ^ 4) / 11 - (1 - t) * t ^ 4 := by
    unfold auxPolyG; norm_num
  change 0 < 4 / (4 * (3 : ℝ) - 1) ^ 2 +
    (1 - (2 * t - 1) ^ (2 * 3 - 2)) / (4 * (3 : ℝ) - 1) - (1 - t) * t ^ (2 * 3 - 2)
  have hsimp : 4 / (4 * (3 : ℝ) - 1) ^ 2 +
      (1 - (2 * t - 1) ^ (2 * 3 - 2)) / (4 * (3 : ℝ) - 1) - (1 - t) * t ^ (2 * 3 - 2) =
      4 / 121 + (1 - (2 * t - 1) ^ 4) / 11 - (1 - t) * t ^ 4 := by norm_num
  rw [hsimp]
  by_cases h1 : t ≤ 1 / 4
  · have hpow : (2 * t - 1) ^ 4 ≤ 1 := by
      have hsq : (2 * t - 1) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ((2 * t - 1) ^ 2)]
    have ht4 : t ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ ht0 h1 4
    have hrem : (1 - t) * t ^ 4 ≤ 1 / 256 := by nlinarith
    linarith
  · by_cases h2 : t ≤ 3 / 4
    · have h2t : (2 * t - 1) ^ 2 ≤ 1 / 4 := by nlinarith
      have hpow4 : (2 * t - 1) ^ 4 ≤ 1 / 16 := by
        nlinarith [sq_nonneg (2 * t - 1)]
      have hrem : (1 - t) * t ^ 4 ≤ 27 / 256 := by
        have hprod : (1 - t) * t ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
        have ht3 : t ^ 3 ≤ (3 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ ht0 h2 3
        calc (1 - t) * t ^ 4 = ((1 - t) * t) * t ^ 3 := by ring
          _ ≤ (1 / 4) * (3 / 4) ^ 3 := by
            have h0 : 0 ≤ (1 - t) * t := by nlinarith
            have h3 : 0 ≤ t ^ 3 := by positivity
            nlinarith
          _ = 27 / 256 := by norm_num
      linarith
    · set s : ℝ := 1 - t
      have hs0 : 0 ≤ s := by dsimp only [s]; linarith
      have hs1 : s ≤ 1 / 4 := by dsimp only [s]; linarith
      have hexp : 4 / 121 + (1 - (2 * t - 1) ^ 4) / 11 - (1 - t) * t ^ 4 =
          4 / 121 - 3 / 11 * s + 20 / 11 * s ^ 2 - 34 / 11 * s ^ 3 +
            s ^ 4 * (28 / 11 - s) := by
        have ht_eq : t = 1 - s := by dsimp only [s]; ring
        rw [ht_eq]
        ring
      rw [hexp]
      have htail : 0 ≤ s ^ 4 * (28 / 11 - s) := mul_nonneg (by positivity) (by linarith)
      have hcube : 34 / 11 * s ^ 3 ≤ 17 / 22 * s ^ 2 := by
        have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
        nlinarith
      have hquad : 0 < 4 / 121 - 3 / 11 * s + 23 / 22 * s ^ 2 := by
        nlinarith [sq_nonneg (s - 3 / 23)]
      linarith

/-- Global positivity of `auxPolyG n` on `[0, 1]` for all `n ≥ 2`. -/
theorem auxPolyG_pos (n : ℕ) (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < auxPolyG n t := by
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | hn4
  · exact auxPolyG_pos_two ht
  · exact auxPolyG_pos_three ht
  · exact auxPolyG_pos_of_four_le n hn4 ht

/-- For every `n ≥ 2` and `γ ∈ ℝ`, `f(γ) < 1 / (4n - 1)` (`main.tex:408-411`). -/
theorem edgeSurplusMaxBeta_lt_inv_four_mul_sub_one (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) :
    edgeSurplusMaxBeta n γ < 1 / (4 * (n : ℝ) - 1) := by
  rw [edgeSurplusMaxBeta_lt_iff_auxPolyG_pos n (by omega) γ]
  exact auxPolyG_pos n hn ⟨sq_nonneg _, by nlinarith [Real.neg_one_le_cos γ, Real.cos_le_one γ]⟩

/-- The QAOA₁ ratio expression `((2n - 1) / n) * (1/2 + f(γ, β))` satisfies the sharp upper bound
`< 1 - 1 / (2n(4n - 1)) < 1 - 1 / (8n^2)` for all `n ≥ 2` and `γ, β ∈ ℝ` (`main.tex:415-420`). -/
theorem ratio_bound_of_edgeSurplus {n : ℕ} (hn : 2 ≤ n) (γ β : ℝ) :
    ((2 * (n : ℝ) - 1) / (n : ℝ)) * (1 / 2 + edgeSurplus n γ β) <
        1 - 1 / (2 * (n : ℝ) * (4 * (n : ℝ) - 1)) ∧
      1 - 1 / (2 * (n : ℝ) * (4 * (n : ℝ) - 1)) < 1 - 1 / (8 * (n : ℝ) ^ 2) := by
  have hx : edgeSurplus n γ β < 1 / (4 * (n : ℝ) - 1) :=
    lt_of_le_of_lt (edgeSurplus_le_maxBeta n γ β)
      (edgeSurplusMaxBeta_lt_inv_four_mul_sub_one n hn γ)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have h4n1 : (0 : ℝ) < 4 * (n : ℝ) - 1 := by linarith
  have hcoef : (0 : ℝ) < (2 * (n : ℝ) - 1) / (n : ℝ) := div_pos (by linarith) hnpos
  constructor
  · calc ((2 * (n : ℝ) - 1) / (n : ℝ)) * (1 / 2 + edgeSurplus n γ β)
        < ((2 * (n : ℝ) - 1) / (n : ℝ)) * (1 / 2 + 1 / (4 * (n : ℝ) - 1)) := by
          gcongr
      _ = 1 - 1 / (2 * (n : ℝ) * (4 * (n : ℝ) - 1)) := by
          have hden : 2 * (n : ℝ) * (4 * (n : ℝ) - 1) ≠ 0 := by positivity
          apply mul_right_cancel₀ hden
          have hA : (2 * (n : ℝ) - 1) / (n : ℝ) * (n : ℝ) = 2 * (n : ℝ) - 1 :=
            div_mul_cancel₀ _ hnpos.ne'
          have hB : 1 / (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 1) = 1 :=
            one_div_mul_cancel h4n1.ne'
          have hC : 1 / (2 * (n : ℝ) * (4 * (n : ℝ) - 1)) *
              (2 * (n : ℝ) * (4 * (n : ℝ) - 1)) = 1 :=
            one_div_mul_cancel hden
          linear_combination
            (4 * (n : ℝ) + 1) * hA +
            ((2 * (n : ℝ) - 1) / (n : ℝ) * (2 * (n : ℝ))) * hB + hC
  · have hlt : 2 * (n : ℝ) * (4 * (n : ℝ) - 1) < 8 * (n : ℝ) ^ 2 := by nlinarith
    have hinv : 1 / (8 * (n : ℝ) ^ 2) < 1 / (2 * (n : ℝ) * (4 * (n : ℝ) - 1)) :=
      one_div_lt_one_div_of_lt (by positivity) hlt
    linarith

end Papers.arxiv_2211_15832
