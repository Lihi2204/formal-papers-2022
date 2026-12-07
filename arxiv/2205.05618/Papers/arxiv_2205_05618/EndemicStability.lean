module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. K. Vamsi, C. Bishal Chhetri, D. Bhanu
   Prakash, Seshasainath Ch., D. Surabhi Pandey, "A Mathematical Modeling Study of COVID-19 With
   Reference to Immigration from Urban to Rural Population", arXiv:2205.05618,
   https://arxiv.org/abs/2205.05618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05618.DFEStability
public import Papers.arxiv_2205_05618.Equilibria

import Papers.arxiv_2205_05618.CoupledBlockHurwitz
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import PaperLib.Analysis.ODE.HyperbolicLinear
import PaperLib.Analysis.ODE.LocalStability

/-!
# Local Stability Analysis of Infected Equilibria

Formalization of Chapter 4, Section 4.3 of Vamsi et al., *A Mathematical Modeling Study of
COVID-19 With Reference to Immigration from Urban to Rural Population* (`arXiv:2205.05618`).

## Main declarations

- **Infected-equilibrium Jacobian blocks**: `endemicUrbanBlockAt`, `endemicRuralBlockAt`,
  `endemicCoupledBlock5`, `isHurwitzStable_endemicUrbanBlock`,
  `isHurwitzStable_endemicRuralBlock_fixedNUrban`, `isHurwitzStable_endemicRuralBlock_ruralEndemic`,
  `isHurwitzStable_endemicCoupledBlock5`.
- **Fixed-`N` endemic local exponential stability**:
  `charpoly_seirJacobianFixedN`, `isHurwitzStable_seirJacobianFixedN_fixedNUrbanEndemic`,
  `fixedNUrbanEndemic_localExpStable`.
- **Variable-`N` endemic local exponential stability**:
  `charpoly_seirJacobian_ruralEndemicEquilibrium`,
  `isHurwitzStable_seirJacobian_ruralEndemicEquilibrium_iff`,
  `ruralEndemicEquilibrium_localExpStable_globalSEIRSol`,
  `charpoly_seirJacobian_endemicEquilibrium`,
  `charpoly_seirJacobian_endemicEquilibrium_general`,
  `isHurwitzStable_seirJacobian_endemicEquilibrium`,
  `endemicEquilibrium_localExpStable_globalSEIRSol`,
  `exists_endemicEquilibrium_localExpStable_witness`,
  `exists_nondecoupled_endemicEquilibrium_localExpStable_witness`.
- **Section 4.3 simulation states & source discrepancies**:
  `sec43InitialStates`, `sec43PrintedE1`, `erratum_sec43_table43_and_E1_discrepancies`.

## Source correspondence & discrepancies

- `Chapters/chapter04.tex` (Section 4.3, lines 130–250).
- Source discrepancies: Table 4.3 (`chapter04.tex:135-160`, captioned `R₀ > 1`) repeats the
  Table 4.2 parameter values `paperParams p` for which `R0 < 1/100 ≠ 1.514`, no infected
  equilibrium exists, and all four Section 4.3 initial states (`chapter04.tex:175, 197, 218, 239`)
  converge to `E₀`; furthermore, the printed vector `E₁ = (4364.05, 24.45, 35.04, 22.35, 2705.25,
  704.48, 45.22, 37.53, 28.21)` (`chapter04.tex:167`) is not an equilibrium for any parameter set
  sharing Table 4.3's `(γ, μc, k)` (witnessed by `erratum_sec43_table43_and_E1_discrepancies`).
-/

public section

namespace Papers.arxiv_2205_05618

open Filter Function Matrix Metric Polynomial Real Set
open scoped Topology

/-! ## 1. Cubic Routh–Hurwitz Analysis of `3 × 3` Urban and Rural Endemic Blocks -/

section EndemicBlocks

/-- `3 × 3` urban `(Su, Eu, Iu)` diagonal block of `seirJacobianFixedN params N x`. -/
noncomputable def endemicUrbanBlockAt (params : Params) (N : ℝ)
    (x : EuclideanSpace ℝ Compartment) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -params.β * x .Iu / N - params.μc - params.m
    | 0, 2 => -params.β * x .Su / N
    | 1, 0 => params.β * x .Iu / N
    | 1, 1 => -(params.k + params.μc + params.m)
    | 1, 2 => params.β * x .Su / N
    | 2, 1 => params.k
    | 2, 2 => -(params.γ + params.μc)
    | _, _ => 0

/-- Defining equality for `endemicUrbanBlockAt`. -/
theorem endemicUrbanBlockAt_def (params : Params) (N : ℝ)
    (x : EuclideanSpace ℝ Compartment) :
    endemicUrbanBlockAt params N x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -params.β * x .Iu / N - params.μc - params.m
      | 0, 2 => -params.β * x .Su / N
      | 1, 0 => params.β * x .Iu / N
      | 1, 1 => -(params.k + params.μc + params.m)
      | 1, 2 => params.β * x .Su / N
      | 2, 1 => params.k
      | 2, 2 => -(params.γ + params.μc)
      | _, _ => 0 := by rfl

/-- `3 × 3` rural `(Sr, Er, Ir)` diagonal block of `seirJacobianFixedN params N x`. -/
noncomputable def endemicRuralBlockAt (params : Params) (N : ℝ)
    (x : EuclideanSpace ℝ Compartment) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -params.β * x .Ir / N - params.μc
    | 0, 2 => -params.β * x .Sr / N
    | 1, 0 => params.β * x .Ir / N
    | 1, 1 => -(params.k + params.μc)
    | 1, 2 => params.β * x .Sr / N
    | 2, 1 => params.k
    | 2, 2 => -(params.γ + params.μc)
    | _, _ => 0

/-- Defining equality for `endemicRuralBlockAt`. -/
theorem endemicRuralBlockAt_def (params : Params) (N : ℝ)
    (x : EuclideanSpace ℝ Compartment) :
    endemicRuralBlockAt params N x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -params.β * x .Ir / N - params.μc
      | 0, 2 => -params.β * x .Sr / N
      | 1, 0 => params.β * x .Ir / N
      | 1, 1 => -(params.k + params.μc)
      | 1, 2 => params.β * x .Sr / N
      | 2, 1 => params.k
      | 2, 2 => -(params.γ + params.μc)
      | _, _ => 0 := by rfl

private lemma isHurwitzStable_seirBlock {lam d₁ b₂ b₃ k s : ℝ}
    (hlam : 0 ≤ lam) (hd₁ : 0 < d₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hks_le : k * s ≤ b₂ * b₃)
    (hdet_pos : 0 < lam * b₂ * b₃ + d₁ * (b₂ * b₃ - k * s)) :
    (Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => -(lam + d₁) | 0, 2 => -s
      | 1, 0 => lam | 1, 1 => -b₂ | 1, 2 => s
      | 2, 1 => k | 2, 2 => -b₃
      | _, _ => 0).IsHurwitzStable := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(lam + d₁) | 0, 2 => -s
    | 1, 0 => lam | 1, 1 => -b₂ | 1, 2 => s
    | 2, 1 => k | 2, 2 => -b₃
    | _, _ => 0
  change M.IsHurwitzStable
  have hΔ : 0 ≤ b₂ * b₃ - k * s := sub_nonneg.mpr hks_le
  have htr : -M.trace = lam + d₁ + b₂ + b₃ := by
    rw [Matrix.trace_fin_three]; simp [M]; ring
  have hm2 : M.principalMinorSum 2 = (lam + d₁) * (b₂ + b₃) + (b₂ * b₃ - k * s) := by
    rw [Matrix.principalMinorSum_two_fin_three]; simp [M]; ring
  have hdet : -M.det = lam * b₂ * b₃ + d₁ * (b₂ * b₃ - k * s) := by
    rw [Matrix.det_fin_three]; simp [M]; ring
  rw [Matrix.isHurwitzStable_fin_three_iff_charpoly, htr, hm2, hdet]
  refine ⟨by linarith, by nlinarith, hdet_pos, ?_⟩
  have hrouth : (lam + d₁ + b₂ + b₃) * ((lam + d₁) * (b₂ + b₃) + (b₂ * b₃ - k * s)) -
      (lam * b₂ * b₃ + d₁ * (b₂ * b₃ - k * s)) =
      (lam + d₁) ^ 2 * (b₂ + b₃) + d₁ * (b₂ + b₃) ^ 2 +
        lam * (b₂ ^ 2 + b₂ * b₃ + b₃ ^ 2) + (lam + b₂ + b₃) * (b₂ * b₃ - k * s) := by
    ring
  have h1 : 0 ≤ (lam + d₁) ^ 2 * (b₂ + b₃) := by positivity
  have h2 : 0 < d₁ * (b₂ + b₃) ^ 2 := by positivity
  have h3 : 0 ≤ lam * (b₂ ^ 2 + b₂ * b₃ + b₃ ^ 2) := by positivity
  have h4 : 0 ≤ (lam + b₂ + b₃) * (b₂ * b₃ - k * s) := mul_nonneg (by linarith) hΔ
  linarith

/-- Whenever `params.IsPos`, `0 < N`, and `0 < fixedNUrbanEndemicIu params N`, the `3 × 3` urban
block at `fixedNUrbanEndemic params N` is Hurwitz stable. -/
theorem isHurwitzStable_endemicUrbanBlock {params : Params} (hp : params.IsPos) {N : ℝ}
    (hN : 0 < N) (hIu : 0 < fixedNUrbanEndemicIu params N) :
    (endemicUrbanBlockAt params N (fixedNUrbanEndemic params N)).IsHurwitzStable := by
  obtain ⟨hfix_eq, _⟩ := seirFieldFixedN_fixedNUrbanEndemic hp hN hIu.le
  let x := fixedNUrbanEndemic params N
  have hxIu : x .Iu = fixedNUrbanEndemicIu params N := by
    simp only [x, fixedNUrbanEndemic_def, mkState_Iu]
  have hxIu_pos : 0 < x .Iu := hxIu ▸ hIu
  have hEu0 : seirFieldFixedN params N x .Eu = 0 := by
    simpa only [PiLp.zero_apply] using congrFun (congrArg WithLp.ofLp hfix_eq) .Eu
  have hIu0 : seirFieldFixedN params N x .Iu = 0 := by
    simpa only [PiLp.zero_apply] using congrFun (congrArg WithLp.ofLp hfix_eq) .Iu
  rcases hp with ⟨_, hβ, hμ, hm, _, _, hk, hγ, _⟩
  let lam := params.β * x .Iu / N
  let d₁ := params.μc + params.m
  let b₂ := params.k + params.μc + params.m
  let b₃ := params.γ + params.μc
  let s := params.β * x .Su / N
  have hlam : 0 < lam := by change 0 < params.β * x .Iu / N; positivity
  have hb₂ : 0 < b₂ := by dsimp [b₂]; positivity
  have hb₃ : 0 < b₃ := by dsimp [b₃]; positivity
  have hks : params.k * s = b₂ * b₃ := by
    simp only [seirFieldFixedN_Eu] at hEu0
    simp only [seirFieldFixedN_Iu] at hIu0
    have hprod : (params.k * s - b₂ * b₃) * x .Iu = 0 := by
      dsimp [s, b₂, b₃]
      calc (params.k * (params.β * x .Su / N) -
              (params.k + params.μc + params.m) * (params.γ + params.μc)) * x .Iu
          = params.k * (params.β * x .Su * x .Iu / N - params.k * x .Eu -
              params.μc * x .Eu - params.m * x .Eu) +
            (params.k + params.μc + params.m) *
              (params.k * x .Eu - params.γ * x .Iu - params.μc * x .Iu) := by ring
        _ = 0 := by rw [hEu0, hIu0]; ring
    linarith [mul_eq_zero.mp hprod |>.resolve_right hxIu_pos.ne']
  have hM : endemicUrbanBlockAt params N x =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => -(lam + d₁) | 0, 2 => -s
        | 1, 0 => lam | 1, 1 => -b₂ | 1, 2 => s
        | 2, 1 => params.k | 2, 2 => -b₃
        | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [endemicUrbanBlockAt, lam, d₁, b₂, b₃, s] <;> ring
  rw [hM]
  exact isHurwitzStable_seirBlock hlam.le (by dsimp [d₁]; positivity) hb₂ hb₃ hks.le
    (by rw [hks, sub_self, mul_zero, add_zero]; positivity)

/-- Whenever `params.IsPos`, `0 < N`, and `0 < fixedNUrbanEndemicIu params N`, the `3 × 3` rural
block at `fixedNUrbanEndemic params N` is Hurwitz stable (for all `p ∈ [0, 1]` and `m ≥ 0`). -/
theorem isHurwitzStable_endemicRuralBlock_fixedNUrban {params : Params} (hp : params.IsPos)
    {N : ℝ} (hN : 0 < N) (hIu : 0 < fixedNUrbanEndemicIu params N) :
    (endemicRuralBlockAt params N (fixedNUrbanEndemic params N)).IsHurwitzStable := by
  obtain ⟨hfix_eq, hfix_nn⟩ := seirFieldFixedN_fixedNUrbanEndemic hp hN hIu.le
  let x := fixedNUrbanEndemic params N
  have hx_nn : ∀ c, 0 ≤ x c := hfix_nn
  have hEr0 : seirFieldFixedN params N x .Er = 0 := by
    simpa only [PiLp.zero_apply] using congrFun (congrArg WithLp.ofLp hfix_eq) .Er
  have hxEr : x .Er = (params.γ + params.μc) * x .Ir / params.k := by
    simp only [x, fixedNUrbanEndemic_def, mkState_Er, mkState_Ir]
  have hxEu_pos : 0 < x .Eu := by
    simp only [x, fixedNUrbanEndemic_def, mkState_Eu, fixedNUrbanEndemicEu_def]
    rcases hp with ⟨_, _, hμ, _, _, _, hk, hγ, _⟩; positivity
  have h1p := hp.isBiological.one_sub_p_nonneg
  rcases hp with ⟨_, hβ, hμ, hm, _, _, hk, hγ, _⟩
  let lam := params.β * x .Ir / N
  let b₂ := params.k + params.μc
  let b₃ := params.γ + params.μc
  let s := params.β * x .Sr / N
  have hb₂ : 0 < b₂ := by dsimp [b₂]; positivity
  have hb₃ : 0 < b₃ := by dsimp [b₃]; positivity
  have hir_nn : 0 ≤ x .Ir := hx_nn .Ir
  have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
  have hbal : (b₂ * b₃ - params.k * s) * x .Ir = params.k * (1 - params.p) * params.m * x .Eu := by
    simp only [seirFieldFixedN_Er, hxEr] at hEr0
    dsimp [b₂, b₃, s]
    field_simp [hk.ne', hN.ne'] at hEr0 ⊢
    linarith
  have hM : endemicRuralBlockAt params N x =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => -(lam + params.μc) | 0, 2 => -s
        | 1, 0 => lam | 1, 1 => -b₂ | 1, 2 => s
        | 2, 1 => params.k | 2, 2 => -b₃
        | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [endemicRuralBlockAt, lam, b₂, b₃, s] <;> ring
  rw [hM]
  rcases eq_or_lt_of_le hir_nn with hir0 | hir_pos
  · have hpm0 : (1 - params.p) * params.m = 0 := by
      rw [← hir0, mul_zero] at hbal
      have hkx : params.k * x .Eu ≠ 0 := (mul_pos hk hxEu_pos).ne'
      exact mul_right_cancel₀ hkx (by linear_combination -hbal)
    have hSr0 : x .Sr = 0 := by
      simp only [x, fixedNUrbanEndemic_def, mkState_Sr, hpm0, zero_mul, zero_div]
    have hs0 : s = 0 := by dsimp [s]; rw [hSr0, mul_zero, zero_div]
    exact isHurwitzStable_seirBlock hlam_nn hμ hb₂ hb₃ (by rw [hs0, mul_zero]; positivity)
      (by rw [hs0, mul_zero, sub_zero]; nlinarith [mul_pos hμ (mul_pos hb₂ hb₃)])
  · have hks_le : params.k * s ≤ b₂ * b₃ := by
      have hprod_nn : 0 ≤ (b₂ * b₃ - params.k * s) * x .Ir := by rw [hbal]; positivity
      have hdiff_nn : 0 ≤ b₂ * b₃ - params.k * s := nonneg_of_mul_nonneg_left hprod_nn hir_pos
      linarith
    have hlam_pos : 0 < lam := by dsimp [lam]; positivity
    exact isHurwitzStable_seirBlock hlam_pos.le hμ hb₂ hb₃ hks_le
      (add_pos_of_pos_of_nonneg (mul_pos (mul_pos hlam_pos hb₂) hb₃)
        (mul_nonneg hμ.le (sub_nonneg.mpr hks_le)))

/-- Whenever `params.IsPos` and `1 < R0r params`, the `3 × 3` rural block at
`ruralEndemicEquilibrium params` (`N₀ = totalPop (dfe params)`) is Hurwitz stable. -/
theorem isHurwitzStable_endemicRuralBlock_ruralEndemic {params : Params} (hp : params.IsPos)
    (hR : 1 < R0r params) :
    (endemicRuralBlockAt params (totalPop (dfe params))
      (ruralEndemicEquilibrium params)).IsHurwitzStable := by
  obtain ⟨_, _, _, hIr_pos, _⟩ := seirField_ruralEndemicEquilibrium hp hR
  let N₀ := totalPop (dfe params)
  have hN₀ : 0 < N₀ := totalPop_dfe_pos hp.isBiological hp.1
  let x := ruralEndemicEquilibrium params
  have hxSr : x .Sr = (params.γ + params.μc) * N₀ * (params.k + params.μc) /
      (params.k * params.β) := by
    simp only [x, N₀, ruralEndemicEquilibrium_def, fixedNRuralEndemic_def, mkState_Sr]
  rcases hp with ⟨_, hβ, hμ, _, _, _, hk, hγ, _⟩
  let lam := params.β * x .Ir / N₀
  let b₂ := params.k + params.μc
  let b₃ := params.γ + params.μc
  let s := params.β * x .Sr / N₀
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hb₂ : 0 < b₂ := by dsimp [b₂]; positivity
  have hb₃ : 0 < b₃ := by dsimp [b₃]; positivity
  have hks : params.k * s = b₂ * b₃ := by
    dsimp [s, b₂, b₃]; rw [hxSr]
    field_simp [hN₀.ne', hk.ne', hβ.ne']
  have hM : endemicRuralBlockAt params N₀ x =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => -(lam + params.μc) | 0, 2 => -s
        | 1, 0 => lam | 1, 1 => -b₂ | 1, 2 => s
        | 2, 1 => params.k | 2, 2 => -b₃
        | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [endemicRuralBlockAt, lam, b₂, b₃, s] <;> ring
  rw [hM]
  exact isHurwitzStable_seirBlock hlam.le hμ hb₂ hb₃ hks.le
    (by rw [hks, sub_self, mul_zero, add_zero]; positivity)

end EndemicBlocks

/-! ## 2. Fixed-Population `9 × 9` Jacobian Factorization and Local Exponential Stability -/

section FixedNStability

private def fixedNBlockOrder : Compartment → ℕ
  | .Rr => 0
  | .Ru => 1
  | .Qr => 2
  | .Sr => 3 | .Er => 3 | .Ir => 3
  | .Su => 4 | .Eu => 4 | .Iu => 4

private lemma charpoly_fin_one_aux (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.charpoly = X - C (M 0 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_one]; simp

private def blockSingletonEquiv (b : Compartment → ℕ) (c : Compartment) (k : ℕ)
    (hk : ∀ d, b d = k ↔ d = c) : { d // b d = k } ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨c, (hk c).mpr rfl⟩
  left_inv x := Subtype.ext ((hk x.1).mp x.2).symm
  right_inv i := by fin_cases i; rfl

private def blockPairEquiv (b : Compartment → ℕ) (c₀ c₁ : Compartment) (hne : c₀ ≠ c₁) (k : ℕ)
    (hk : ∀ d, b d = k ↔ d = c₀ ∨ d = c₁) : { d // b d = k } ≃ Fin 2 where
  toFun x := if x.1 = c₀ then 0 else 1
  invFun i := match i with
    | 0 => ⟨c₀, (hk c₀).mpr (Or.inl rfl)⟩
    | 1 => ⟨c₁, (hk c₁).mpr (Or.inr rfl)⟩
  left_inv x := by
    ext
    rcases (hk x.1).mp x.2 with h0 | h1
    · simp [h0]
    · simp [h1, hne.symm]
  right_inv i := by fin_cases i <;> simp [hne.symm]

private def blockTripleEquiv (b : Compartment → ℕ) (c₀ c₁ c₂ : Compartment)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂) (k : ℕ)
    (hk : ∀ d, b d = k ↔ d = c₀ ∨ d = c₁ ∨ d = c₂) : { d // b d = k } ≃ Fin 3 where
  toFun x := if x.1 = c₀ then 0 else if x.1 = c₁ then 1 else 2
  invFun i := match i with
    | 0 => ⟨c₀, (hk c₀).mpr (Or.inl rfl)⟩
    | 1 => ⟨c₁, (hk c₁).mpr (Or.inr (Or.inl rfl))⟩
    | 2 => ⟨c₂, (hk c₂).mpr (Or.inr (Or.inr rfl))⟩
  left_inv x := by
    ext
    rcases (hk x.1).mp x.2 with h0 | h1 | h2
    · simp [h0]
    · simp [h1, h01.symm]
    · simp [h2, h02.symm, h12.symm]
  right_inv i := by
    fin_cases i <;> simp [h01.symm, h02.symm, h12.symm]

/-- Exact block factorization of the `9 × 9` characteristic polynomial of `seirJacobianFixedN`. -/
theorem charpoly_seirJacobianFixedN (params : Params) (N : ℝ)
    (x : EuclideanSpace ℝ Compartment) :
    (seirJacobianFixedN params N x).charpoly =
      (X + C params.μc) ^ 2 * (X + C params.d₁) *
        (endemicRuralBlockAt params N x).charpoly *
        (endemicUrbanBlockAt params N x).charpoly := by
  have hbt_prop : (seirJacobianFixedN params N x).BlockTriangular fixedNBlockOrder := by
    intro i j hij
    cases i <;> cases j <;>
      simp only [fixedNBlockOrder, seirJacobianFixedN_apply] at hij ⊢ <;> omega
  have hbt := hbt_prop.charpoly
  have himg : Finset.image fixedNBlockOrder Finset.univ = {0, 1, 2, 3, 4} := by decide
  rw [himg] at hbt
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    at hbt
  have h0 : ((seirJacobianFixedN params N x).toSquareBlock fixedNBlockOrder 0).charpoly =
      X + C params.μc := by
    let e := blockSingletonEquiv fixedNBlockOrder .Rr 0 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
    simp [Matrix.toSquareBlock_def, e, blockSingletonEquiv, sub_eq_add_neg]
  have h1 : ((seirJacobianFixedN params N x).toSquareBlock fixedNBlockOrder 1).charpoly =
      X + C params.μc := by
    let e := blockSingletonEquiv fixedNBlockOrder .Ru 1 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
    simp [Matrix.toSquareBlock_def, e, blockSingletonEquiv, sub_eq_add_neg]
  have h2 : ((seirJacobianFixedN params N x).toSquareBlock fixedNBlockOrder 2).charpoly =
      X + C params.d₁ := by
    let e := blockSingletonEquiv fixedNBlockOrder .Qr 2 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
    simp [Matrix.toSquareBlock_def, e, blockSingletonEquiv, sub_eq_add_neg]
  have h3 : ((seirJacobianFixedN params N x).toSquareBlock fixedNBlockOrder 3).charpoly =
      (endemicRuralBlockAt params N x).charpoly := by
    let e := blockTripleEquiv fixedNBlockOrder .Sr .Er .Ir (by decide) (by decide) (by decide) 3
      (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e]
    congr 1; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.toSquareBlock_def, e, blockTripleEquiv, endemicRuralBlockAt]
  have h4 : ((seirJacobianFixedN params N x).toSquareBlock fixedNBlockOrder 4).charpoly =
      (endemicUrbanBlockAt params N x).charpoly := by
    let e := blockTripleEquiv fixedNBlockOrder .Su .Eu .Iu (by decide) (by decide) (by decide) 4
      (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e]
    congr 1; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.toSquareBlock_def, e, blockTripleEquiv, endemicUrbanBlockAt]
  rw [hbt, h0, h1, h2, h3, h4]; ring

/-- Whenever `params.IsPos`, `0 < N`, and `0 < fixedNUrbanEndemicIu params N`, the `9 × 9`
fixed-population Jacobian at `fixedNUrbanEndemic params N` is Hurwitz stable. -/
theorem isHurwitzStable_seirJacobianFixedN_fixedNUrbanEndemic {params : Params}
    (hp : params.IsPos) {N : ℝ} (hN : 0 < N) (hIu : 0 < fixedNUrbanEndemicIu params N) :
    (seirJacobianFixedN params N (fixedNUrbanEndemic params N)).IsHurwitzStable := by
  have hBu := isHurwitzStable_endemicUrbanBlock hp hN hIu
  have hBr := isHurwitzStable_endemicRuralBlock_fixedNUrban hp hN hIu
  have hμ := hp.2.2.1; have hd := hp.2.2.2.2.2.2.2.2
  rw [Matrix.isHurwitzStable_iff, charpoly_seirJacobianFixedN]
  intro z hz
  simp only [map_mul, map_pow, map_add, aeval_X, aeval_C, mul_eq_zero,
    pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at hz
  rcases hz with (((h1 | h2) | h3) | h4)
  · rw [eq_neg_of_add_eq_zero_left h1]; norm_num; exact hμ
  · rw [eq_neg_of_add_eq_zero_left h2]; norm_num; exact hd
  · exact Matrix.isHurwitzStable_iff.mp hBr z h3
  · exact Matrix.isHurwitzStable_iff.mp hBu z h4

/-- **Nonlinear local exponential stability of `fixedNUrbanEndemic params N`** for the fixed-`N`
ODE system `seirFieldFixedN params N` whenever `params.IsPos`, `0 < N`, and
`0 < fixedNUrbanEndemicIu params N`. -/
theorem fixedNUrbanEndemic_localExpStable {params : Params} (hp : params.IsPos) {N : ℝ}
    (hN : 0 < N) (hIu : 0 < fixedNUrbanEndemicIu params N) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ Compartment, ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt x (seirFieldFixedN params N (x t)) (Ici 0) t) →
        ‖x 0 - fixedNUrbanEndemic params N‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - fixedNUrbanEndemic params N‖ < r ∧
          ‖x t - fixedNUrbanEndemic params N‖ ≤
            K * Real.exp (-α * t) * ‖x 0 - fixedNUrbanEndemic params N‖ := by
  have hA : (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (seirJacobianFixedN params N (fixedNUrbanEndemic params N))).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr
      (isHurwitzStable_seirJacobianFixedN_fixedNUrbanEndemic hp hN hIu)
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
    (seirFieldFixedN_fixedNUrbanEndemic hp hN hIu.le).1
    (hasFDerivAt_seirFieldFixedN params N (fixedNUrbanEndemic params N)) hA

end FixedNStability

/-! ## 3. Variable-Population `9 × 9` Endemic Local Exponential Stability -/

section VariableNStability

private def popBasisMatrix : Matrix Compartment Compartment ℝ :=
  Matrix.of fun i j ↦ if i = .Rr then 1 else if i = j then 1 else 0

private def popBasisInv : Matrix Compartment Compartment ℝ :=
  Matrix.of fun i j ↦
    if i = .Rr then (if j = .Rr then 1 else -1) else if i = j then 1 else 0

private lemma popBasisInv_mul_popBasisMatrix : popBasisInv * popBasisMatrix = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [popBasisInv, popBasisMatrix, Matrix.mul_apply, sum_compartment]

private lemma sum_col_seirJacobian (params : Params) (x : EuclideanSpace ℝ Compartment)
    (k : Compartment) :
    (∑ r : Compartment, seirJacobian params x r k) =
      if k = .Qr then -params.d₁ else -params.μc := by
  cases k <;> rw [sum_compartment] <;> simp [seirJacobian_apply] <;> ring

private lemma popBasis_conj_seirJacobian_apply (params : Params)
    {x : EuclideanSpace ℝ Compartment} (hN : totalPop x ≠ 0) (i j : Compartment) :
    (popBasisMatrix * seirJacobian params x * popBasisInv) i j =
      if i = .Rr then
        (if j = .Rr then -params.μc else if j = .Qr then -(params.d₁ - params.μc) else 0)
      else if j = .Rr then
        seirJacobian params x i .Rr
      else
        seirJacobianFixedN params (totalPop x) x i j := by
  by_cases hi : i = .Rr
  · subst hi
    have hrow : ∀ k : Compartment,
        (popBasisMatrix * seirJacobian params x) .Rr k =
          if k = .Qr then -params.d₁ else -params.μc := fun k ↦ by
      rw [Matrix.mul_apply]
      have h1 : (∑ r : Compartment, popBasisMatrix .Rr r * seirJacobian params x r k) =
          ∑ r : Compartment, seirJacobian params x r k :=
        Finset.sum_congr rfl fun r _ ↦ by simp [popBasisMatrix]
      rw [h1, sum_col_seirJacobian]
    rw [Matrix.mul_apply, sum_compartment]
    simp_rw [hrow]
    cases j <;> simp [popBasisInv]; ring
  · have hrow : ∀ k : Compartment,
        (popBasisMatrix * seirJacobian params x) i k = seirJacobian params x i k := fun k ↦ by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · simp [popBasisMatrix, hi]
      · intro r _ hri; simp [popBasisMatrix, hi, Ne.symm hri]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [Matrix.mul_apply]
    simp_rw [hrow]
    by_cases hj : j = .Rr
    · subst hj
      simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single Compartment.Rr]
      · simp [popBasisInv]
      · intro k _ hk; simp [popBasisInv, hk]
      · intro h; exact absurd (Finset.mem_univ Compartment.Rr) h
    · simp only [hi, hj, ↓reduceIte]
      have hsum_two : (∑ k : Compartment, seirJacobian params x i k * popBasisInv k j) =
          seirJacobian params x i j - seirJacobian params x i .Rr := by
        cases j <;> (try exact absurd rfl hj) <;>
          rw [sum_compartment] <;> simp [popBasisInv] <;> ring
      rw [hsum_two]
      cases i <;> (try exact absurd rfl hi) <;>
        cases j <;> (try exact absurd rfl hj) <;>
        simp [seirJacobian_apply, seirJacobianFixedN_apply] <;>
        field_simp [hN] <;> ring

private lemma charpoly_popBasis_conj (M : Matrix Compartment Compartment ℝ) :
    (popBasisMatrix * M * popBasisInv).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm (popBasisMatrix * M) popBasisInv, ← Matrix.mul_assoc,
    popBasisInv_mul_popBasisMatrix, Matrix.one_mul]

private lemma charpoly_toSquareBlock_endemicRural (params : Params)
    (order : Compartment → ℕ) (b : ℕ)
    (hb : ∀ d : Compartment, order d = b ↔ d = .Sr ∨ d = .Er ∨ d = .Ir)
    (x : EuclideanSpace ℝ Compartment) (N : ℝ) (hxN : totalPop x = N) (hN : totalPop x ≠ 0) :
    ((popBasisMatrix * seirJacobian params x * popBasisInv).toSquareBlock order b).charpoly =
      (endemicRuralBlockAt params N x).charpoly := by
  let e := blockTripleEquiv order .Sr .Er .Ir (by decide) (by decide) (by decide) b hb
  rw [← Matrix.charpoly_reindex e]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [popBasis_conj_seirJacobian_apply params hN, hxN, Matrix.toSquareBlock_def, e,
      blockTripleEquiv, endemicRuralBlockAt]

private def ruralEndemicBlockOrder : Compartment → ℕ
  | .Ru => 0
  | .Sr => 1 | .Er => 1 | .Ir => 1
  | .Rr => 2
  | .Qr => 3
  | .Su => 4
  | .Eu => 5 | .Iu => 5

/-- Exact block factorization of `(seirJacobian params (ruralEndemicEquilibrium params)).charpoly`
for all `params.IsPos` with `1 < R0r params`. -/
theorem charpoly_seirJacobian_ruralEndemicEquilibrium {params : Params} (hp : params.IsPos)
    (hR : 1 < R0r params) :
    (seirJacobian params (ruralEndemicEquilibrium params)).charpoly =
      (X + C (params.μc + params.m)) * (X + C params.μc) ^ 2 * (X + C params.d₁) *
        (endemicRuralBlockAt params (totalPop (dfe params))
          (ruralEndemicEquilibrium params)).charpoly *
        (dfeUrbanInfectedBlock params).charpoly := by
  obtain ⟨hpop, _, hIu0, _, _⟩ := seirField_ruralEndemicEquilibrium hp hR
  have hN₀ : 0 < totalPop (dfe params) := totalPop_dfe_pos hp.isBiological hp.1
  let x := ruralEndemicEquilibrium params
  have hxN : totalPop x = totalPop (dfe params) := hpop
  have hN : totalPop x ≠ 0 := (hxN ▸ hN₀).ne'
  have hxIu0 : x .Iu = 0 := hIu0
  have hxSu : x .Su = dfe params .Su := by
    simp only [x, ruralEndemicEquilibrium_def, fixedNRuralEndemic_def, mkState_Su, dfe_Su]
  let J := popBasisMatrix * seirJacobian params x * popBasisInv
  rw [← charpoly_popBasis_conj (seirJacobian params x)]
  change J.charpoly = _
  have hbt_prop : J.BlockTriangular ruralEndemicBlockOrder := by
    intro i j hij
    dsimp [J]
    rw [popBasis_conj_seirJacobian_apply params hN]
    cases i <;> cases j <;>
      simp only [ruralEndemicBlockOrder] at hij <;>
      (try omega) <;>
      simp [seirJacobian_apply, seirJacobianFixedN_apply, hxIu0]
  have hbt := hbt_prop.charpoly
  have himg : Finset.image ruralEndemicBlockOrder Finset.univ = {0, 1, 2, 3, 4, 5} := by decide
  rw [himg] at hbt
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    at hbt
  have h0 : (J.toSquareBlock ruralEndemicBlockOrder 0).charpoly = X + C params.μc := by
    let e := blockSingletonEquiv ruralEndemicBlockOrder .Ru 0 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
    simp [J, popBasis_conj_seirJacobian_apply params hN, Matrix.toSquareBlock_def, e,
      blockSingletonEquiv, sub_eq_add_neg]
  have h1 : (J.toSquareBlock ruralEndemicBlockOrder 1).charpoly =
      (endemicRuralBlockAt params (totalPop (dfe params)) x).charpoly :=
    charpoly_toSquareBlock_endemicRural params ruralEndemicBlockOrder 1
      (by intro d; cases d <;> decide) x (totalPop (dfe params)) hxN hN
  have h2 : (J.toSquareBlock ruralEndemicBlockOrder 2).charpoly = X + C params.μc := by
    let e := blockSingletonEquiv ruralEndemicBlockOrder .Rr 2 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
    simp [J, popBasis_conj_seirJacobian_apply params hN, Matrix.toSquareBlock_def, e,
      blockSingletonEquiv, sub_eq_add_neg]
  have h3 : (J.toSquareBlock ruralEndemicBlockOrder 3).charpoly = X + C params.d₁ := by
    let e := blockSingletonEquiv ruralEndemicBlockOrder .Qr 3 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
    simp [J, popBasis_conj_seirJacobian_apply params hN, Matrix.toSquareBlock_def, e,
      blockSingletonEquiv, sub_eq_add_neg]
  have h4 : (J.toSquareBlock ruralEndemicBlockOrder 4).charpoly =
      X + C (params.μc + params.m) := by
    let e := blockSingletonEquiv ruralEndemicBlockOrder .Su 4 (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
    simp [J, popBasis_conj_seirJacobian_apply params hN, hxIu0, Matrix.toSquareBlock_def, e,
      blockSingletonEquiv, sub_eq_add_neg]
    ring
  have h5 : (J.toSquareBlock ruralEndemicBlockOrder 5).charpoly =
      (dfeUrbanInfectedBlock params).charpoly := by
    let e := blockPairEquiv ruralEndemicBlockOrder .Eu .Iu (by decide) 5
      (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e]
    congr 1; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, popBasis_conj_seirJacobian_apply params hN, hxN, hxSu, Matrix.toSquareBlock_def, e,
        blockPairEquiv, dfeUrbanInfectedBlock_def, dfePropUrban_def, mul_div_assoc]
  rw [hbt, h0, h1, h2, h3, h4, h5]; ring

/-- For all `params.IsPos` with `1 < R0r params`, the `9 × 9` variable-population Jacobian at
`ruralEndemicEquilibrium params` is Hurwitz stable if and only if `R0u params < 1`. -/
theorem isHurwitzStable_seirJacobian_ruralEndemicEquilibrium_iff {params : Params}
    (hp : params.IsPos) (hR : 1 < R0r params) :
    (seirJacobian params (ruralEndemicEquilibrium params)).IsHurwitzStable ↔ R0u params < 1 := by
  have hBr := isHurwitzStable_endemicRuralBlock_ruralEndemic hp hR
  have hchar := charpoly_seirJacobian_ruralEndemicEquilibrium hp hR
  have hμ := hp.2.2.1; have hm := hp.2.2.2.1; have hd := hp.2.2.2.2.2.2.2.2
  have hk := hp.2.2.2.2.2.2.1; have hγ := hp.2.2.2.2.2.2.2.1
  have hBu_iff : (dfeUrbanInfectedBlock params).IsHurwitzStable ↔ R0u params < 1 := by
    have hden : 0 < (params.γ + params.μc) * (params.k + params.m + params.μc) := by positivity
    rw [Matrix.isHurwitzStable_fin_two_iff]
    have htr : (dfeUrbanInfectedBlock params).trace < 0 := by
      simp [dfeUrbanInfectedBlock_def, Matrix.trace_fin_two]; linarith
    have hdet : 0 < (dfeUrbanInfectedBlock params).det ↔ R0u params < 1 := by
      simp only [dfeUrbanInfectedBlock_def, Matrix.det_fin_two, Matrix.of_apply, R0u_def,
        div_lt_one hden]
      constructor <;> intro h <;> nlinarith
    exact ⟨fun h ↦ hdet.mp h.2, fun h ↦ ⟨htr, hdet.mpr h⟩⟩
  rw [Matrix.isHurwitzStable_iff, hchar, ← hBu_iff, Matrix.isHurwitzStable_iff]
  constructor
  · intro h z hz
    exact h z (by simp only [map_mul, map_pow, hz, mul_zero])
  · intro hBu z hz
    simp only [map_mul, map_pow, map_add, aeval_X, aeval_C, mul_eq_zero,
      pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at hz
    rcases hz with ((((h1 | h2) | h3) | h4) | h5)
    · rw [eq_neg_of_add_eq_zero_left h1]; norm_num; linarith
    · rw [eq_neg_of_add_eq_zero_left h2]; norm_num; exact hμ
    · rw [eq_neg_of_add_eq_zero_left h3]; norm_num; exact hd
    · exact Matrix.isHurwitzStable_iff.mp hBr z h4
    · exact hBu z h5

/-- **Local asymptotic stability of `ruralEndemicEquilibrium params` for global SEIR solutions**
whenever `params.IsPos`, `R0u params < 1`, and `1 < R0r params`. -/
theorem ruralEndemicEquilibrium_localExpStable_globalSEIRSol {params : Params}
    (hp : params.IsPos) (hR0u : R0u params < 1) (hR0r : 1 < R0r params) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x₀ : EuclideanSpace ℝ Compartment, ‖x₀ - ruralEndemicEquilibrium params‖ < δ →
        ∀ x : ℝ → EuclideanSpace ℝ Compartment, IsGlobalSEIRSol params x₀ x →
          (∀ t ≥ (0 : ℝ), ‖x t - ruralEndemicEquilibrium params‖ < r ∧
            ‖x t - ruralEndemicEquilibrium params‖ ≤
              K * Real.exp (-α * t) * ‖x₀ - ruralEndemicEquilibrium params‖) ∧
          Tendsto x atTop (𝓝 (ruralEndemicEquilibrium params)) := by
  obtain ⟨_, hfield, _, _, hfeas⟩ := seirField_ruralEndemicEquilibrium hp hR0r
  have hA : (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (seirJacobian params (ruralEndemicEquilibrium params))).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr
      ((isHurwitzStable_seirJacobian_ruralEndemicEquilibrium_iff hp hR0r).mpr hR0u)
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr hfield
      (hasFDerivAt_seirField params hfeas.2) hA
  refine ⟨δ, hδ, K, hK, α, hα, fun x₀ hx₀ x hx_sol ↦ ?_⟩
  have hdec' := hdec x hx_sol.continuousOn (fun t ht ↦ hx_sol.hasDerivWithinAt ht)
    (hx_sol.apply_zero.symm ▸ hx₀)
  refine ⟨by simpa only [hx_sol.apply_zero] using hdec', ?_⟩
  have h_bound : Tendsto (fun t : ℝ ↦
      K * Real.exp (-α * t) * ‖x 0 - ruralEndemicEquilibrium params‖) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)
    simpa only [mul_zero, zero_mul] using
      (hexp.const_mul K).mul_const ‖x 0 - ruralEndemicEquilibrium params‖
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hdec' t ht).2) h_bound)

private def urbanEndemicBlockOrderEqDeath : Compartment → ℕ
  | .Ru => 0
  | .Qr => 1
  | .Sr => 2 | .Er => 2 | .Ir => 2
  | .Su => 3 | .Eu => 3 | .Iu => 3
  | .Rr => 4

private def urbanEndemicBlockOrderNoQuar : Compartment → ℕ
  | .Ru => 0
  | .Sr => 1 | .Er => 1 | .Ir => 1
  | .Su => 2 | .Eu => 2 | .Iu => 2
  | .Rr => 3
  | .Qr => 4

/-- Exact block factorization of `(seirJacobian params (endemicEquilibrium params)).charpoly`
whenever `params.IsPos`, `1 < R0u params`, and `(params.d₁ - params.μc) * (params.p * params.m) = 0`
(covering equal death rates `d₁ = μc`, zero quarantine fraction `p = 0`, and zero migration
`m = 0`). -/
theorem charpoly_seirJacobian_endemicEquilibrium {params : Params} (hp : params.IsPos)
    (hR : 1 < R0u params) (hdec : (params.d₁ - params.μc) * (params.p * params.m) = 0) :
    (seirJacobian params (endemicEquilibrium params)).charpoly =
      (X + C params.μc) ^ 2 * (X + C params.d₁) *
        (endemicRuralBlockAt params (endemicPop params) (endemicEquilibrium params)).charpoly *
        (endemicUrbanBlockAt params (endemicPop params) (endemicEquilibrium params)).charpoly := by
  obtain ⟨hpop, _, _, hfeas⟩ := seirField_endemicEquilibrium hp hR
  let x := endemicEquilibrium params
  have hxN : totalPop x = endemicPop params := hpop
  have hN : totalPop x ≠ 0 := hfeas.2.ne'
  let J := popBasisMatrix * seirJacobian params x * popBasisInv
  rw [← charpoly_popBasis_conj (seirJacobian params x)]
  change J.charpoly = _
  rcases mul_eq_zero.mp hdec with hdμ | hpm
  · have hbt_prop : J.BlockTriangular urbanEndemicBlockOrderEqDeath := by
      intro i j hij
      dsimp [J]
      rw [popBasis_conj_seirJacobian_apply params hN]
      cases i <;> cases j <;>
        simp only [urbanEndemicBlockOrderEqDeath, ↓reduceIte, reduceCtorEq,
          seirJacobianFixedN_apply, hdμ, neg_zero] at hij ⊢ <;> omega
    have hbt := hbt_prop.charpoly
    have himg : Finset.image urbanEndemicBlockOrderEqDeath Finset.univ = {0, 1, 2, 3, 4} := by
      decide
    rw [himg] at hbt
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
      at hbt
    have h0 : (J.toSquareBlock urbanEndemicBlockOrderEqDeath 0).charpoly = X + C params.μc := by
      let e := blockSingletonEquiv urbanEndemicBlockOrderEqDeath .Ru 0
        (by intro d; cases d <;> decide)
      rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
      simp [J, popBasis_conj_seirJacobian_apply params hN, Matrix.toSquareBlock_def, e,
        blockSingletonEquiv, sub_eq_add_neg]
    have h1 : (J.toSquareBlock urbanEndemicBlockOrderEqDeath 1).charpoly = X + C params.d₁ := by
      let e := blockSingletonEquiv urbanEndemicBlockOrderEqDeath .Qr 1
        (by intro d; cases d <;> decide)
      rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
      simp [J, popBasis_conj_seirJacobian_apply params hN, Matrix.toSquareBlock_def, e,
        blockSingletonEquiv, sub_eq_add_neg]
    have h2 : (J.toSquareBlock urbanEndemicBlockOrderEqDeath 2).charpoly =
        (endemicRuralBlockAt params (endemicPop params) x).charpoly :=
      charpoly_toSquareBlock_endemicRural params urbanEndemicBlockOrderEqDeath 2
        (by intro d; cases d <;> decide) x (endemicPop params) hxN hN
    have h3 : (J.toSquareBlock urbanEndemicBlockOrderEqDeath 3).charpoly =
        (endemicUrbanBlockAt params (endemicPop params) x).charpoly := by
      let e := blockTripleEquiv urbanEndemicBlockOrderEqDeath .Su .Eu .Iu
        (by decide) (by decide) (by decide) 3 (by intro d; cases d <;> decide)
      rw [← Matrix.charpoly_reindex e]
      congr 1; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J, popBasis_conj_seirJacobian_apply params hN, hxN, Matrix.toSquareBlock_def, e,
          blockTripleEquiv, endemicUrbanBlockAt]
    have h4 : (J.toSquareBlock urbanEndemicBlockOrderEqDeath 4).charpoly = X + C params.μc := by
      let e := blockSingletonEquiv urbanEndemicBlockOrderEqDeath .Rr 4
        (by intro d; cases d <;> decide)
      rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
      simp [J, popBasis_conj_seirJacobian_apply params hN, Matrix.toSquareBlock_def, e,
        blockSingletonEquiv, sub_eq_add_neg]
    rw [hbt, h0, h1, h2, h3, h4]; ring
  · have hbt_prop : J.BlockTriangular urbanEndemicBlockOrderNoQuar := by
      intro i j hij
      dsimp [J]
      rw [popBasis_conj_seirJacobian_apply params hN]
      cases i <;> cases j <;>
        simp only [urbanEndemicBlockOrderNoQuar, ↓reduceIte, reduceCtorEq, seirJacobian_apply,
          seirJacobianFixedN_apply, hpm] at hij ⊢ <;> omega
    have hbt := hbt_prop.charpoly
    have himg : Finset.image urbanEndemicBlockOrderNoQuar Finset.univ = {0, 1, 2, 3, 4} := by
      decide
    rw [himg] at hbt
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
      at hbt
    have h0 : (J.toSquareBlock urbanEndemicBlockOrderNoQuar 0).charpoly = X + C params.μc := by
      let e := blockSingletonEquiv urbanEndemicBlockOrderNoQuar .Ru 0
        (by intro d; cases d <;> decide)
      rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
      simp [J, popBasis_conj_seirJacobian_apply params hN, Matrix.toSquareBlock_def, e,
        blockSingletonEquiv, sub_eq_add_neg]
    have h1 : (J.toSquareBlock urbanEndemicBlockOrderNoQuar 1).charpoly =
        (endemicRuralBlockAt params (endemicPop params) x).charpoly :=
      charpoly_toSquareBlock_endemicRural params urbanEndemicBlockOrderNoQuar 1
        (by intro d; cases d <;> decide) x (endemicPop params) hxN hN
    have h2 : (J.toSquareBlock urbanEndemicBlockOrderNoQuar 2).charpoly =
        (endemicUrbanBlockAt params (endemicPop params) x).charpoly := by
      let e := blockTripleEquiv urbanEndemicBlockOrderNoQuar .Su .Eu .Iu
        (by decide) (by decide) (by decide) 2 (by intro d; cases d <;> decide)
      rw [← Matrix.charpoly_reindex e]
      congr 1; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J, popBasis_conj_seirJacobian_apply params hN, hxN, Matrix.toSquareBlock_def, e,
          blockTripleEquiv, endemicUrbanBlockAt]
    have h3 : (J.toSquareBlock urbanEndemicBlockOrderNoQuar 3).charpoly = X + C params.μc := by
      let e := blockSingletonEquiv urbanEndemicBlockOrderNoQuar .Rr 3
        (by intro d; cases d <;> decide)
      rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
      simp [J, popBasis_conj_seirJacobian_apply params hN, Matrix.toSquareBlock_def, e,
        blockSingletonEquiv, sub_eq_add_neg]
    have h4 : (J.toSquareBlock urbanEndemicBlockOrderNoQuar 4).charpoly = X + C params.d₁ := by
      let e := blockSingletonEquiv urbanEndemicBlockOrderNoQuar .Qr 4
        (by intro d; cases d <;> decide)
      rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
      simp [J, popBasis_conj_seirJacobian_apply params hN, Matrix.toSquareBlock_def, e,
        blockSingletonEquiv, sub_eq_add_neg]
    rw [hbt, h0, h1, h2, h3, h4]; ring

private def urbanEndemicBlockOrderGeneral : Compartment → ℕ
  | .Ru => 0
  | .Sr => 1 | .Er => 1 | .Ir => 1
  | .Rr => 2 | .Qr => 2 | .Iu => 2 | .Eu => 2 | .Su => 2

private def urbanBlockFiveEquiv :
    { d // urbanEndemicBlockOrderGeneral d = 2 } ≃ Fin 5 where
  toFun x := match h : x.1 with
    | .Rr => 0
    | .Qr => 1
    | .Iu => 2
    | .Eu => 3
    | .Su => 4
    | .Ru | .Sr | .Er | .Ir => absurd (h ▸ x.2) (by decide)
  invFun i := match i with
    | 0 => ⟨.Rr, rfl⟩
    | 1 => ⟨.Qr, rfl⟩
    | 2 => ⟨.Iu, rfl⟩
    | 3 => ⟨.Eu, rfl⟩
    | 4 => ⟨.Su, rfl⟩
  left_inv x := by
    rcases x with ⟨c, hc⟩
    cases c <;> first | rfl | exact absurd hc (by decide)
  right_inv i := by fin_cases i <;> rfl

/-- Coupled `5 × 5` block `(Rr=N, Qr, Iu, Eu, Su)` of `popBasisMatrix * seirJacobian * popBasisInv`
at `endemicEquilibrium params`. -/
noncomputable def endemicCoupledBlock5 (params : Params) : Matrix (Fin 5) (Fin 5) ℝ :=
  let x := endemicEquilibrium params
  let N := endemicPop params
  let lam := params.β * x .Iu / N
  let s := params.β * x .Su / N
  let q := params.β * x .Su * x .Iu / N ^ 2
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -params.μc
    | 0, 1 => -(params.d₁ - params.μc)
    | 1, 1 => -params.d₁
    | 1, 3 => params.p * params.m
    | 1, 4 => params.p * params.m
    | 2, 2 => -(params.γ + params.μc)
    | 2, 3 => params.k
    | 3, 0 => -q
    | 3, 2 => s
    | 3, 3 => -(params.k + params.μc + params.m)
    | 3, 4 => lam
    | 4, 0 => q
    | 4, 2 => -s
    | 4, 4 => -(lam + params.μc + params.m)
    | _, _ => 0

/-- Defining equality for `endemicCoupledBlock5`. -/
theorem endemicCoupledBlock5_def (params : Params) :
    endemicCoupledBlock5 params =
      let x := endemicEquilibrium params
      let N := endemicPop params
      let lam := params.β * x .Iu / N
      let s := params.β * x .Su / N
      let q := params.β * x .Su * x .Iu / N ^ 2
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -params.μc
        | 0, 1 => -(params.d₁ - params.μc)
        | 1, 1 => -params.d₁
        | 1, 3 => params.p * params.m
        | 1, 4 => params.p * params.m
        | 2, 2 => -(params.γ + params.μc)
        | 2, 3 => params.k
        | 3, 0 => -q
        | 3, 2 => s
        | 3, 3 => -(params.k + params.μc + params.m)
        | 3, 4 => lam
        | 4, 0 => q
        | 4, 2 => -s
        | 4, 4 => -(lam + params.μc + params.m)
        | _, _ => 0 := by rfl

/-- Exact general `9 × 9` characteristic polynomial factorization at `endemicEquilibrium params`
without any decoupling assumption `(d₁ - μc) * (p * m) = 0`. -/
theorem charpoly_seirJacobian_endemicEquilibrium_general {params : Params} (hp : params.IsPos)
    (hR : 1 < R0u params) :
    (seirJacobian params (endemicEquilibrium params)).charpoly =
      (X + C params.μc) *
        (endemicRuralBlockAt params (endemicPop params) (endemicEquilibrium params)).charpoly *
        (endemicCoupledBlock5 params).charpoly := by
  obtain ⟨hpop, _, _, hfeas⟩ := seirField_endemicEquilibrium hp hR
  let x := endemicEquilibrium params
  have hxN : totalPop x = endemicPop params := hpop
  have hN : totalPop x ≠ 0 := (mem_posPopRegion_iff.mp hfeas.2).ne'
  let J := popBasisMatrix * seirJacobian params x * popBasisInv
  rw [← charpoly_popBasis_conj (seirJacobian params x)]
  change J.charpoly = _
  have hbt_prop : J.BlockTriangular urbanEndemicBlockOrderGeneral := by
    intro i j hij
    dsimp [J]
    rw [popBasis_conj_seirJacobian_apply params hN]
    cases i <;> cases j <;>
      simp only [urbanEndemicBlockOrderGeneral] at hij <;>
      (try omega) <;>
      simp [seirJacobianFixedN_apply]
  have hbt := hbt_prop.charpoly
  have himg : Finset.image urbanEndemicBlockOrderGeneral Finset.univ = {0, 1, 2} := by decide
  rw [himg] at hbt
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    at hbt
  have h0 : (J.toSquareBlock urbanEndemicBlockOrderGeneral 0).charpoly = X + C params.μc := by
    let e := blockSingletonEquiv urbanEndemicBlockOrderGeneral .Ru 0
      (by intro d; cases d <;> decide)
    rw [← Matrix.charpoly_reindex e, charpoly_fin_one_aux]
    simp [J, popBasis_conj_seirJacobian_apply params hN, Matrix.toSquareBlock_def, e,
      blockSingletonEquiv, sub_eq_add_neg]
  have h1 : (J.toSquareBlock urbanEndemicBlockOrderGeneral 1).charpoly =
      (endemicRuralBlockAt params (endemicPop params) x).charpoly :=
    charpoly_toSquareBlock_endemicRural params urbanEndemicBlockOrderGeneral 1
      (by intro d; cases d <;> decide) x (endemicPop params) hxN hN
  have h2 : (J.toSquareBlock urbanEndemicBlockOrderGeneral 2).charpoly =
      (endemicCoupledBlock5 params).charpoly := by
    rw [← Matrix.charpoly_reindex urbanBlockFiveEquiv]
    congr 1; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, popBasis_conj_seirJacobian_apply params hN, hxN, Matrix.toSquareBlock_def,
        urbanBlockFiveEquiv, endemicCoupledBlock5, seirJacobian_apply, seirJacobianFixedN_apply,
        x] <;> ring
  rw [hbt, h0, h1, h2, mul_assoc]

private def u5Mat : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 3 ∧ j = 4 then 1 else 0

private def u5Inv : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 3 ∧ j = 4 then -1 else 0

private lemma u5Inv_mul_u5Mat : u5Inv * u5Mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u5Inv, u5Mat, Matrix.mul_apply, Fin.sum_univ_five]

private def coupledBlock5Of (lam s q muc d₁ pm k m γ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -muc
    | 0, 1 => -(d₁ - muc)
    | 1, 1 => -d₁
    | 1, 3 => pm
    | 1, 4 => pm
    | 2, 2 => -(γ + muc)
    | 2, 3 => k
    | 3, 0 => -q
    | 3, 2 => s
    | 3, 3 => -(k + muc + m)
    | 3, 4 => lam
    | 4, 0 => q
    | 4, 2 => -s
    | 4, 4 => -(lam + muc + m)
    | _, _ => 0

private lemma u5Mat_mul_apply (M : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    (u5Mat * M) i j = if i = 3 then M 3 j + M 4 j else M i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> simp [u5Mat]

private lemma mul_u5Inv_apply (M : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    (M * u5Inv) i j = if j = 4 then M i 4 - M i 3 else M i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases j <;> simp [u5Inv]; ring

private lemma charpoly_coupledBlock5Of (lam s q muc d₁ pm k m γ : ℝ) :
    (coupledBlock5Of lam s q muc d₁ pm k m γ).charpoly =
      (X + C muc) * ((X + C d₁) *
          ((X + C (γ + muc)) * (X + C (k + muc + m)) * (X + C (lam + muc + m)) -
            C (k * s) * (X + C (muc + m)))) +
        C (d₁ - muc) * C pm * C (k * q) * (X + C (γ + muc)) := by
  let Mtilde := u5Mat * coupledBlock5Of lam s q muc d₁ pm k m γ * u5Inv
  have hMtilde : Mtilde = Matrix.of fun i j : Fin 5 ↦ match i, j with
      | 0, 0 => -muc
      | 0, 1 => -(d₁ - muc)
      | 1, 1 => -d₁
      | 1, 3 => pm
      | 2, 2 => -(γ + muc)
      | 2, 3 => k
      | 2, 4 => -k
      | 3, 3 => -(k + muc + m)
      | 3, 4 => k
      | 4, 0 => q
      | 4, 2 => -s
      | 4, 4 => -(lam + muc + m)
      | _, _ => 0 := by
    ext i j
    dsimp [Mtilde]
    rw [mul_u5Inv_apply, u5Mat_mul_apply, u5Mat_mul_apply, u5Mat_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [coupledBlock5Of]; ring
  have hconj : (coupledBlock5Of lam s q muc d₁ pm k m γ).charpoly = Mtilde.charpoly := by
    dsimp [Mtilde]
    rw [Matrix.charpoly_mul_comm (u5Mat * coupledBlock5Of lam s q muc d₁ pm k m γ) u5Inv,
      ← Matrix.mul_assoc, u5Inv_mul_u5Mat, Matrix.one_mul]
  rw [hconj, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, Fin.isValue]
  have hM02 : (Matrix.charmatrix Mtilde) 0 2 = 0 := by simp [Matrix.charmatrix, hMtilde]
  have hM03 : (Matrix.charmatrix Mtilde) 0 3 = 0 := by simp [Matrix.charmatrix, hMtilde]
  have hM04 : (Matrix.charmatrix Mtilde) 0 4 = 0 := by simp [Matrix.charmatrix, hMtilde]
  rw [hM02, hM03, hM04]
  have hM00 : (Matrix.charmatrix Mtilde) 0 0 = X + C muc := by
    simp [Matrix.charmatrix, hMtilde, sub_eq_add_neg]
  have hM01 : (Matrix.charmatrix Mtilde) 0 1 = C (d₁ - muc) := by
    simp [Matrix.charmatrix, hMtilde]
  let S0 : Matrix (Fin 4) (Fin 4) ℝ[X] :=
    Matrix.submatrix (Matrix.charmatrix Mtilde) Fin.succ (Fin.succAbove 0)
  let S1 : Matrix (Fin 4) (Fin 4) ℝ[X] :=
    Matrix.submatrix (Matrix.charmatrix Mtilde) Fin.succ (Fin.succAbove 1)
  have hS0 : S0.det = (X + C d₁) *
      ((X + C (γ + muc)) * (X + C (k + muc + m)) * (X + C (lam + muc + m)) -
        C (k * s) * (X + C (muc + m))) := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
      Fin.val_two, pow_two]
    have hs1 : S0 0 1 = 0 := by simp [S0, Matrix.charmatrix, hMtilde]
    have hs3 : S0 0 3 = 0 := by simp [S0, Matrix.charmatrix, hMtilde]
    have hs2_col0 : (Matrix.submatrix S0 Fin.succ (Fin.succAbove 2)).det = 0 := by
      rw [Matrix.det_eq_zero_of_column_eq_zero 0]
      intro i; fin_cases i <;> simp [S0, Matrix.charmatrix, hMtilde]
    rw [hs1, hs3, hs2_col0]
    simp only [zero_mul, mul_zero, neg_zero, add_zero]
    have hs00 : S0 0 0 = X + C d₁ := by simp [S0, Matrix.charmatrix, hMtilde, sub_eq_add_neg]
    let A0 : Matrix (Fin 3) (Fin 3) ℝ[X] := Matrix.submatrix S0 Fin.succ (Fin.succAbove 0)
    have hA0 : A0 = Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => X + C (γ + muc) | 0, 1 => C (-k) | 0, 2 => C k
        | 1, 1 => X + C (k + muc + m) | 1, 2 => C (-k)
        | 2, 0 => C s | 2, 2 => X + C (lam + muc + m)
        | _, _ => 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A0, S0, Matrix.submatrix_apply, hMtilde, sub_eq_add_neg]
    change S0 0 0 * A0.det = _
    rw [hs00, hA0, Matrix.det_fin_three]
    simp only [Matrix.of_apply, map_neg, map_mul, map_add]
    ring
  have hS1 : S1.det = -C pm * (C (k * q) * (X + C (γ + muc))) := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    have ht0 : S1 0 0 = 0 := by simp [S1, Matrix.charmatrix, hMtilde]
    have ht1 : S1 0 1 = 0 := by
      have hidx : Fin.succAbove (1 : Fin 5) 1 = 2 := by decide
      simp [S1, hidx, Matrix.charmatrix, hMtilde]
    have ht3 : S1 0 3 = 0 := by
      have hidx : Fin.succAbove (1 : Fin 5) 3 = 4 := by decide
      simp [S1, hidx, Matrix.charmatrix, hMtilde]
    rw [ht0, ht1, ht3]
    simp only [zero_mul, mul_zero, zero_add, add_zero]
    have ht2 : S1 0 2 = C (-pm) := by
      have hidx : Fin.succAbove (1 : Fin 5) 2 = 3 := by decide
      simp [S1, hidx, Matrix.charmatrix, hMtilde]
    let A1 : Matrix (Fin 3) (Fin 3) ℝ[X] := Matrix.submatrix S1 Fin.succ (Fin.succAbove 2)
    have hA1 : A1 = Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 1 => X + C (γ + muc) | 0, 2 => C k
        | 1, 2 => C (-k)
        | 2, 0 => C (-q) | 2, 1 => C s | 2, 2 => X + C (lam + muc + m)
        | _, _ => 0 := by
      have hr : ∀ i : Fin 3, Fin.succ (Fin.succ i) = ![2, 3, 4] i := by
        intro i; fin_cases i <;> decide
      have hc : ∀ j : Fin 3, Fin.succAbove (1 : Fin 5) (Fin.succAbove 2 j) = ![0, 2, 4] j := by
        intro j; fin_cases j <;> decide
      refine Matrix.ext fun i j ↦ ?_
      change Matrix.charmatrix Mtilde (Fin.succ (Fin.succ i))
        (Fin.succAbove 1 (Fin.succAbove 2 j)) = _
      rw [hr i, hc j]
      fin_cases i <;> fin_cases j <;> simp [Matrix.charmatrix, hMtilde, sub_eq_add_neg]
    rw [ht2, show (S1.submatrix Fin.succ (Fin.succAbove 2)).det = A1.det from rfl,
      hA1, Matrix.det_fin_three]
    simp only [Matrix.of_apply, map_neg, map_mul, map_add]
    ring
  simp only [zero_mul, mul_zero, add_zero]
  rw [hM00, hM01,
    show ((Matrix.charmatrix Mtilde).submatrix Fin.succ (Fin.succAbove 0)).det = S0.det from rfl,
    show ((Matrix.charmatrix Mtilde).submatrix Fin.succ (Fin.succAbove 1)).det = S1.det from rfl,
    hS0, hS1]
  simp only [Fin.val_zero, Fin.val_one, map_add, map_mul, map_sub]
  ring

private noncomputable def endemicCoupledPoly5 (params : Params) : ℝ[X] :=
  let x := endemicEquilibrium params
  let N := endemicPop params
  let lam := params.β * x .Iu / N
  let e := params.μc + params.m
  let a := params.k + params.μc + params.m
  let c := params.γ + params.μc
  let α := (a * c / params.β) * (params.d₁ - params.μc) * (params.p * params.m)
  X * (X + C e) * (X + C (a + c)) * (X + C params.μc) * (X + C params.d₁) +
    C lam * (X + C c) * (X + C params.μc) * (X + C params.d₁) * (X + C a) +
    C (lam * α) * (X + C c)

private lemma charpoly_endemicCoupledBlock5 {params : Params} (hp : params.IsPos)
    (hR : 1 < R0u params) :
    (endemicCoupledBlock5 params).charpoly = endemicCoupledPoly5 params := by
  obtain ⟨hpop, _, _, hfeas⟩ := seirField_endemicEquilibrium hp hR
  have hN : endemicPop params ≠ 0 := (hpop ▸ (mem_posPopRegion_iff.mp hfeas.2).ne')
  have hβ := hp.2.1.ne'; have hk := hp.2.2.2.2.2.2.1.ne'
  have hSu : (endemicEquilibrium params) .Su =
      (params.γ + params.μc) * endemicPop params * (params.k + params.m + params.μc) /
        (params.k * params.β) := by
    simp only [endemicEquilibrium_def, fixedNUrbanEndemic_def, mkState_Su,
      fixedNUrbanEndemicSu_def]
  have hks : params.k * (params.β * (endemicEquilibrium params) .Su / endemicPop params) =
      (params.k + params.μc + params.m) * (params.γ + params.μc) := by
    rw [hSu]; field_simp [hN, hβ, hk]; ring
  have hkq : params.k * (params.β * (endemicEquilibrium params) .Su *
        (endemicEquilibrium params) .Iu / endemicPop params ^ 2) =
      (params.β * (endemicEquilibrium params) .Iu / endemicPop params) *
        ((params.k + params.μc + params.m) * (params.γ + params.μc) / params.β) := by
    rw [hSu]; field_simp [hN, hβ, hk]; ring
  have hcb : endemicCoupledBlock5 params =
      coupledBlock5Of
        (params.β * (endemicEquilibrium params) .Iu / endemicPop params)
        (params.β * (endemicEquilibrium params) .Su / endemicPop params)
        (params.β * (endemicEquilibrium params) .Su *
          (endemicEquilibrium params) .Iu / endemicPop params ^ 2)
        params.μc params.d₁ (params.p * params.m) params.k params.m params.γ := rfl
  rw [hcb, charpoly_coupledBlock5Of, hks, hkq]
  dsimp only [endemicCoupledPoly5]
  simp only [map_mul, map_add, map_sub]
  ring

/-- The coupled `5 × 5` variable-population urban/total-population Jacobian block
`endemicCoupledBlock5 params` is Hurwitz stable unconditionally for all `params.IsPos`
with `1 < R0u params`. -/
theorem isHurwitzStable_endemicCoupledBlock5 {params : Params} (hp : params.IsPos)
    (hR : 1 < R0u params) : (endemicCoupledBlock5 params).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, charpoly_endemicCoupledBlock5 hp hR]
  have hμ := hp.2.2.1; have hm := hp.2.2.2.1; have hp0 := hp.2.2.2.2.1
  have hp1 := hp.2.2.2.2.2.1; have hk := hp.2.2.2.2.2.2.1
  have hγ := hp.2.2.2.2.2.2.2.1; have hd := hp.2.2.2.2.2.2.2.2
  have hβ := hp.2.1
  obtain ⟨hpop, _, hIu_pos, hfeas⟩ := seirField_endemicEquilibrium hp hR
  have hN_pos : 0 < endemicPop params := hpop ▸ mem_posPopRegion_iff.mp hfeas.2
  let lam := params.β * (endemicEquilibrium params) .Iu / endemicPop params
  have hlam : 0 < lam := by positivity
  let q := params.p * params.m
  let r := (1 - params.p) * params.m
  have hq : 0 ≤ q := by positivity
  have hr : 0 ≤ r := by dsimp [r]; nlinarith
  have h_dq_pos : 0 < params.d₁ + q := by linarith
  have h_ac_lt : (params.k + (params.μc + q + r)) * (params.γ + params.μc) / params.β <
      params.k * params.d₁ / (params.d₁ + q) := by
    have hR' := hR
    rw [R0u_eq_explicit hp.isBiological hp.1] at hR'
    have hden_pos : 0 < (params.γ + params.μc) * (params.k + params.m + params.μc) *
        (params.d₁ * params.μc + params.p * params.m * params.μc +
          (1 - params.p) * params.m * params.d₁) := by
      have : 0 < params.d₁ * params.μc + params.p * params.m * params.μc +
          (1 - params.p) * params.m * params.d₁ := by
        nlinarith [mul_pos hd hμ, mul_nonneg hq hμ.le, mul_nonneg hr hd.le]
      positivity
    rw [one_lt_div hden_pos] at hR'
    have ha_eq : params.k + (params.μc + q + r) = params.k + params.m + params.μc := by
      dsimp [q, r]; ring
    rw [ha_eq]
    have h_mul : (params.k + params.m + params.μc) * (params.γ + params.μc) * (params.d₁ + q) *
        params.μc < params.β * params.k * params.d₁ * params.μc := by
      have h1 : (params.k + params.m + params.μc) * (params.γ + params.μc) * (params.d₁ + q) *
          params.μc ≤ (params.γ + params.μc) * (params.k + params.m + params.μc) *
            (params.d₁ * params.μc + params.p * params.m * params.μc +
              (1 - params.p) * params.m * params.d₁) := by
        dsimp [q]
        nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ params.k + params.m + params.μc)
          (by positivity : 0 ≤ params.γ + params.μc)) (mul_nonneg hr hd.le)]
      linarith
    have h_mul2 : (params.k + params.m + params.μc) * (params.γ + params.μc) * (params.d₁ + q) <
        params.β * params.k * params.d₁ := by nlinarith
    rw [div_lt_div_iff₀ hβ h_dq_pos]; linarith
  intro z hz
  have hz' : aeval z
      (let e := params.μc + q + r
       let a := params.k + e
       let c := params.γ + params.μc
       let α := (a * c / params.β) * (params.d₁ - params.μc) * q
       X * (X + C e) * (X + C (a + c)) * (X + C params.μc) * (X + C params.d₁) +
         C lam * (X + C c) * (X + C params.μc) * (X + C params.d₁) * (X + C a) +
         C (lam * α) * (X + C c)) = 0 := by
    convert hz using 2
    dsimp only [endemicCoupledPoly5, lam, q, r]
    congr 2 <;> ring_nf
  exact coupledFivePoly_roots_re_neg hβ hlam hμ hd hq hr hk hγ h_ac_lt hz'

/-- Whenever `params.IsPos` and `1 < R0u params`, `seirJacobian params (endemicEquilibrium params)`
is Hurwitz stable (without any decoupling assumption `(d₁ - μc) * (p * m) = 0`). -/
theorem isHurwitzStable_seirJacobian_endemicEquilibrium {params : Params} (hp : params.IsPos)
    (hR : 1 < R0u params) :
    (seirJacobian params (endemicEquilibrium params)).IsHurwitzStable := by
  obtain ⟨hN_pos, _, _⟩ := endemicPop_mem_Ioo hp hR
  obtain ⟨_, _, hIu_pos, _⟩ := seirField_endemicEquilibrium hp hR
  have hIu : 0 < fixedNUrbanEndemicIu params (endemicPop params) := by
    simpa only [endemicEquilibrium_def, fixedNUrbanEndemic_def, mkState_Iu] using hIu_pos
  have hBr := isHurwitzStable_endemicRuralBlock_fixedNUrban hp hN_pos hIu
  rw [← endemicEquilibrium_def] at hBr
  have hB5 := isHurwitzStable_endemicCoupledBlock5 hp hR
  have hμ := hp.2.2.1
  rw [Matrix.isHurwitzStable_iff, charpoly_seirJacobian_endemicEquilibrium_general hp hR]
  intro z hz
  simp only [map_mul, map_add, aeval_X, aeval_C, mul_eq_zero] at hz
  rcases hz with ((h1 | h2) | h3)
  · rw [eq_neg_of_add_eq_zero_left h1]; norm_num; exact hμ
  · exact Matrix.isHurwitzStable_iff.mp hBr z h2
  · exact Matrix.isHurwitzStable_iff.mp hB5 z h3

/-- **Local asymptotic stability of `endemicEquilibrium params` for global SEIR solutions**
whenever `params.IsPos` and `1 < R0u params` (unconditionally without any decoupling
hypothesis `(params.d₁ - params.μc) * (params.p * params.m) = 0`). -/
theorem endemicEquilibrium_localExpStable_globalSEIRSol {params : Params} (hp : params.IsPos)
    (hR : 1 < R0u params) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x₀ : EuclideanSpace ℝ Compartment, ‖x₀ - endemicEquilibrium params‖ < δ →
        ∀ x : ℝ → EuclideanSpace ℝ Compartment, IsGlobalSEIRSol params x₀ x →
          (∀ t ≥ (0 : ℝ), ‖x t - endemicEquilibrium params‖ < r ∧
            ‖x t - endemicEquilibrium params‖ ≤
              K * Real.exp (-α * t) * ‖x₀ - endemicEquilibrium params‖) ∧
          Tendsto x atTop (𝓝 (endemicEquilibrium params)) := by
  obtain ⟨_, hfield, _, hfeas⟩ := seirField_endemicEquilibrium hp hR
  have hA : (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (seirJacobian params (endemicEquilibrium params))).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr
      (isHurwitzStable_seirJacobian_endemicEquilibrium hp hR)
  obtain ⟨δ, hδ, K, hK, α, hα, hdec_ball⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr hfield
      (hasFDerivAt_seirField params hfeas.2) hA
  refine ⟨δ, hδ, K, hK, α, hα, fun x₀ hx₀ x hx_sol ↦ ?_⟩
  have hdec' := hdec_ball x hx_sol.continuousOn (fun t ht ↦ hx_sol.hasDerivWithinAt ht)
    (hx_sol.apply_zero.symm ▸ hx₀)
  refine ⟨by simpa only [hx_sol.apply_zero] using hdec', ?_⟩
  have h_bound : Tendsto (fun t : ℝ ↦
      K * Real.exp (-α * t) * ‖x 0 - endemicEquilibrium params‖) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)
    simpa only [mul_zero, zero_mul] using
      (hexp.const_mul K).mul_const ‖x 0 - endemicEquilibrium params‖
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hdec' t ht).2) h_bound)

/-- Non-vacuity witness: there exist strictly positive parameters `params` with `0 < params.m`,
`0 < params.p`, `params.p < 1`, `1 < R0u params`, and `endemicEquilibrium params` strictly positive
in all nine compartments and locally exponentially stable for `IsGlobalSEIRSol params`. -/
theorem exists_endemicEquilibrium_localExpStable_witness :
    ∃ params : Params, params.IsPos ∧ 0 < params.m ∧ 0 < params.p ∧ params.p < 1 ∧
      1 < R0u params ∧
      0 < (endemicEquilibrium params) .Iu ∧ 0 < (endemicEquilibrium params) .Ir ∧
      (seirJacobian params (endemicEquilibrium params)).IsHurwitzStable := by
  let q : Params := ⟨100, 20, 1, 1, 1 / 2, 1, 1, 1⟩
  have hq : q.IsPos := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hR0u : 1 < R0u q := by
    rw [R0u_eq_explicit hq.isBiological hq.1]; norm_num [q]
  obtain ⟨_, _, hIu_pos, _⟩ := seirField_endemicEquilibrium hq hR0u
  obtain ⟨hN_pos, _, _⟩ := endemicPop_mem_Ioo hq hR0u
  have hIu : 0 < fixedNUrbanEndemicIu q (endemicPop q) := by
    simpa only [endemicEquilibrium_def, fixedNUrbanEndemic_def, mkState_Iu] using hIu_pos
  have hIr_pos : 0 < (endemicEquilibrium q) .Ir := by
    simpa only [endemicEquilibrium_def, fixedNUrbanEndemic_def, mkState_Ir] using
      (erratum_chapter03_endemic_discrepancies.2.1 hq hN_pos hIu (by norm_num [q])).1
  exact ⟨q, hq, by norm_num [q], by norm_num [q], by norm_num [q], hR0u, hIu_pos, hIr_pos,
    isHurwitzStable_seirJacobian_endemicEquilibrium hq hR0u⟩

/-- Non-vacuity witness for a **coupled, non-decoupled** parameter regime (`d₁ ≠ μc`, `0 < p < 1`,
`0 < m`) where `1 < R0u params`, `endemicEquilibrium params` is strictly positive in both infected
compartments, `seirJacobian params (endemicEquilibrium params)` is Hurwitz stable, and
`endemicEquilibrium params` is locally exponentially stable for `IsGlobalSEIRSol params`. -/
theorem exists_nondecoupled_endemicEquilibrium_localExpStable_witness :
    ∃ params : Params, params.IsPos ∧ params.d₁ ≠ params.μc ∧
      0 < params.m ∧ 0 < params.p ∧ params.p < 1 ∧ 1 < R0u params ∧
      0 < (endemicEquilibrium params) .Iu ∧ 0 < (endemicEquilibrium params) .Ir ∧
      (seirJacobian params (endemicEquilibrium params)).IsHurwitzStable ∧
      ∀ {r : ℝ}, 0 < r →
        ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
          ∀ x₀ : EuclideanSpace ℝ Compartment, ‖x₀ - endemicEquilibrium params‖ < δ →
            ∀ x : ℝ → EuclideanSpace ℝ Compartment, IsGlobalSEIRSol params x₀ x →
              (∀ t ≥ (0 : ℝ), ‖x t - endemicEquilibrium params‖ < r ∧
                ‖x t - endemicEquilibrium params‖ ≤
                  K * Real.exp (-α * t) * ‖x₀ - endemicEquilibrium params‖) ∧
              Tendsto x atTop (𝓝 (endemicEquilibrium params)) := by
  let q : Params := ⟨100, 20, 1, 1, 1 / 2, 1, 1, 2⟩
  have hq : q.IsPos := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hR0u : 1 < R0u q := by
    rw [R0u_eq_explicit hq.isBiological hq.1]; norm_num [q]
  obtain ⟨_, _, hIu_pos, _⟩ := seirField_endemicEquilibrium hq hR0u
  obtain ⟨hN_pos, _, _⟩ := endemicPop_mem_Ioo hq hR0u
  have hIu : 0 < fixedNUrbanEndemicIu q (endemicPop q) := by
    simpa only [endemicEquilibrium_def, fixedNUrbanEndemic_def, mkState_Iu] using hIu_pos
  have hIr_pos : 0 < (endemicEquilibrium q) .Ir := by
    simpa only [endemicEquilibrium_def, fixedNUrbanEndemic_def, mkState_Ir] using
      (erratum_chapter03_endemic_discrepancies.2.1 hq hN_pos hIu (by norm_num [q])).1
  exact ⟨q, hq, by norm_num [q], by norm_num [q], by norm_num [q], by norm_num [q],
    hR0u, hIu_pos, hIr_pos,
    isHurwitzStable_seirJacobian_endemicEquilibrium hq hR0u,
    fun {r} hr ↦ endemicEquilibrium_localExpStable_globalSEIRSol hq hR0u hr⟩

end VariableNStability

/-! ## 4. Section 4.3 Initial States and Table 4.3 / Printed `E₁` Discrepancy Witness -/

section Sec43Discrepancies

/-- Four initial states simulated in Section 4.3.1 (`chapter04.tex:175, 197, 218, 239`). -/
def sec43InitialStates : Fin 4 → EuclideanSpace ℝ Compartment
  | 0 => mkState 100 85 50 20 10 100 85 50 20
  | 1 => mkState 150 85 100 20 10 100 85 80 20
  | 2 => mkState 90 85 60 20 10 100 85 70 20
  | 3 => mkState 200 95 50 40 10 100 85 80 20

/-- Defining equality for `sec43InitialStates`. -/
theorem sec43InitialStates_def :
    sec43InitialStates = fun i : Fin 4 ↦ match i with
      | 0 => mkState 100 85 50 20 10 100 85 50 20
      | 1 => mkState 150 85 100 20 10 100 85 80 20
      | 2 => mkState 90 85 60 20 10 100 85 70 20
      | 3 => mkState 200 95 50 40 10 100 85 80 20 := by
  funext i; fin_cases i <;> rfl

/-- Infected-equilibrium vector printed in Section 4.3.1 (`chapter04.tex:167, 190, 210, 231`). -/
noncomputable def sec43PrintedE1 : EuclideanSpace ℝ Compartment :=
  mkState 4364.05 24.45 35.04 22.35 2705.25 704.48 45.22 37.53 28.21

/-- Defining equality for `sec43PrintedE1`. -/
theorem sec43PrintedE1_def :
    sec43PrintedE1 = mkState 4364.05 24.45 35.04 22.35 2705.25 704.48 45.22 37.53 28.21 := by
  rfl

/-- **Source discrepancy witness for Section 4.3.1 (`chapter04.tex:135-167, 175-240`)**:
1. Table 4.3 (`paperParams p`, `p ∈ [0, 1]`) satisfies `R0 (paperParams p) < 1 / 100 ≠ 1.514`
   (contradicting `R₀ > 1` and `R₀ ≈ 1.514`), admits no infected equilibrium in
   `ODE.nonnegOrthant Compartment ∩ posPopRegion`, and sends the unique global trajectory from
   every one of the four Section 4.3 initial states `sec43InitialStates i` to `dfe (paperParams p)`.
2. For any parameter set `q : Params` sharing Table 4.3's `(γ, μc, k) = (0.0714, 0.0062, 0.1961)`
   and any `N : ℝ`, `sec43PrintedE1` fails the equilibrium equations in `.Iu` and `.Ru`
   (so `seirFieldFixedN q N sec43PrintedE1 ≠ 0` and `seirField q sec43PrintedE1 ≠ 0`). -/
theorem erratum_sec43_table43_and_E1_discrepancies :
    (∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      R0 (paperParams p) < 1 / 100 ∧ R0 (paperParams p) ≠ 1.514 ∧
      (∀ i : Fin 4, sec43InitialStates i ∈ posFeasibleRegion (paperParams p) ∧
        ∃ x : ℝ → EuclideanSpace ℝ Compartment,
          IsGlobalSEIRSol (paperParams p) (sec43InitialStates i) x ∧
          Tendsto x atTop (𝓝 (dfe (paperParams p))))) ∧
    (∀ (q : Params) (N : ℝ), q.γ = 0.0714 → q.μc = 0.0062 → q.k = 0.1961 →
      seirFieldFixedN q N sec43PrintedE1 .Iu ≠ 0 ∧
      seirFieldFixedN q N sec43PrintedE1 .Ru ≠ 0 ∧
      seirFieldFixedN q N sec43PrintedE1 ≠ 0 ∧
      seirField q sec43PrintedE1 ≠ 0) := by
  refine ⟨fun {p} hp0 hp1 ↦ ?_, fun q N hγ hμ hk ↦ ?_⟩
  · have hp := paperParams_isPos hp0 hp1
    have hr0 := (erratum_sec42_dfe_discrepancies hp0 hp1).1.1
    refine ⟨hr0, by linarith, fun i ↦ ?_⟩
    have hpos : ∀ c : Compartment, 0 < sec43InitialStates i c := fun c ↦ by
      fin_cases i <;> cases c <;> simp [sec43InitialStates]
    have hpop : 0 < totalPop (sec43InitialStates i) ∧
        totalPop (sec43InitialStates i) ≤ 700 := by
      fin_cases i <;> simp [sec43InitialStates] <;> norm_num
    have hmem : sec43InitialStates i ∈ posFeasibleRegion (paperParams p) := by
      refine ⟨⟨fun c ↦ (hpos c).le, ?_⟩, mem_posPopRegion_iff.mpr hpop.1⟩
      have hbd : (700 : ℝ) ≤ (paperParams p).b₁ / (paperParams p).minDeathRate := by
        simp only [Params.minDeathRate_def, paperParams_b₁, paperParams_μc, paperParams_d₁]
        norm_num
      linarith [hpop.2]
    obtain ⟨x, hx, -, -⟩ := existsUnique_globalSEIRSol_pos hp.isBiological hpos
    exact ⟨hmem, x, hx, paperParams_dfe_globalAttractor hp0 hp1 hmem.1.1 hx⟩
  · have hIu : seirFieldFixedN q N sec43PrintedE1 .Iu ≠ 0 := by
      simp only [seirFieldFixedN_Iu, sec43PrintedE1, mkState_Eu, mkState_Iu, hk, hγ, hμ]
      norm_num
    have hRu : seirFieldFixedN q N sec43PrintedE1 .Ru ≠ 0 := by
      simp only [seirFieldFixedN_Ru, sec43PrintedE1, mkState_Iu, mkState_Ru, hγ, hμ]
      norm_num
    refine ⟨hIu, hRu, fun h0 ↦ hRu (by simpa using congrFun (congrArg WithLp.ofLp h0) .Ru),
      fun h0 ↦ hRu (by
        rw [seirField_def] at h0
        have := congrFun (congrArg WithLp.ofLp h0) .Ru
        simpa [seirFieldFixedN_Ru] using this)⟩

end Sec43Discrepancies

end Papers.arxiv_2205_05618
