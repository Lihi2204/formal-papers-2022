module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Local-basis Difference
   Potentials Method for elliptic PDEs in complex geometry", arXiv:2211.06133 (v1),
   https://arxiv.org/abs/2211.06133, DOI: https://doi.org/10.1016/j.jcp.2023.112246. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06133.BoundarySystems

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Max-Norm Convergence of Difference Potentials in 1D and 2D

Formalization of the Section 3 potential-convergence theory (`tex/`
`theory.tex:1-245`) of Qing Xia, *Local-basis Difference Potentials Method for elliptic PDEs in
complex geometry* (`arXiv:2211.06133v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Continuous and discrete potentials**:
   `contDiffPotential`, `discDiffPotentialN0`, `discDiffPotentialN0_op`,
   `diffPotential_eq_discDiffPotentialN0_on_nPlus`, and `contDiffPotential_chiD_vanishes`.
2. **Centered second-order Taylor truncation bound**: `abs_op1DO2_sub_iteratedDeriv_two_le`.
3. **Unconditional `ℓ^∞` stability on `N⁰` and discrete maximum principle on `N⁺`**:
   `abs_le_on_nZero_of_homBC1DO2`, `abs_le_on_nZero_of_homBC2DO2`, `abs_le_on_nPlus_1dO2`,
   `abs_le_on_nPlus_2dO2`.
4. **Operator approximation lemma**: `lemma_lap`, `lemma_lap_1dO2`,
   `lemma_lap_2dO2`, `lemma_lap_1dO2_contDiff`.
5. **Callback-free density-perturbation lemma & counterexample**:
   `lemma_ugamma_1dO2`, `lemma_ugamma_2dO2`, `zeroExt_laplacian_jump_counterexample`.
6. **Callback-free main convergence theorems & non-BEP counterexample**:
   `thm_conv_1dO2`, `thm_conv_2dO2`, `thm_conv_discreteGreen_1dO2`, `thm_conv_discreteGreen_2dO2`,
   `thm_conv_non_bep_spike`, `thm_conv_non_bep_counterexample`.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2211_06133

/-! ### 1. Continuous and Discrete Potentials (`eqn:potential2`, `eqn:diff_potential2`) -/

section Potentials

/-- Continuous differential potential `P_{DΓ} v_Γ = v - z`, where `z = \tilde{G}(\chi_Ω L v)`
(`theory.tex:36`). -/
def contDiffPotential {X : Type*} (v z : X → ℝ) (x : X) : ℝ := v x - z x

theorem contDiffPotential_def {X : Type*} (v z : X → ℝ) :
    contDiffPotential v z = fun x ↦ v x - z x := by rfl

@[simp, grind =]
theorem contDiffPotential_apply {X : Type*} (v z : X → ℝ) (x : X) :
    contDiffPotential v z x = v x - z x := by rfl

/-- Discrete difference potential on `N⁰` associated to `v : G → ℝ` (`theory.tex:63`,
): `P_{N⁰γ} v = v - aux.solve (χ_{M⁺} (L_h v))`. -/
def discDiffPotentialN0 {G : Type*} [DecidableEq G] {grid : StencilGrid G}
    (aux : AuxProblem grid) (mPlus : Finset G) (v : G → ℝ) (x : G) : ℝ :=
  v x - aux.solve (fun y ↦ if y ∈ mPlus then aux.op v y else 0) x

theorem discDiffPotentialN0_def {G : Type*} [DecidableEq G] {grid : StencilGrid G}
    (aux : AuxProblem grid) (mPlus : Finset G) (v : G → ℝ) :
    discDiffPotentialN0 aux mPlus v =
      fun x ↦ v x - aux.solve (fun y ↦ if y ∈ mPlus then aux.op v y else 0) x := by rfl

@[simp, grind =]
theorem discDiffPotentialN0_apply {G : Type*} [DecidableEq G] {grid : StencilGrid G}
    (aux : AuxProblem grid) (mPlus : Finset G) (v : G → ℝ) (x : G) :
    discDiffPotentialN0 aux mPlus v x =
      v x - aux.solve (fun y ↦ if y ∈ mPlus then aux.op v y else 0) x := by rfl

/-- On `M⁰`, `L_h (P_{N⁰γ} v) = χ_{M⁻} (L_h v)` (in particular, `0` on `M⁺`). -/
theorem discDiffPotentialN0_op {G : Type*} [DecidableEq G] {grid : StencilGrid G}
    (aux : AuxProblem grid) (mPlus : Finset G) (v : G → ℝ) {x : G} (hx : x ∈ grid.m0) :
    aux.op (discDiffPotentialN0 aux mPlus v) x = if x ∈ mPlus then 0 else aux.op v x := by
  have hsub : discDiffPotentialN0 aux mPlus v =
      v + (-1 : ℝ) • aux.solve (fun y ↦ if y ∈ mPlus then aux.op v y else 0) := by
    ext y; simp [discDiffPotentialN0_apply, sub_eq_add_neg]
  rw [hsub, aux.op_add, aux.op_smul, aux.op_solve _ x hx]; split_ifs <;> ring

/-- Linearity of `discDiffPotentialN0` under subtraction on `N⁰`. -/
theorem discDiffPotentialN0_sub_on_nZero {G : Type*} [DecidableEq G] {grid : StencilGrid G}
    (aux : AuxProblem grid) (mPlus : Finset G) (v₁ v₂ : G → ℝ) {x : G} (hx : x ∈ nZero grid) :
    discDiffPotentialN0 aux mPlus (v₁ - v₂) x =
      discDiffPotentialN0 aux mPlus v₁ x - discDiffPotentialN0 aux mPlus v₂ x := by
  have hvsub : v₁ - v₂ = v₁ + (-1 : ℝ) • v₂ := by ext y; simp [sub_eq_add_neg]
  have hq : (fun y ↦ if y ∈ mPlus then aux.op (v₁ - v₂) y else 0) =
      (fun y ↦ if y ∈ mPlus then aux.op v₁ y else 0) +
        (-1 : ℝ) • (fun y ↦ if y ∈ mPlus then aux.op v₂ y else 0) := by
    ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvsub, aux.op_add, aux.op_smul]
    split_ifs <;> ring
  have hmem : x ∈ grid.m0.biUnion grid.stencil := by rwa [← nZero_def]
  simp only [discDiffPotentialN0_apply, Pi.sub_apply, hq]
  rw [aux.solve_add_on_nZero _ _ x hmem, Pi.add_apply,
    aux.solve_smul_on_nZero (-1) _ x hmem, Pi.smul_apply, smul_eq_mul]; ring

/-- Restriction identity `P_{N⁺γ} v_γ = Tr_{N⁺} P_{N⁰γ} u` (`theory.tex:69`) whenever `u : G → ℝ`
has boundary trace `Tr_γ u = v_γ`. -/
theorem diffPotential_eq_discDiffPotentialN0_on_nPlus {G : Type*} [DecidableEq G]
    {grid : StencilGrid G} (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0)
    (v_γ : gamma grid mPlus → ℝ) {u : G → ℝ}
    (hu_tr : traceOn (gamma grid mPlus) u = v_γ) {x : G} (hx : x ∈ nPlus grid mPlus) :
    diffPotential aux mPlus v_γ x = discDiffPotentialN0 aux mPlus u x := by
  rw [diffPotential_eq_sub_solve_on_nPlus aux hmPlus hnPlus v_γ hu_tr hx, discDiffPotentialN0_apply]
  congr 2; ext y; rw [indicatorOn_apply]; split_ifs <;> ring

/-- **Source erratum witness (`theory.tex:36`, )**: using `X_D` in place of
`X_Ω` yields `z = v` on `N⁰` under `aux.homBC v`, collapsing `contDiffPotential v z` to `0`. -/
theorem contDiffPotential_chiD_vanishes {G : Type*} [DecidableEq G] {grid : StencilGrid G}
    (aux : AuxProblem grid) {v : G → ℝ} (hv : aux.homBC v) :
    ∀ x ∈ nZero grid, contDiffPotential v (aux.solve (aux.op v)) x = 0 := by
  intro x hx
  have hmem : x ∈ grid.m0.biUnion grid.stencil := by rwa [← nZero_def]
  rw [contDiffPotential_apply, aux.eq_on_nZero_of_isSolution (aux.isSolution_solve (aux.op v))
    ⟨fun _ _ ↦ rfl, hv⟩ x hmem, sub_self]

end Potentials

/-! ### 2. Centered Second-Order Taylor Truncation Bound -/

section TruncationBound

private lemma taylorWithinEval_univ_three (u : ℝ → ℝ) (x_c y : ℝ) :
    taylorWithinEval u 3 Set.univ x_c y =
      u x_c + (y - x_c) * iteratedDeriv 1 u x_c + (y - x_c) ^ 2 / 2 * iteratedDeriv 2 u x_c +
        (y - x_c) ^ 3 / 6 * iteratedDeriv 3 u x_c := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    smul_eq_mul, Nat.factorial]; norm_num; ring

/-- Centered second-order finite-difference truncation error bound: if `u : ℝ → ℝ` is `C⁴` on
`[x_j - h, x_j + h]` (`x_j = x₀ + j h`, `h > 0`) with `|u⁽⁴⁾(t)| ≤ M₄`, then
`|op1DO2 h (fun k ↦ u (x₀ + k h)) j - u''(x_j)| ≤ (M₄ / 12) * h²`. -/
theorem abs_op1DO2_sub_iteratedDeriv_two_le {h : ℝ} (hh : 0 < h) (j : ℤ) (x₀ M₄ : ℝ) (u : ℝ → ℝ)
    (hu : ContDiffOn ℝ 4 u (Set.Icc (x₀ + (j : ℝ) * h - h) (x₀ + (j : ℝ) * h + h)))
    (hM₄ : ∀ t ∈ Set.Icc (x₀ + (j : ℝ) * h - h) (x₀ + (j : ℝ) * h + h),
      |iteratedDeriv 4 u t| ≤ M₄) :
    |op1DO2 h (fun k ↦ u (x₀ + (k : ℝ) * h)) j - iteratedDeriv 2 u (x₀ + (j : ℝ) * h)| ≤
      (M₄ / 12) * h ^ 2 := by
  set x_c : ℝ := x₀ + (j : ℝ) * h
  have hu3 : ContDiffAt ℝ 3 u x_c :=
    (hu.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le (by norm_num)
  have hsub_pos : Set.uIcc x_c (x_c + h) ⊆ Set.Icc (x_c - h) (x_c + h) := by
    rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hsub_neg : Set.uIcc x_c (x_c - h) ⊆ Set.Icc (x_c - h) (x_c + h) := by
    rw [Set.uIcc_of_ge (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith)
  have hne_pos : x_c ≠ x_c + h := by linarith
  have hne_neg : x_c ≠ x_c - h := by linarith
  obtain ⟨ξ₁, hξ₁, hrem₁⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_pos (hu.mono hsub_pos)
  obtain ⟨ξ₂, hξ₂, hrem₂⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_neg (hu.mono hsub_neg)
  rw [TauCeti.taylorWithinEval_uIcc_eq_univ hne_pos hu3, taylorWithinEval_univ_three] at hrem₁
  rw [TauCeti.taylorWithinEval_uIcc_eq_univ hne_neg hu3, taylorWithinEval_univ_three] at hrem₂
  have hξ₁_mem : ξ₁ ∈ Set.Icc (x_c - h) (x_c + h) := by
    rw [Set.uIoo_of_lt (by linarith)] at hξ₁; exact ⟨by linarith [hξ₁.1], by linarith [hξ₁.2]⟩
  have hξ₂_mem : ξ₂ ∈ Set.Icc (x_c - h) (x_c + h) := by
    rw [Set.uIoo_of_gt (by linarith)] at hξ₂; exact ⟨by linarith [hξ₂.1], by linarith [hξ₂.2]⟩
  have hfac : ((3 + 1).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac] at hrem₁ hrem₂
  have hx_pred : x₀ + ((j - 1 : ℤ) : ℝ) * h = x_c - h := by dsimp [x_c]; push_cast; ring
  have hx_succ : x₀ + ((j + 1 : ℤ) : ℝ) * h = x_c + h := by dsimp [x_c]; push_cast; ring
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have hop_eq : op1DO2 h (fun k ↦ u (x₀ + (k : ℝ) * h)) j - iteratedDeriv 2 u x_c =
      (iteratedDeriv 4 u ξ₁ + iteratedDeriv 4 u ξ₂) / 24 * h ^ 2 := by
    rw [op1DO2_apply, hx_pred, hx_succ]
    have hu_pos : u (x_c + h) = u x_c + h * iteratedDeriv 1 u x_c +
        h ^ 2 / 2 * iteratedDeriv 2 u x_c + h ^ 3 / 6 * iteratedDeriv 3 u x_c +
        iteratedDeriv 4 u ξ₁ * h ^ 4 / 24 := by linarith
    have hu_neg : u (x_c - h) = u x_c - h * iteratedDeriv 1 u x_c +
        h ^ 2 / 2 * iteratedDeriv 2 u x_c - h ^ 3 / 6 * iteratedDeriv 3 u x_c +
        iteratedDeriv 4 u ξ₂ * h ^ 4 / 24 := by linarith
    rw [hu_pos, hu_neg]; dsimp only [x_c]; field_simp; ring
  rw [hop_eq, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_pos (pow_pos hh 2)]
  have hdiv_le : |iteratedDeriv 4 u ξ₁ + iteratedDeriv 4 u ξ₂| / 24 ≤ M₄ / 12 := by
    linarith [abs_add_le (iteratedDeriv 4 u ξ₁) (iteratedDeriv 4 u ξ₂),
      hM₄ ξ₁ hξ₁_mem, hM₄ ξ₂ hξ₂_mem]
  exact mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg h)

end TruncationBound

/-! ### 3. Unconditional `ℓ^∞` Stability on `N⁰` and Discrete Maximum Principle on `N⁺` -/

section StabilityAndMaxPrinciple

private lemma op2DO2Helmholtz_zero_eq_op2DO2 (h : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    op2DO2Helmholtz h 0 u p = op2DO2 h u p := by
  simp [op2DO2Helmholtz_apply, op2DO2_apply]

/-- Unconditional `ℓ^∞` inverse stability on `N⁰` for `op1DO2` under homogeneous Dirichlet BC
`homBC1DO2 N w`: if `|op1DO2 h w| ≤ B` on `M⁰`, then `|w| ≤ (((N + 1) h)² / 8) B` on `N⁰`. -/
theorem abs_le_on_nZero_of_homBC1DO2 {N : ℕ} {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    {w : ℤ → ℝ} (hw_bc : homBC1DO2 N w)
    (hw_op : ∀ x ∈ (uniform1DGrid N 1).m0, |op1DO2 h w x| ≤ B) :
    ∀ x ∈ nZero (uniform1DGrid N 1), |w x| ≤ (((N : ℝ) + 1) * h) ^ 2 / 8 * B := by
  intro x hx
  by_cases hxm0 : x ∈ (uniform1DGrid N 1).m0
  · rw [uniform1DGrid_m0, Finset.mem_Icc] at hxm0
    have hN : 0 < N := by omega
    let v : Fin N → ℝ := fun k ↦ w ((k.1 : ℤ) + 1)
    let idx : Fin N := ⟨(x - 1).toNat, by omega⟩
    have hx_eq : w x = v idx := by dsimp [v, idx]; congr 1; omega
    have hsup : Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (fun j ↦ |(l1d2h N h 0 *ᵥ v) j|) ≤ B := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [l1d2h_zero_mulVec_eq_op1DO2 N hh.ne' hw_bc j]
      exact hw_op _ (by rw [uniform1DGrid_m0, Finset.mem_Icc]; omega)
    rw [hx_eq]
    exact (l1d2h_linf_bound hN hh le_rfl v idx).trans
      (mul_le_mul_of_nonneg_left hsup (by positivity))
  · rw [(homBC1DO2_iff N w).mp hw_bc x (Finset.mem_sdiff.mpr ⟨hx, hxm0⟩), abs_zero]; positivity

/-- Unconditional `ℓ^∞` inverse stability on `N⁰` for `op2DO2` under homogeneous Dirichlet BC
`homBC2DO2 Nx Ny w`: if `|op2DO2 h w| ≤ B` on `M⁰`, then `|w| ≤ (((Nx + 1) h)² / 8) B` on `N⁰`. -/
theorem abs_le_on_nZero_of_homBC2DO2 {Nx Ny : ℕ} {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    {w : ℤ × ℤ → ℝ} (hw_bc : homBC2DO2 Nx Ny w)
    (hw_op : ∀ p ∈ (uniform2DGrid Nx Ny 1).m0, |op2DO2 h w p| ≤ B) :
    ∀ p ∈ nZero (uniform2DGrid Nx Ny 1), |w p| ≤ (((Nx : ℝ) + 1) * h) ^ 2 / 8 * B := by
  intro p hp
  by_cases hpm0 : p ∈ (uniform2DGrid Nx Ny 1).m0
  · rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hpm0
    have hNx : 0 < Nx := by omega
    have hNy : 0 < Ny := by omega
    let v : Fin Ny × Fin Nx → ℝ := fun r ↦ w ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1)
    let idx : Fin Ny × Fin Nx := (⟨(p.2 - 1).toNat, by omega⟩, ⟨(p.1 - 1).toNat, by omega⟩)
    have hp_eq : w p = v idx := by dsimp [v, idx]; congr 1; ext <;> dsimp <;> omega
    have hsup : Finset.univ.sup' ⟨(⟨0, hNy⟩, ⟨0, hNx⟩), Finset.mem_univ _⟩
        (fun j ↦ |(l2d2h Nx Ny h 0 *ᵥ v) j|) ≤ B := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [l2d2h_mulVec_eq_op2DO2Helmholtz Nx Ny hh.ne' 0 hw_bc j, op2DO2Helmholtz_zero_eq_op2DO2]
      refine hw_op _ ?_
      rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    rw [hp_eq]
    exact (l2d2h_linf_bound hNx hNy hh le_rfl v idx).trans
      (mul_le_mul_of_nonneg_left hsup (by positivity))
  · rw [(homBC2DO2_iff Nx Ny w).mp hw_bc p (Finset.mem_sdiff.mpr ⟨hp, hpm0⟩), abs_zero]
    positivity

private lemma barrier1D_bounds {N : ℕ} {h B₀ B' : ℝ} (hh : 0 < h) (hB' : 0 < B')
    {j : ℤ} (hj : j ∈ (uniform1DGrid N 1).m0) :
    let Φ := B₀ + (B' / 2) * ((j : ℝ) * h) * (((N : ℝ) + 1 - (j : ℝ)) * h)
    B₀ ≤ Φ ∧ Φ ≤ B₀ + (((N : ℝ) + 1) * h) ^ 2 / 8 * B' := by
  rw [uniform1DGrid_m0, Finset.mem_Icc] at hj
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
  have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj.2
  let a : ℝ := (j : ℝ) * h
  let c : ℝ := ((N : ℝ) + 1 - (j : ℝ)) * h
  have ha : 0 ≤ a := mul_nonneg (by linarith) hh.le
  have hc : 0 ≤ c := mul_nonneg (by linarith) hh.le
  have hsum : a + c = ((N : ℝ) + 1) * h := by dsimp [a, c]; ring
  have hamgm : 4 * (a * c) ≤ (((N : ℝ) + 1) * h) ^ 2 := by
    rw [← hsum]; nlinarith [sq_nonneg (a - c)]
  refine ⟨?_, ?_⟩
  · change B₀ ≤ B₀ + (B' / 2) * a * c
    linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ B' / 2) ha) hc]
  · change B₀ + (B' / 2) * a * c ≤ B₀ + (((N : ℝ) + 1) * h) ^ 2 / 8 * B'; nlinarith

private lemma le_on_nPlus_1dO2 {N : ℕ} {h B₀ B₁ : ℝ} (hh : 0 < h) (hB₁ : 0 ≤ B₁)
    {mPlus : Finset ℤ} (hmPlus : mPlus ⊆ (uniform1DGrid N 1).m0)
    (hnPlus : nPlus (uniform1DGrid N 1) mPlus ⊆ (uniform1DGrid N 1).m0)
    {w : ℤ → ℝ} (hw_op : ∀ x ∈ mPlus, -B₁ ≤ op1DO2 h w x)
    (hw_gm : ∀ y ∈ gammaMinus (uniform1DGrid N 1) mPlus, w y ≤ B₀) :
    ∀ x ∈ nPlus (uniform1DGrid N 1) mPlus, w x ≤ B₀ + (((N : ℝ) + 1) * h) ^ 2 / 8 * B₁ := by
  intro x hx
  let C : ℝ := (((N : ℝ) + 1) * h) ^ 2 / 8
  have hC : 0 < C := by dsimp [C]; positivity
  by_contra hlt
  replace hlt : B₀ + C * B₁ < w x := lt_of_not_ge hlt
  let ε : ℝ := (w x - (B₀ + C * B₁)) / (2 * C)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  let B' : ℝ := B₁ + ε
  have hB' : 0 < B' := add_pos_of_nonneg_of_pos hB₁ hε
  let Φ : ℤ → ℝ := fun j ↦ B₀ + (B' / 2) * ((j : ℝ) * h) * (((N : ℝ) + 1 - (j : ℝ)) * h)
  obtain ⟨x_star, hx_star, hmax⟩ :=
    Finset.exists_max_image (nPlus (uniform1DGrid N 1) mPlus) (fun z ↦ w z - Φ z) ⟨x, hx⟩
  have hCB' : B₀ + C * B' < w x := by
    have hmul : C * ε = (w x - (B₀ + C * B₁)) / 2 := by dsimp [ε]; field_simp [hC.ne']
    dsimp [B']; linarith
  have hpos_star : 0 < w x_star - Φ x_star := by
    have hΦx : Φ x ≤ B₀ + C * B' := (barrier1D_bounds (B₀ := B₀) hh hB' (hnPlus hx)).2
    linarith [hmax x hx]
  have hx_not_gm : x_star ∉ gammaMinus (uniform1DGrid N 1) mPlus := fun hgm ↦ by
    have hΦs : B₀ ≤ Φ x_star := (barrier1D_bounds (B₀ := B₀) hh hB' (hnPlus hx_star)).1
    linarith [hw_gm x_star hgm]
  have hx_mp : x_star ∈ mPlus :=
    (Finset.mem_union.mp (by rwa [← nPlus_eq_mPlus_union_gammaMinus hmPlus hnPlus])).resolve_right
      hx_not_gm
  have h1 := hmax (x_star - 1)
    (mem_nPlus.mpr ⟨x_star, hx_mp, by rw [uniform1DGrid_stencil, mem_stencil1D]; omega⟩)
  have h2 := hmax (x_star + 1)
    (mem_nPlus.mpr ⟨x_star, hx_mp, by rw [uniform1DGrid_stencil, mem_stencil1D]; omega⟩)
  have hop_Φ : op1DO2 h Φ x_star = -B' := by
    rw [op1DO2_apply]; dsimp [Φ]; push_cast; field_simp [hh.ne']; ring
  have hop_le : op1DO2 h w x_star - op1DO2 h Φ x_star ≤ 0 := by
    have heq : op1DO2 h w x_star - op1DO2 h Φ x_star =
        ((w (x_star - 1) - Φ (x_star - 1)) - 2 * (w x_star - Φ x_star) +
          (w (x_star + 1) - Φ (x_star + 1))) / h ^ 2 := by rw [op1DO2_apply, op1DO2_apply]; ring
    rw [heq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg h)
  linarith [hw_op x_star hx_mp, hop_Φ]

/-- Discrete maximum-principle bound on `N⁺` for `op1DO2` on arbitrary interior point sets
`mPlus ⊆ M⁰` with `N⁺ ⊆ M⁰` (no connectedness hypothesis required):
`|w| ≤ B₀ + (((N + 1) h)² / 8) B₁` on `N⁺` whenever `|op1DO2 h w| ≤ B₁` on `M⁺` and
`|w| ≤ B₀` on `γ⁻`. -/
theorem abs_le_on_nPlus_1dO2 {N : ℕ} {h B₀ B₁ : ℝ} (hh : 0 < h) (hB₁ : 0 ≤ B₁)
    {mPlus : Finset ℤ} (hmPlus : mPlus ⊆ (uniform1DGrid N 1).m0)
    (hnPlus : nPlus (uniform1DGrid N 1) mPlus ⊆ (uniform1DGrid N 1).m0)
    {w : ℤ → ℝ} (hw_op : ∀ x ∈ mPlus, |op1DO2 h w x| ≤ B₁)
    (hw_gm : ∀ y ∈ gammaMinus (uniform1DGrid N 1) mPlus, |w y| ≤ B₀) :
    ∀ x ∈ nPlus (uniform1DGrid N 1) mPlus,
      |w x| ≤ B₀ + (((N : ℝ) + 1) * h) ^ 2 / 8 * B₁ := by
  intro x hx
  have hup := le_on_nPlus_1dO2 hh hB₁ hmPlus hnPlus
    (fun z hz ↦ (abs_le.mp (hw_op z hz)).1) (fun y hy ↦ (abs_le.mp (hw_gm y hy)).2) x hx
  have hlow := le_on_nPlus_1dO2 (B₀ := B₀) (w := -w) hh hB₁ hmPlus hnPlus
    (fun z hz ↦ by
      have hop_neg : op1DO2 h (-w) z = -op1DO2 h w z := by
        simp only [op1DO2_apply, Pi.neg_apply]; ring
      rw [hop_neg]; linarith [(abs_le.mp (hw_op z hz)).2])
    (fun y hy ↦ by simp only [Pi.neg_apply]; linarith [(abs_le.mp (hw_gm y hy)).1]) x hx
  exact abs_le.mpr ⟨by simp only [Pi.neg_apply] at hlow; linarith, hup⟩

private lemma le_on_nPlus_2dO2 {Nx Ny : ℕ} {h B₀ B₁ : ℝ} (hh : 0 < h) (hB₁ : 0 ≤ B₁)
    {mPlus : Finset (ℤ × ℤ)} (hmPlus : mPlus ⊆ (uniform2DGrid Nx Ny 1).m0)
    (hnPlus : nPlus (uniform2DGrid Nx Ny 1) mPlus ⊆ (uniform2DGrid Nx Ny 1).m0)
    {w : ℤ × ℤ → ℝ} (hw_op : ∀ p ∈ mPlus, -B₁ ≤ op2DO2 h w p)
    (hw_gm : ∀ q ∈ gammaMinus (uniform2DGrid Nx Ny 1) mPlus, w q ≤ B₀) :
    ∀ p ∈ nPlus (uniform2DGrid Nx Ny 1) mPlus,
      w p ≤ B₀ + (((Nx : ℝ) + 1) * h) ^ 2 / 8 * B₁ := by
  intro p hp
  let C : ℝ := (((Nx : ℝ) + 1) * h) ^ 2 / 8
  have hC : 0 < C := by dsimp [C]; positivity
  by_contra hlt
  replace hlt : B₀ + C * B₁ < w p := lt_of_not_ge hlt
  let ε : ℝ := (w p - (B₀ + C * B₁)) / (2 * C)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  let B' : ℝ := B₁ + ε
  have hB' : 0 < B' := add_pos_of_nonneg_of_pos hB₁ hε
  let Φ : ℤ × ℤ → ℝ := fun q ↦
    B₀ + (B' / 2) * ((q.1 : ℝ) * h) * (((Nx : ℝ) + 1 - (q.1 : ℝ)) * h)
  have hΦ_bd : ∀ q ∈ (uniform2DGrid Nx Ny 1).m0, B₀ ≤ Φ q ∧ Φ q ≤ B₀ + C * B' := fun q hq ↦ by
    rw [uniform2DGrid_m0, Finset.mem_product] at hq
    exact barrier1D_bounds hh hB' (by rw [uniform1DGrid_m0]; exact hq.1)
  obtain ⟨p_star, hp_star, hmax⟩ :=
    Finset.exists_max_image (nPlus (uniform2DGrid Nx Ny 1) mPlus) (fun z ↦ w z - Φ z) ⟨p, hp⟩
  have hCB' : B₀ + C * B' < w p := by
    have hmul : C * ε = (w p - (B₀ + C * B₁)) / 2 := by dsimp [ε]; field_simp [hC.ne']
    dsimp [B']; linarith
  have hpos_star : 0 < w p_star - Φ p_star := by linarith [(hΦ_bd p (hnPlus hp)).2, hmax p hp]
  have hp_not_gm : p_star ∉ gammaMinus (uniform2DGrid Nx Ny 1) mPlus := fun hgm ↦ by
    linarith [(hΦ_bd p_star (hnPlus hp_star)).1, hw_gm p_star hgm]
  have hp_mp : p_star ∈ mPlus :=
    (Finset.mem_union.mp (by rwa [← nPlus_eq_mPlus_union_gammaMinus hmPlus hnPlus])).resolve_right
      hp_not_gm
  have hmem_nb (q : ℤ × ℤ) (hq : q ∈ stencil2D 1 p_star) :
      q ∈ nPlus (uniform2DGrid Nx Ny 1) mPlus :=
    mem_nPlus.mpr ⟨p_star, hp_mp, by rw [uniform2DGrid_stencil]; exact hq⟩
  have hxm := hmax (p_star.1 - 1, p_star.2) (hmem_nb _ (by rw [mem_stencil2D]; dsimp; omega))
  have hxp := hmax (p_star.1 + 1, p_star.2) (hmem_nb _ (by rw [mem_stencil2D]; dsimp; omega))
  have hym := hmax (p_star.1, p_star.2 - 1) (hmem_nb _ (by rw [mem_stencil2D]; dsimp; omega))
  have hyp := hmax (p_star.1, p_star.2 + 1) (hmem_nb _ (by rw [mem_stencil2D]; dsimp; omega))
  have hop_Φ : op2DO2 h Φ p_star = -B' := by
    rw [op2DO2_apply]; dsimp [Φ]; push_cast; field_simp [hh.ne']; ring
  have hop_le : op2DO2 h w p_star - op2DO2 h Φ p_star ≤ 0 := by
    have heq : op2DO2 h w p_star - op2DO2 h Φ p_star =
        ((w (p_star.1 - 1, p_star.2) - Φ (p_star.1 - 1, p_star.2)) +
          (w (p_star.1 + 1, p_star.2) - Φ (p_star.1 + 1, p_star.2)) +
          (w (p_star.1, p_star.2 - 1) - Φ (p_star.1, p_star.2 - 1)) +
          (w (p_star.1, p_star.2 + 1) - Φ (p_star.1, p_star.2 + 1)) -
          4 * (w p_star - Φ p_star)) / h ^ 2 := by rw [op2DO2_apply, op2DO2_apply]; ring
    rw [heq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg h)
  linarith [hw_op p_star hp_mp, hop_Φ]

/-- Discrete maximum-principle bound on `N⁺` for `op2DO2` on arbitrary complex 2D geometries
`mPlus ⊆ M⁰` with `N⁺ ⊆ M⁰`:
`|w| ≤ B₀ + (((Nx + 1) h)² / 8) B₁` on `N⁺` whenever `|op2DO2 h w| ≤ B₁` on `M⁺` and
`|w| ≤ B₀` on `γ⁻`. -/
theorem abs_le_on_nPlus_2dO2 {Nx Ny : ℕ} {h B₀ B₁ : ℝ} (hh : 0 < h) (hB₁ : 0 ≤ B₁)
    {mPlus : Finset (ℤ × ℤ)} (hmPlus : mPlus ⊆ (uniform2DGrid Nx Ny 1).m0)
    (hnPlus : nPlus (uniform2DGrid Nx Ny 1) mPlus ⊆ (uniform2DGrid Nx Ny 1).m0)
    {w : ℤ × ℤ → ℝ} (hw_op : ∀ p ∈ mPlus, |op2DO2 h w p| ≤ B₁)
    (hw_gm : ∀ q ∈ gammaMinus (uniform2DGrid Nx Ny 1) mPlus, |w q| ≤ B₀) :
    ∀ p ∈ nPlus (uniform2DGrid Nx Ny 1) mPlus,
      |w p| ≤ B₀ + (((Nx : ℝ) + 1) * h) ^ 2 / 8 * B₁ := by
  intro p hp
  have hup := le_on_nPlus_2dO2 hh hB₁ hmPlus hnPlus
    (fun z hz ↦ (abs_le.mp (hw_op z hz)).1) (fun y hy ↦ (abs_le.mp (hw_gm y hy)).2) p hp
  have hlow := le_on_nPlus_2dO2 (B₀ := B₀) (w := -w) hh hB₁ hmPlus hnPlus
    (fun z hz ↦ by
      have hop_neg : op2DO2 h (-w) z = -op2DO2 h w z := by
        simp only [op2DO2_apply, Pi.neg_apply]; ring
      rw [hop_neg]; linarith [(abs_le.mp (hw_op z hz)).2])
    (fun y hy ↦ by simp only [Pi.neg_apply]; linarith [(abs_le.mp (hw_gm y hy)).1]) p hp
  exact abs_le.mpr ⟨by simp only [Pi.neg_apply] at hlow; linarith, hup⟩

end StabilityAndMaxPrinciple

/-! ### 4. Operator Approximation Lemma -/

section LemmaLap

/-- **Lemma `lemma:lap` (`theory.tex:111-170`)**: abstract order-`p` operator approximation bound
on a general `AuxProblem`. -/
theorem lemma_lap {G : Type*} [DecidableEq G] {grid : StencilGrid G}
    (aux : AuxProblem grid) (mPlus : Finset G) {v z Lv : G → ℝ}
    {h C₁ C₂ C_inv : ℝ} {p : ℕ}
    (hh : 0 ≤ h) (hC₁ : 0 ≤ C₁)
    (hz_bc : aux.homBC z)
    (hv_trunc : ∀ x ∈ grid.m0, |aux.op v x - Lv x| ≤ C₁ * h ^ p)
    (hz_trunc : ∀ x ∈ grid.m0, |aux.op z x - (if x ∈ mPlus then Lv x else 0)| ≤ C₂ * h ^ p)
    (hinv : ∀ w : G → ℝ, aux.homBC w → (∀ x ∈ grid.m0, |aux.op w x| ≤ (C₁ + C₂) * h ^ p) →
      ∀ x ∈ nZero grid, |w x| ≤ C_inv * ((C₁ + C₂) * h ^ p)) :
    ∀ x ∈ nZero grid,
      |discDiffPotentialN0 aux mPlus v x - contDiffPotential v z x| ≤
        C_inv * (C₁ + C₂) * h ^ p := by
  let z_h : G → ℝ := aux.solve (fun y ↦ if y ∈ mPlus then aux.op v y else 0)
  let w : G → ℝ := z - z_h
  have hw_sub : w = z + (-1 : ℝ) • z_h := by ext y; simp [w, sub_eq_add_neg]
  have hw_bc : aux.homBC w := by
    rw [hw_sub]
    exact aux.homBC_add z ((-1 : ℝ) • z_h) hz_bc (aux.homBC_smul (-1) z_h (aux.homBC_solve _))
  have hw_op : ∀ x ∈ grid.m0, |aux.op w x| ≤ (C₁ + C₂) * h ^ p := by
    intro x hx
    rw [hw_sub, aux.op_add, aux.op_smul, aux.op_solve _ x hx]
    have hsplit : aux.op z x + -1 * (if x ∈ mPlus then aux.op v x else 0) =
        (aux.op z x - (if x ∈ mPlus then Lv x else 0)) -
          (if x ∈ mPlus then aux.op v x - Lv x else 0) := by split_ifs <;> ring
    rw [hsplit]
    have hterm2 : |(if x ∈ mPlus then aux.op v x - Lv x else 0)| ≤ C₁ * h ^ p := by
      split_ifs
      · exact hv_trunc x hx
      · rw [abs_zero]; exact mul_nonneg hC₁ (pow_nonneg hh p)
    calc |(aux.op z x - (if x ∈ mPlus then Lv x else 0)) -
            (if x ∈ mPlus then aux.op v x - Lv x else 0)|
        ≤ |aux.op z x - (if x ∈ mPlus then Lv x else 0)| +
            |(if x ∈ mPlus then aux.op v x - Lv x else 0)| := abs_sub _ _
      _ ≤ C₂ * h ^ p + C₁ * h ^ p := add_le_add (hz_trunc x hx) hterm2
      _ = (C₁ + C₂) * h ^ p := by ring
  intro x hx
  have hdiff : discDiffPotentialN0 aux mPlus v x - contDiffPotential v z x = w x := by
    simp only [discDiffPotentialN0_apply, contDiffPotential_apply, w, z_h, Pi.sub_apply]; ring
  rw [hdiff]
  calc |w x| ≤ C_inv * ((C₁ + C₂) * h ^ p) := hinv w hw_bc hw_op x hx
    _ = C_inv * (C₁ + C₂) * h ^ p := by ring

/-- Callback-free 1D O2 operator approximation lemma on
`auxProblem1DO2 N hh.ne'` with explicit inverse stability constant `((N + 1) h)² / 8`. -/
theorem lemma_lap_1dO2 {N : ℕ} (mPlus : Finset ℤ) {v z Lv : ℤ → ℝ}
    {h C₁ C₂ : ℝ} {p : ℕ}
    (hh : 0 < h) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hz_bc : homBC1DO2 N z)
    (hv_trunc : ∀ x ∈ (uniform1DGrid N 1).m0, |op1DO2 h v x - Lv x| ≤ C₁ * h ^ p)
    (hz_trunc : ∀ x ∈ (uniform1DGrid N 1).m0,
      |op1DO2 h z x - (if x ∈ mPlus then Lv x else 0)| ≤ C₂ * h ^ p) :
    ∀ x ∈ nZero (uniform1DGrid N 1),
      |discDiffPotentialN0 (auxProblem1DO2 N hh.ne') mPlus v x - contDiffPotential v z x| ≤
        (((N : ℝ) + 1) * h) ^ 2 / 8 * (C₁ + C₂) * h ^ p := by
  refine lemma_lap (auxProblem1DO2 N hh.ne') mPlus (Lv := Lv)
    (C_inv := (((N : ℝ) + 1) * h) ^ 2 / 8) hh.le hC₁ ?_ ?_ ?_ ?_
  · rwa [auxProblem1DO2_homBC]
  · simpa only [auxProblem1DO2_op] using hv_trunc
  · simpa only [auxProblem1DO2_op] using hz_trunc
  · intro w hw_bc hw_op
    rw [auxProblem1DO2_homBC] at hw_bc
    simp only [auxProblem1DO2_op] at hw_op
    exact abs_le_on_nZero_of_homBC1DO2 hh
      (mul_nonneg (add_nonneg hC₁ hC₂) (pow_nonneg hh.le p)) hw_bc hw_op

/-- Callback-free 2D O2 operator approximation lemma on
`auxProblem2DO2 Nx Ny hh.ne'` with explicit inverse stability constant `((Nx + 1) h)² / 8`. -/
theorem lemma_lap_2dO2 {Nx Ny : ℕ} (mPlus : Finset (ℤ × ℤ)) {v z Lv : ℤ × ℤ → ℝ}
    {h C₁ C₂ : ℝ} {p : ℕ}
    (hh : 0 < h) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hz_bc : homBC2DO2 Nx Ny z)
    (hv_trunc : ∀ q ∈ (uniform2DGrid Nx Ny 1).m0, |op2DO2 h v q - Lv q| ≤ C₁ * h ^ p)
    (hz_trunc : ∀ q ∈ (uniform2DGrid Nx Ny 1).m0,
      |op2DO2 h z q - (if q ∈ mPlus then Lv q else 0)| ≤ C₂ * h ^ p) :
    ∀ q ∈ nZero (uniform2DGrid Nx Ny 1),
      |discDiffPotentialN0 (auxProblem2DO2 Nx Ny hh.ne') mPlus v q -
          contDiffPotential v z q| ≤
        (((Nx : ℝ) + 1) * h) ^ 2 / 8 * (C₁ + C₂) * h ^ p := by
  refine lemma_lap (auxProblem2DO2 Nx Ny hh.ne') mPlus (Lv := Lv)
    (C_inv := (((Nx : ℝ) + 1) * h) ^ 2 / 8) hh.le hC₁ ?_ ?_ ?_ ?_
  · rwa [auxProblem2DO2_homBC]
  · intro q hq
    rw [auxProblem2DO2_op, op2DO2Helmholtz_zero_eq_op2DO2]; exact hv_trunc q hq
  · intro q hq
    rw [auxProblem2DO2_op, op2DO2Helmholtz_zero_eq_op2DO2]; exact hz_trunc q hq
  · intro w hw_bc hw_op
    rw [auxProblem2DO2_homBC] at hw_bc
    have hw_op' : ∀ q ∈ (uniform2DGrid Nx Ny 1).m0, |op2DO2 h w q| ≤ (C₁ + C₂) * h ^ p := by
      intro q hq
      rw [← op2DO2Helmholtz_zero_eq_op2DO2, ← auxProblem2DO2_op Nx Ny hh.ne']; exact hw_op q hq
    exact abs_le_on_nZero_of_homBC2DO2 hh
      (mul_nonneg (add_nonneg hC₁ hC₂) (pow_nonneg hh.le p)) hw_bc hw_op'

/-- Concrete callback-free `C⁴` 1D O2 operator approximation lemma:
for `v : ℝ → ℝ` of class `C⁴` on `[x₀, x₀ + (N + 1) h]` with `|v⁽⁴⁾| ≤ M₄`, both the truncation
error (`C₁ = M₄ / 12`, `p = 2`) and the inverse stability bound are proved unconditionally. -/
theorem lemma_lap_1dO2_contDiff {N : ℕ} (mPlus : Finset ℤ) {x₀ h M₄ C₂ : ℝ}
    (hh : 0 < h) (hC₂ : 0 ≤ C₂)
    {v : ℝ → ℝ}
    (hv_reg : ContDiffOn ℝ 4 v (Set.Icc x₀ (x₀ + ((N : ℝ) + 1) * h)))
    (hv_deriv : ∀ t ∈ Set.Icc x₀ (x₀ + ((N : ℝ) + 1) * h), |iteratedDeriv 4 v t| ≤ M₄)
    {z : ℤ → ℝ} (hz_bc : homBC1DO2 N z)
    (hz_trunc : ∀ j ∈ (uniform1DGrid N 1).m0,
      |op1DO2 h z j - (if j ∈ mPlus then iteratedDeriv 2 v (x₀ + (j : ℝ) * h) else 0)| ≤
        C₂ * h ^ 2) :
    ∀ x ∈ nZero (uniform1DGrid N 1),
      |discDiffPotentialN0 (auxProblem1DO2 N hh.ne') mPlus (fun k : ℤ ↦ v (x₀ + (k : ℝ) * h)) x -
          contDiffPotential (fun k : ℤ ↦ v (x₀ + (k : ℝ) * h)) z x| ≤
        (((N : ℝ) + 1) * h) ^ 2 / 8 * (M₄ / 12 + C₂) * h ^ 2 := by
  have hx₀_mem : x₀ ∈ Set.Icc x₀ (x₀ + ((N : ℝ) + 1) * h) :=
    ⟨le_rfl, by linarith [mul_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1) hh]⟩
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hv_deriv x₀ hx₀_mem)
  refine lemma_lap_1dO2 mPlus hh (by positivity) hC₂ hz_bc (fun j hj ↦ ?_) hz_trunc
  rw [uniform1DGrid_m0, Finset.mem_Icc] at hj
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
  have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj.2
  have hsub : Set.Icc (x₀ + (j : ℝ) * h - h) (x₀ + (j : ℝ) * h + h) ⊆
      Set.Icc x₀ (x₀ + ((N : ℝ) + 1) * h) := Set.Icc_subset_Icc (by nlinarith) (by nlinarith)
  exact abs_op1DO2_sub_iteratedDeriv_two_le hh j x₀ M₄ v (hv_reg.mono hsub)
    (fun t ht ↦ hv_deriv t (hsub ht))

end LemmaLap

/-! ### 5. Callback-Free Density-Perturbation Lemma & Counterexample -/

section LemmaUGamma

private lemma ugamma_bound_aux {G : Type*} [DecidableEq G] {grid : StencilGrid G}
    (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0)
    {u_grid u_h : G → ℝ} {h C₀ C₁ C_inv : ℝ} {p q : ℕ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC_inv : 0 ≤ C_inv)
    (he_bd : ∀ x ∈ nPlus grid mPlus, |u_grid x - u_h x| ≤ C₀ * h ^ q + C_inv * (C₁ * h ^ p))
    (hs_bd : ∀ x ∈ nZero grid,
      |aux.solve (fun y ↦ indicatorOn mPlus y * aux.op (u_grid - u_h) y) x| ≤
        C_inv * (C₁ * h ^ p)) :
    ∀ x ∈ nPlus grid mPlus,
      |diffPotential aux mPlus (traceOn (gamma grid mPlus) u_grid -
        traceOn (gamma grid mPlus) u_h) x| ≤ (C₀ + 2 * C_inv * C₁) * h ^ min p q := by
  intro x hx
  rw [diffPotential_eq_sub_solve_on_nPlus aux hmPlus hnPlus _ (traceOn_sub _ _ _) hx]
  have hp_pow : h ^ p ≤ h ^ min p q := pow_le_pow_of_le_one hh0 hh1 (Nat.min_le_left p q)
  have hq_pow : h ^ q ≤ h ^ min p q := pow_le_pow_of_le_one hh0 hh1 (Nat.min_le_right p q)
  calc |(u_grid - u_h) x - aux.solve (fun y ↦ indicatorOn mPlus y * aux.op (u_grid - u_h) y) x|
      ≤ |u_grid x - u_h x| +
          |aux.solve (fun y ↦ indicatorOn mPlus y * aux.op (u_grid - u_h) y) x| := abs_sub _ _
    _ ≤ (C₀ * h ^ q + C_inv * (C₁ * h ^ p)) + C_inv * (C₁ * h ^ p) :=
        add_le_add (he_bd x hx) (hs_bd x (nPlus_subset_nZero hmPlus hx))
    _ = C₀ * h ^ q + (2 * C_inv * C₁) * h ^ p := by ring
    _ ≤ C₀ * h ^ min p q + (2 * C_inv * C₁) * h ^ min p q :=
        add_le_add (mul_le_mul_of_nonneg_left hq_pow hC₀)
          (mul_le_mul_of_nonneg_left hp_pow (by positivity))
    _ = (C₀ + 2 * C_inv * C₁) * h ^ min p q := by ring

/-- **Callback-free 1D O2 density-perturbation lemma (,
`theory.tex:172-206`)**: if `|op1DO2 h u_grid - f_h| ≤ C₁ h^p` on `M⁺`, `op1DO2 h u_h = f_h` on
`M⁺`, and `|u_grid - u_h| ≤ C₀ h^q` on `γ`, then for `v_γ = Tr_γ u_grid - Tr_γ u_h` on `N⁺`,
`|P_{N⁺γ} v_γ(x)| ≤ (C₀ + (((N + 1) h)² / 4) C₁) * h^{min(p, q)}`. -/
theorem lemma_ugamma_1dO2 {N : ℕ} {h C₀ C₁ : ℝ} {p q : ℕ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {mPlus : Finset ℤ} (hmPlus : mPlus ⊆ (uniform1DGrid N 1).m0)
    (hnPlus : nPlus (uniform1DGrid N 1) mPlus ⊆ (uniform1DGrid N 1).m0)
    {u_grid u_h f_h : ℤ → ℝ}
    (hu_trunc : ∀ x ∈ mPlus, |op1DO2 h u_grid x - f_h x| ≤ C₁ * h ^ p)
    (huh_op : ∀ x ∈ mPlus, op1DO2 h u_h x = f_h x)
    (hγ : ∀ y ∈ gamma (uniform1DGrid N 1) mPlus, |u_grid y - u_h y| ≤ C₀ * h ^ q) :
    ∀ x ∈ nPlus (uniform1DGrid N 1) mPlus,
      |diffPotential (auxProblem1DO2 N hh0.ne') mPlus
          (traceOn (gamma (uniform1DGrid N 1) mPlus) u_grid -
            traceOn (gamma (uniform1DGrid N 1) mPlus) u_h) x| ≤
        (C₀ + (((N : ℝ) + 1) * h) ^ 2 / 4 * C₁) * h ^ min p q := by
  let grid := uniform1DGrid N 1
  let aux := auxProblem1DO2 N hh0.ne'
  let e : ℤ → ℝ := u_grid - u_h
  have he_op : ∀ z ∈ mPlus, |op1DO2 h e z| ≤ C₁ * h ^ p := fun z hz ↦ by
    rw [show op1DO2 h e z = op1DO2 h u_grid z - op1DO2 h u_h z by
      simp only [e, op1DO2_apply, Pi.sub_apply]; ring, huh_op z hz]
    exact hu_trunc z hz
  let s : ℤ → ℝ := aux.solve (fun y ↦ indicatorOn mPlus y * aux.op e y)
  have hs_bc : homBC1DO2 N s := by
    have h := aux.homBC_solve (fun y ↦ indicatorOn mPlus y * aux.op e y)
    rwa [auxProblem1DO2_homBC] at h
  have hs_op : ∀ y ∈ grid.m0, |op1DO2 h s y| ≤ C₁ * h ^ p := fun y hy ↦ by
    rw [show op1DO2 h s y = aux.op s y by rw [auxProblem1DO2_op],
      aux.op_solve _ y hy, auxProblem1DO2_op, indicatorOn_apply]
    split_ifs with hyp
    · rw [one_mul]; exact he_op y hyp
    · rw [zero_mul, abs_zero]; exact mul_nonneg hC₁ (pow_nonneg hh0.le p)
  intro x hx
  have h := ugamma_bound_aux aux hmPlus hnPlus hh0.le hh1 hC₀ hC₁
    (by positivity : 0 ≤ (((N : ℝ) + 1) * h) ^ 2 / 8)
    (abs_le_on_nPlus_1dO2 hh0 (mul_nonneg hC₁ (pow_nonneg hh0.le p)) hmPlus hnPlus he_op
      fun y hy ↦ hγ y (gammaMinus_subset_gamma grid mPlus hy))
    (abs_le_on_nZero_of_homBC1DO2 hh0 (mul_nonneg hC₁ (pow_nonneg hh0.le p)) hs_bc hs_op) x hx
  exact h.trans_eq (by ring)

/-- **Callback-free 2D O2 density-perturbation lemma (,
`theory.tex:172-206`)** on `auxProblem2DO2 Nx Ny hh0.ne'` for arbitrary 2D geometries
`mPlus ⊆ M⁰` with `N⁺ ⊆ M⁰`. -/
theorem lemma_ugamma_2dO2 {Nx Ny : ℕ} {h C₀ C₁ : ℝ} {p q : ℕ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {mPlus : Finset (ℤ × ℤ)} (hmPlus : mPlus ⊆ (uniform2DGrid Nx Ny 1).m0)
    (hnPlus : nPlus (uniform2DGrid Nx Ny 1) mPlus ⊆ (uniform2DGrid Nx Ny 1).m0)
    {u_grid u_h f_h : ℤ × ℤ → ℝ}
    (hu_trunc : ∀ r ∈ mPlus, |op2DO2 h u_grid r - f_h r| ≤ C₁ * h ^ p)
    (huh_op : ∀ r ∈ mPlus, op2DO2 h u_h r = f_h r)
    (hγ : ∀ y ∈ gamma (uniform2DGrid Nx Ny 1) mPlus, |u_grid y - u_h y| ≤ C₀ * h ^ q) :
    ∀ r ∈ nPlus (uniform2DGrid Nx Ny 1) mPlus,
      |diffPotential (auxProblem2DO2 Nx Ny hh0.ne') mPlus
          (traceOn (gamma (uniform2DGrid Nx Ny 1) mPlus) u_grid -
            traceOn (gamma (uniform2DGrid Nx Ny 1) mPlus) u_h) r| ≤
        (C₀ + (((Nx : ℝ) + 1) * h) ^ 2 / 4 * C₁) * h ^ min p q := by
  let grid := uniform2DGrid Nx Ny 1
  let aux := auxProblem2DO2 Nx Ny hh0.ne'
  let e : ℤ × ℤ → ℝ := u_grid - u_h
  have he_op : ∀ z ∈ mPlus, |op2DO2 h e z| ≤ C₁ * h ^ p := fun z hz ↦ by
    rw [show op2DO2 h e z = op2DO2 h u_grid z - op2DO2 h u_h z by
      simp only [e, op2DO2_apply, Pi.sub_apply]; ring, huh_op z hz]
    exact hu_trunc z hz
  let s : ℤ × ℤ → ℝ := aux.solve (fun y ↦ indicatorOn mPlus y * aux.op e y)
  have hs_bc : homBC2DO2 Nx Ny s := by
    have h := aux.homBC_solve (fun y ↦ indicatorOn mPlus y * aux.op e y)
    rwa [auxProblem2DO2_homBC] at h
  have hs_op : ∀ y ∈ grid.m0, |op2DO2 h s y| ≤ C₁ * h ^ p := fun y hy ↦ by
    rw [show op2DO2 h s y = aux.op s y by rw [auxProblem2DO2_op, op2DO2Helmholtz_zero_eq_op2DO2],
      aux.op_solve _ y hy, auxProblem2DO2_op, op2DO2Helmholtz_zero_eq_op2DO2, indicatorOn_apply]
    split_ifs with hyp
    · rw [one_mul]; exact he_op y hyp
    · rw [zero_mul, abs_zero]; exact mul_nonneg hC₁ (pow_nonneg hh0.le p)
  intro r hr
  have h := ugamma_bound_aux aux hmPlus hnPlus hh0.le hh1 hC₀ hC₁
    (by positivity : 0 ≤ (((Nx : ℝ) + 1) * h) ^ 2 / 8)
    (abs_le_on_nPlus_2dO2 hh0 (mul_nonneg hC₁ (pow_nonneg hh0.le p)) hmPlus hnPlus he_op
      fun y hy ↦ hγ y (gammaMinus_subset_gamma grid mPlus hy))
    (abs_le_on_nZero_of_homBC2DO2 hh0 (mul_nonneg hC₁ (pow_nonneg hh0.le p)) hs_bc hs_op) r hr
  exact h.trans_eq (by ring)

/-- **Source erratum counterexample (`theory.tex:186`)**: zero-extending the constant boundary
density `v_γ ≡ h^q` on `γ = {1, 2, 4, 5}` of `uniform1DGrid 5 1` (`mPlus = [2, 4]`) via `zeroExtOn`
produces `|op1DO2 h (zeroExtOn γ v_γ) 3| = 2 * h^q / h² > h^q` at `3 ∈ M⁰ \ γ` for all `0 < h < 1`.
-/
theorem zeroExt_laplacian_jump_counterexample {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (q : ℕ) :
    let grid := uniform1DGrid 5 1
    let mPlus := Finset.Icc (2 : ℤ) 4
    let v_γ : gamma grid mPlus → ℝ := fun _ ↦ h ^ q
    (3 : ℤ) ∈ grid.m0 ∧ (∀ y, |v_γ y| = h ^ q) ∧
      |op1DO2 h (zeroExtOn (gamma grid mPlus) v_γ) 3| = 2 * h ^ q / h ^ 2 ∧
      h ^ q < |op1DO2 h (zeroExtOn (gamma grid mPlus) v_γ) 3| := by
  intro grid mPlus v_γ
  have hg : gamma grid mPlus = Finset.Icc 1 2 ∪ Finset.Icc 4 5 := by
    have hstrip := gamma_uniform1DGrid_strip (N := 5) (n := 1) le_rfl (by omega)
    norm_num at hstrip; exact hstrip
  have h2_mem : (2 : ℤ) ∈ gamma grid mPlus := by rw [hg]; decide
  have h3_not : (3 : ℤ) ∉ gamma grid mPlus := by rw [hg]; decide
  have h4_mem : (4 : ℤ) ∈ gamma grid mPlus := by rw [hg]; decide
  have hhq : 0 < h ^ q := pow_pos hh0 q
  have hop : op1DO2 h (zeroExtOn (gamma grid mPlus) v_γ) 3 = 2 * h ^ q / h ^ 2 := by
    rw [op1DO2_apply]; norm_num only [Int.reduceSub, Int.reduceAdd]
    rw [zeroExtOn_of_mem v_γ h2_mem, zeroExtOn_of_notMem v_γ h3_not,
      zeroExtOn_of_mem v_γ h4_mem]; dsimp [v_γ]; ring
  have hpos : 0 < 2 * h ^ q / h ^ 2 := div_pos (by positivity) (pow_pos hh0 2)
  refine ⟨by rw [uniform1DGrid_m0]; decide, fun _ ↦ abs_of_pos hhq, ?_, ?_⟩
  · rw [hop, abs_of_pos hpos]
  · rw [hop, abs_of_pos hpos, lt_div_iff₀ (pow_pos hh0 2)]
    have hsq : h ^ 2 < 1 := by nlinarith
    nlinarith

end LemmaUGamma

/-! ### 6. Callback-Free Main Convergence Theorems & Non-BEP Counterexample -/

section MainConvergence

private lemma conv_combine_aux {G : Type*} [DecidableEq G] {grid : StencilGrid G}
    (aux : AuxProblem grid) {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0)
    {u u_h z : G → ℝ} {u_γ : gamma grid mPlus → ℝ}
    (huh_tr : traceOn (gamma grid mPlus) u_h = u_γ)
    {h C₀ C₁ C₂ C_inv : ℝ} {p q : ℕ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC_inv : 0 ≤ C_inv)
    (hlap : ∀ x ∈ nZero grid,
      |discDiffPotentialN0 aux mPlus u x - contDiffPotential u z x| ≤
        C_inv * (C₁ + C₂) * h ^ p)
    (hugamma : ∀ x ∈ nPlus grid mPlus,
      |diffPotential aux mPlus (traceOn (gamma grid mPlus) u - traceOn (gamma grid mPlus) u_h) x| ≤
        (C₀ + 2 * C_inv * C₁) * h ^ min p q) :
    ∀ x ∈ nPlus grid mPlus,
      |diffPotential aux mPlus u_γ x - contDiffPotential u z x| ≤
        (C_inv * (3 * C₁ + C₂) + C₀) * h ^ min p q := by
  intro x hx
  have hx0 : x ∈ nZero grid := nPlus_subset_nZero hmPlus hx
  have hlap_x := hlap x hx0
  rw [← diffPotential_eq_discDiffPotentialN0_on_nPlus aux hmPlus hnPlus
    (traceOn (gamma grid mPlus) u) rfl hx] at hlap_x
  have hsub_dp : diffPotential aux mPlus u_γ x -
      diffPotential aux mPlus (traceOn (gamma grid mPlus) u) x =
      -(diffPotential aux mPlus
        (traceOn (gamma grid mPlus) u - traceOn (gamma grid mPlus) u_h) x) := by
    rw [← huh_tr, diffPotential_eq_diffPotentialOn, diffPotential_eq_diffPotentialOn,
      diffPotential_eq_diffPotentialOn,
      diffPotentialOn_sub_on_nZero aux mPlus (gamma grid mPlus) _ _ hx0]; ring
  have hp_pow : h ^ p ≤ h ^ min p q := pow_le_pow_of_le_one hh0 hh1 (Nat.min_le_left p q)
  have htri : |diffPotential aux mPlus u_γ x - contDiffPotential u z x| ≤
      |diffPotential aux mPlus
          (traceOn (gamma grid mPlus) u - traceOn (gamma grid mPlus) u_h) x| +
        |diffPotential aux mPlus (traceOn (gamma grid mPlus) u) x -
          contDiffPotential u z x| := by
    have hsplit : diffPotential aux mPlus u_γ x - contDiffPotential u z x =
        (diffPotential aux mPlus u_γ x - diffPotential aux mPlus (traceOn (gamma grid mPlus) u) x) +
          (diffPotential aux mPlus (traceOn (gamma grid mPlus) u) x - contDiffPotential u z x) := by
      ring
    have hle := abs_add_le
      (diffPotential aux mPlus u_γ x - diffPotential aux mPlus (traceOn (gamma grid mPlus) u) x)
      (diffPotential aux mPlus (traceOn (gamma grid mPlus) u) x - contDiffPotential u z x)
    rw [← hsplit, hsub_dp, abs_neg] at hle; exact hle
  calc |diffPotential aux mPlus u_γ x - contDiffPotential u z x|
      ≤ (C₀ + 2 * C_inv * C₁) * h ^ min p q + C_inv * (C₁ + C₂) * h ^ p :=
        htri.trans (add_le_add (hugamma x hx) hlap_x)
    _ ≤ (C₀ + 2 * C_inv * C₁) * h ^ min p q + C_inv * (C₁ + C₂) * h ^ min p q :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hp_pow (by positivity))
    _ = (C_inv * (3 * C₁ + C₂) + C₀) * h ^ min p q := by ring

/-- **Callback-free 1D O2 main potential-convergence theorem (,
`theory.tex:217-239`)**: if `u_γ` satisfies the reduced BEP for `Lu` on `γ⁺` and approximates
`Tr_γ u` to order `q` (`|u_γ y - u y| ≤ C₀ h^q`), while `op1DO2 h` approximates `Lu` on `u` and
`χ_{M⁺} Lu` on `z` (`homBC1DO2 N z`) to order `p`, then for all `x ∈ N⁺`,
`|P_{N⁺γ} u_γ(x) - (u(x) - z(x))| ≤ ((((N + 1) h)² / 8) * (3 C₁ + C₂) + C₀) * h^{min(p, q)}`. -/
theorem thm_conv_1dO2 {N : ℕ} {h C₀ C₁ C₂ : ℝ} {p q : ℕ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {mPlus : Finset ℤ} (hmPlus : mPlus ⊆ (uniform1DGrid N 1).m0)
    (hnPlus : nPlus (uniform1DGrid N 1) mPlus ⊆ (uniform1DGrid N 1).m0)
    {u z Lu : ℤ → ℝ} {u_γ : gamma (uniform1DGrid N 1) mPlus → ℝ}
    (hz_bc : homBC1DO2 N z)
    (hu_trunc : ∀ x ∈ (uniform1DGrid N 1).m0, |op1DO2 h u x - Lu x| ≤ C₁ * h ^ p)
    (hz_trunc : ∀ x ∈ (uniform1DGrid N 1).m0,
      |op1DO2 h z x - (if x ∈ mPlus then Lu x else 0)| ≤ C₂ * h ^ p)
    (hbep : gammaToGammaPlus (uniform1DGrid N 1) mPlus u_γ -
        projGammaPlus (auxProblem1DO2 N hh0.ne') mPlus u_γ =
      traceOn (gammaPlus (uniform1DGrid N 1) mPlus)
        (particularSol (auxProblem1DO2 N hh0.ne') mPlus Lu))
    (hγ : ∀ y : gamma (uniform1DGrid N 1) mPlus, |u_γ y - u y.1| ≤ C₀ * h ^ q) :
    ∀ x ∈ nPlus (uniform1DGrid N 1) mPlus,
      |diffPotential (auxProblem1DO2 N hh0.ne') mPlus u_γ x - contDiffPotential u z x| ≤
        ((((N : ℝ) + 1) * h) ^ 2 / 8 * (3 * C₁ + C₂) + C₀) * h ^ min p q := by
  obtain ⟨u_h, huh_op, huh_tr⟩ := (bep_reduced_1dO2_iff hh0.ne' hmPlus hnPlus u_γ Lu).mp hbep
  have hγ' : ∀ y ∈ gamma (uniform1DGrid N 1) mPlus, |u y - u_h y| ≤ C₀ * h ^ q := fun y hy ↦ by
    rw [show u_h y = u_γ ⟨y, hy⟩ by rw [← huh_tr, traceOn_apply], abs_sub_comm]; exact hγ ⟨y, hy⟩
  refine conv_combine_aux (auxProblem1DO2 N hh0.ne') hmPlus hnPlus huh_tr hh0.le hh1 hC₁ hC₂
    (by positivity) (lemma_lap_1dO2 mPlus hh0 hC₁ hC₂ hz_bc hu_trunc hz_trunc) ?_
  intro x hx
  exact (lemma_ugamma_1dO2 hh0 hh1 hC₀ hC₁ hmPlus hnPlus
    (fun z hz ↦ hu_trunc z (hmPlus hz)) huh_op hγ' x hx).trans_eq (by ring)

private lemma exteriorUnique_auxProblem2DO2 (Nx Ny : ℕ) {h : ℝ} (hh : h ≠ 0)
    (mPlus : Finset (ℤ × ℤ)) :
    ExteriorUnique (auxProblem2DO2 Nx Ny hh) mPlus := by
  rw [exteriorUnique_iff]
  intro w hw_minus hw_plus hw_bc z hz
  rw [auxProblem2DO2_op] at hw_minus; rw [auxProblem2DO2_homBC] at hw_bc
  let v : Fin Ny × Fin Nx → ℝ := fun r ↦ w ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1)
  have hdot : star v ⬝ᵥ ((-l2d2h Nx Ny h 0) *ᵥ v) = 0 := by
    rw [dotProduct]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Pi.star_apply, star_trivial, Matrix.neg_mulVec, Pi.neg_apply,
      l2d2h_mulVec_eq_op2DO2Helmholtz Nx Ny hh 0 hw_bc r]
    by_cases hrp : ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1) ∈ mPlus
    · rw [show v r = 0 from hw_plus _ hrp, zero_mul]
    · have hrm : ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1) ∈ mMinus (uniform2DGrid Nx Ny 1) mPlus := by
        rw [mem_mMinus, uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hrp⟩
      rw [hw_minus _ hrm, neg_zero, mul_zero]
  have hmul0 := (posDef_neg_l2d2h Nx Ny hh le_rfl).posSemidef.dotProduct_mulVec_zero_iff.mp hdot
  have hlv : l2d2h Nx Ny h 0 *ᵥ v = 0 := by
    ext r; have hr := congr_fun hmul0 r
    rwa [Matrix.neg_mulVec, Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at hr
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_l2d2h Nx Ny hh le_rfl)
  have hv0 : v = 0 := by
    calc v = ((l2d2h Nx Ny h 0)⁻¹ * l2d2h Nx Ny h 0) *ᵥ v := by
            rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = (l2d2h Nx Ny h 0)⁻¹ *ᵥ (l2d2h Nx Ny h 0 *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hlv, Matrix.mulVec_zero]
  have hzm0 := mMinus_subset_m0 _ _ (gammaMinus_subset_mMinus _ _ hz)
  rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hzm0
  let idx : Fin Ny × Fin Nx := (⟨(z.2 - 1).toNat, by omega⟩, ⟨(z.1 - 1).toNat, by omega⟩)
  rw [show z = ((idx.2.1 : ℤ) + 1, (idx.1.1 : ℤ) + 1) by ext <;> dsimp [idx] <;> omega]
  exact congr_fun hv0 idx

/-- **Callback-free 2D O2 main potential-convergence theorem (,
`theory.tex:217-239`)** on `auxProblem2DO2 Nx Ny hh0.ne'` for arbitrary 2D complex geometry
`mPlus ⊆ M⁰` with `N⁺ ⊆ M⁰`. -/
theorem thm_conv_2dO2 {Nx Ny : ℕ} {h C₀ C₁ C₂ : ℝ} {p q : ℕ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {mPlus : Finset (ℤ × ℤ)} (hmPlus : mPlus ⊆ (uniform2DGrid Nx Ny 1).m0)
    (hnPlus : nPlus (uniform2DGrid Nx Ny 1) mPlus ⊆ (uniform2DGrid Nx Ny 1).m0)
    {u z Lu : ℤ × ℤ → ℝ} {u_γ : gamma (uniform2DGrid Nx Ny 1) mPlus → ℝ}
    (hz_bc : homBC2DO2 Nx Ny z)
    (hu_trunc : ∀ r ∈ (uniform2DGrid Nx Ny 1).m0, |op2DO2 h u r - Lu r| ≤ C₁ * h ^ p)
    (hz_trunc : ∀ r ∈ (uniform2DGrid Nx Ny 1).m0,
      |op2DO2 h z r - (if r ∈ mPlus then Lu r else 0)| ≤ C₂ * h ^ p)
    (hbep : gammaToGammaPlus (uniform2DGrid Nx Ny 1) mPlus u_γ -
        projGammaPlus (auxProblem2DO2 Nx Ny hh0.ne') mPlus u_γ =
      traceOn (gammaPlus (uniform2DGrid Nx Ny 1) mPlus)
        (particularSol (auxProblem2DO2 Nx Ny hh0.ne') mPlus Lu))
    (hγ : ∀ y : gamma (uniform2DGrid Nx Ny 1) mPlus, |u_γ y - u y.1| ≤ C₀ * h ^ q) :
    ∀ r ∈ nPlus (uniform2DGrid Nx Ny 1) mPlus,
      |diffPotential (auxProblem2DO2 Nx Ny hh0.ne') mPlus u_γ r - contDiffPotential u z r| ≤
        ((((Nx : ℝ) + 1) * h) ^ 2 / 8 * (3 * C₁ + C₂) + C₀) * h ^ min p q := by
  let aux := auxProblem2DO2 Nx Ny hh0.ne'
  obtain ⟨u_h, huh_op0, huh_tr⟩ :=
    (bep_reduced_exteriorUnique_iff aux hmPlus hnPlus
      (exteriorUnique_auxProblem2DO2 Nx Ny hh0.ne' mPlus) u_γ Lu).mp hbep
  have huh_op : ∀ r ∈ mPlus, op2DO2 h u_h r = Lu r := fun r hr ↦ by
    have h := huh_op0 r hr; rwa [auxProblem2DO2_op, op2DO2Helmholtz_zero_eq_op2DO2] at h
  have hγ' : ∀ y ∈ gamma (uniform2DGrid Nx Ny 1) mPlus, |u y - u_h y| ≤ C₀ * h ^ q := fun y hy ↦ by
    rw [show u_h y = u_γ ⟨y, hy⟩ by rw [← huh_tr, traceOn_apply], abs_sub_comm]; exact hγ ⟨y, hy⟩
  refine conv_combine_aux aux hmPlus hnPlus huh_tr hh0.le hh1 hC₁ hC₂ (by positivity)
    (lemma_lap_2dO2 mPlus hh0 hC₁ hC₂ hz_bc hu_trunc hz_trunc) ?_
  intro r hr
  exact (lemma_ugamma_2dO2 hh0 hh1 hC₀ hC₁ hmPlus hnPlus
    (fun z hz ↦ hu_trunc z (hmPlus hz)) huh_op hγ' r hr).trans_eq (by ring)

/-- Callback-free 1D O2 full-solution convergence on `N⁺` via discrete Green's reconstruction
(`discreteGreen`) under the reduced BEP on `γ⁺`. -/
theorem thm_conv_discreteGreen_1dO2 {N : ℕ} {h C₀ C₁ : ℝ} {p q : ℕ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {mPlus : Finset ℤ} (hmPlus : mPlus ⊆ (uniform1DGrid N 1).m0)
    (hnPlus : nPlus (uniform1DGrid N 1) mPlus ⊆ (uniform1DGrid N 1).m0)
    {u Lu : ℤ → ℝ} {u_γ : gamma (uniform1DGrid N 1) mPlus → ℝ}
    (hu_trunc : ∀ x ∈ mPlus, |op1DO2 h u x - Lu x| ≤ C₁ * h ^ p)
    (hbep : gammaToGammaPlus (uniform1DGrid N 1) mPlus u_γ -
        projGammaPlus (auxProblem1DO2 N hh0.ne') mPlus u_γ =
      traceOn (gammaPlus (uniform1DGrid N 1) mPlus)
        (particularSol (auxProblem1DO2 N hh0.ne') mPlus Lu))
    (hγ : ∀ y : gamma (uniform1DGrid N 1) mPlus, |u_γ y - u y.1| ≤ C₀ * h ^ q) :
    ∀ x ∈ nPlus (uniform1DGrid N 1) mPlus,
      |discreteGreen (auxProblem1DO2 N hh0.ne') mPlus u_γ Lu x - u x| ≤
        (C₀ + (((N : ℝ) + 1) * h) ^ 2 / 8 * C₁) * h ^ min p q := by
  obtain ⟨u_h, huh_op, huh_tr⟩ := (bep_reduced_1dO2_iff hh0.ne' hmPlus hnPlus u_γ Lu).mp hbep
  let grid := uniform1DGrid N 1
  let aux := auxProblem1DO2 N hh0.ne'
  have huh_op_aux : ∀ z ∈ mPlus, aux.op u_h z = Lu z := by
    simpa only [aux, auxProblem1DO2_op] using huh_op
  have hw_op : ∀ z ∈ mPlus, |op1DO2 h (u_h - u) z| ≤ C₁ * h ^ p := fun z hz ↦ by
    rw [show op1DO2 h (u_h - u) z = op1DO2 h u_h z - op1DO2 h u z by
      simp only [op1DO2_apply, Pi.sub_apply]; ring, huh_op z hz, abs_sub_comm]
    exact hu_trunc z hz
  have hw_gm : ∀ y ∈ gammaMinus grid mPlus, |(u_h - u) y| ≤ C₀ * h ^ q := fun y hy ↦ by
    have hyg : y ∈ gamma grid mPlus := gammaMinus_subset_gamma grid mPlus hy
    rw [Pi.sub_apply, show u_h y = u_γ ⟨y, hyg⟩ by rw [← huh_tr, traceOn_apply]]
    exact hγ ⟨y, hyg⟩
  intro x hx
  have hgreen := discreteGreen_eq_on_nPlus aux hmPlus hnPlus huh_op_aux hx
  rw [huh_tr] at hgreen; rw [hgreen]
  have hbd := abs_le_on_nPlus_1dO2 hh0 (mul_nonneg hC₁ (pow_nonneg hh0.le p))
    hmPlus hnPlus hw_op hw_gm x hx
  have hp_pow : h ^ p ≤ h ^ min p q := pow_le_pow_of_le_one hh0.le hh1 (Nat.min_le_left p q)
  have hq_pow : h ^ q ≤ h ^ min p q := pow_le_pow_of_le_one hh0.le hh1 (Nat.min_le_right p q)
  calc |u_h x - u x|
      ≤ C₀ * h ^ q + (((N : ℝ) + 1) * h) ^ 2 / 8 * (C₁ * h ^ p) := hbd
    _ ≤ C₀ * h ^ min p q + ((((N : ℝ) + 1) * h) ^ 2 / 8 * C₁) * h ^ min p q :=
        add_le_add (mul_le_mul_of_nonneg_left hq_pow hC₀)
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hp_pow (by positivity))
    _ = (C₀ + (((N : ℝ) + 1) * h) ^ 2 / 8 * C₁) * h ^ min p q := by ring

/-- Callback-free 2D O2 full-solution convergence on `N⁺` via discrete Green's reconstruction
(`discreteGreen`) for arbitrary 2D geometries `mPlus ⊆ M⁰` with `N⁺ ⊆ M⁰`. -/
theorem thm_conv_discreteGreen_2dO2 {Nx Ny : ℕ} {h C₀ C₁ : ℝ} {p q : ℕ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {mPlus : Finset (ℤ × ℤ)} (hmPlus : mPlus ⊆ (uniform2DGrid Nx Ny 1).m0)
    (hnPlus : nPlus (uniform2DGrid Nx Ny 1) mPlus ⊆ (uniform2DGrid Nx Ny 1).m0)
    {u Lu : ℤ × ℤ → ℝ} {u_γ : gamma (uniform2DGrid Nx Ny 1) mPlus → ℝ}
    (hu_trunc : ∀ r ∈ mPlus, |op2DO2 h u r - Lu r| ≤ C₁ * h ^ p)
    (hbep : gammaToGammaPlus (uniform2DGrid Nx Ny 1) mPlus u_γ -
        projGammaPlus (auxProblem2DO2 Nx Ny hh0.ne') mPlus u_γ =
      traceOn (gammaPlus (uniform2DGrid Nx Ny 1) mPlus)
        (particularSol (auxProblem2DO2 Nx Ny hh0.ne') mPlus Lu))
    (hγ : ∀ y : gamma (uniform2DGrid Nx Ny 1) mPlus, |u_γ y - u y.1| ≤ C₀ * h ^ q) :
    ∀ r ∈ nPlus (uniform2DGrid Nx Ny 1) mPlus,
      |discreteGreen (auxProblem2DO2 Nx Ny hh0.ne') mPlus u_γ Lu r - u r| ≤
        (C₀ + (((Nx : ℝ) + 1) * h) ^ 2 / 8 * C₁) * h ^ min p q := by
  let grid := uniform2DGrid Nx Ny 1
  let aux := auxProblem2DO2 Nx Ny hh0.ne'
  obtain ⟨u_h, huh_op_aux, huh_tr⟩ :=
    (bep_reduced_exteriorUnique_iff aux hmPlus hnPlus
      (exteriorUnique_auxProblem2DO2 Nx Ny hh0.ne' mPlus) u_γ Lu).mp hbep
  have huh_op : ∀ z ∈ mPlus, op2DO2 h u_h z = Lu z := fun z hz ↦ by
    have h := huh_op_aux z hz; rwa [auxProblem2DO2_op, op2DO2Helmholtz_zero_eq_op2DO2] at h
  have hw_op : ∀ z ∈ mPlus, |op2DO2 h (u_h - u) z| ≤ C₁ * h ^ p := fun z hz ↦ by
    rw [show op2DO2 h (u_h - u) z = op2DO2 h u_h z - op2DO2 h u z by
      simp only [op2DO2_apply, Pi.sub_apply]; ring, huh_op z hz, abs_sub_comm]
    exact hu_trunc z hz
  have hw_gm : ∀ y ∈ gammaMinus grid mPlus, |(u_h - u) y| ≤ C₀ * h ^ q := fun y hy ↦ by
    have hyg : y ∈ gamma grid mPlus := gammaMinus_subset_gamma grid mPlus hy
    rw [Pi.sub_apply, show u_h y = u_γ ⟨y, hyg⟩ by rw [← huh_tr, traceOn_apply]]
    exact hγ ⟨y, hyg⟩
  intro r hr
  have hgreen := discreteGreen_eq_on_nPlus aux hmPlus hnPlus huh_op_aux hr
  rw [huh_tr] at hgreen; rw [hgreen]
  have hbd := abs_le_on_nPlus_2dO2 hh0 (mul_nonneg hC₁ (pow_nonneg hh0.le p))
    hmPlus hnPlus hw_op hw_gm r hr
  have hp_pow : h ^ p ≤ h ^ min p q := pow_le_pow_of_le_one hh0.le hh1 (Nat.min_le_left p q)
  have hq_pow : h ^ q ≤ h ^ min p q := pow_le_pow_of_le_one hh0.le hh1 (Nat.min_le_right p q)
  calc |u_h r - u r|
      ≤ C₀ * h ^ q + (((Nx : ℝ) + 1) * h) ^ 2 / 8 * (C₁ * h ^ p) := hbd
    _ ≤ C₀ * h ^ min p q + ((((Nx : ℝ) + 1) * h) ^ 2 / 8 * C₁) * h ^ min p q :=
        add_le_add (mul_le_mul_of_nonneg_left hq_pow hC₀)
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hp_pow (by positivity))
    _ = (C₀ + (((Nx : ℝ) + 1) * h) ^ 2 / 8 * C₁) * h ^ min p q := by ring

/-- Exact closed-form evaluation witnessing the necessity of BEP compatibility in `thm:conv`
(`theory.tex:217-226`): on `[0, 1]` with `N = 4m - 1`, `h = 1 / (4m)`, `mPlus = [m + 1, 3m - 1]`
(`m ≥ 2`), the single-node perturbation `u_γ(m + 1) = h²` (`|u_γ| ≤ h²`) produces
`|P_{N⁺γ} u_γ(m + 1)| = ((3m - 1) / 4) * h²`. -/
theorem thm_conv_non_bep_spike {m : ℕ} (hm : 2 ≤ m) {h : ℝ} (hh : 0 < h)
    (hh_eq : h = 1 / (4 * (m : ℝ))) :
    let N : ℕ := 4 * m - 1
    let grid := uniform1DGrid N 1
    let mPlus := Finset.Icc ((m : ℤ) + 1) (3 * (m : ℤ) - 1)
    let u_γ : gamma grid mPlus → ℝ := fun y ↦ if y.1 = (m : ℤ) + 1 then h ^ 2 else 0
    (((N : ℝ) + 1) * h = 1) ∧ mPlus ⊆ grid.m0 ∧ nPlus grid mPlus ⊆ grid.m0 ∧
      (∀ y : gamma grid mPlus, |u_γ y| ≤ h ^ 2) ∧ (m : ℤ) + 1 ∈ nPlus grid mPlus ∧
      |diffPotential (auxProblem1DO2 N hh.ne') mPlus u_γ ((m : ℤ) + 1)| =
        ((3 * (m : ℝ) - 1) / 4) * h ^ 2 := by
  intro N grid mPlus u_γ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hN_cast : (N : ℤ) = 4 * (m : ℤ) - 1 := by dsimp [N]; omega
  have hdom : ((N : ℝ) + 1) * h = 1 := by
    have hN1 : (N : ℝ) + 1 = 4 * (m : ℝ) := by
      exact_mod_cast (show N + 1 = 4 * m by dsimp [N]; omega)
    rw [hN1, hh_eq]; field_simp
  have hmPlus : mPlus ⊆ grid.m0 := fun x hx ↦ by
    dsimp only [mPlus, grid] at hx ⊢
    rw [Finset.mem_Icc] at hx; rw [uniform1DGrid_m0, Finset.mem_Icc, hN_cast]; omega
  have hnPlus : nPlus grid mPlus ⊆ grid.m0 := fun x hx ↦ by
    rcases mem_nPlus.mp hx with ⟨y, hy, hxy⟩
    dsimp only [mPlus, grid] at hy hxy ⊢; rw [Finset.mem_Icc] at hy
    rw [uniform1DGrid_stencil, mem_stencil1D] at hxy
    rw [uniform1DGrid_m0, Finset.mem_Icc, hN_cast]; omega
  have hm1_np : (m : ℤ) + 1 ∈ nPlus grid mPlus :=
    mPlus_subset_nPlus hmPlus (by dsimp [mPlus]; rw [Finset.mem_Icc]; omega)
  have hm_mm : (m : ℤ) ∈ mMinus grid mPlus := by
    rw [mem_mMinus]; refine ⟨?_, ?_⟩
    · dsimp [grid]; rw [Finset.mem_Icc, hN_cast]; omega
    · dsimp [mPlus]; rw [Finset.mem_Icc]; omega
  have hm1_gamma : (m : ℤ) + 1 ∈ gamma grid mPlus :=
    mem_gamma.mpr ⟨hm1_np, mem_nMinus.mpr ⟨(m : ℤ), hm_mm,
      by dsimp [grid]; rw [mem_stencil1D]; omega⟩⟩
  have hu_γ_le : ∀ y : gamma grid mPlus, |u_γ y| ≤ h ^ 2 := fun y ↦ by
    dsimp only [u_γ]; split_ifs
    · rw [abs_of_pos (pow_pos hh 2)]
    · rw [abs_zero]; exact (pow_pos hh 2).le
  have hv₀ : ∀ z : ℤ, zeroExtOn (gamma grid mPlus) u_γ z =
      if z = (m : ℤ) + 1 then h ^ 2 else 0 := fun z ↦ by
    by_cases hz : z = (m : ℤ) + 1
    · subst hz; rw [zeroExtOn_of_mem _ hm1_gamma]
    · by_cases hzg : z ∈ gamma grid mPlus
      · rw [zeroExtOn_of_mem _ hzg]
      · rw [zeroExtOn_of_notMem _ hzg, ite_eq_right hz]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have hrhs : ∀ y ∈ grid.m0,
      indicatorOn (mMinus grid mPlus) y * op1DO2 h (zeroExtOn (gamma grid mPlus) u_γ) y =
        if y = (m : ℤ) then 1 else 0 := fun y hy ↦ by
    dsimp only [grid] at hy; rw [uniform1DGrid_m0, Finset.mem_Icc, hN_cast] at hy
    by_cases hym : y = (m : ℤ)
    · subst hym
      rw [indicatorOn_of_mem hm_mm, one_mul, ite_eq_left rfl, op1DO2_apply, hv₀, hv₀, hv₀,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; field_simp; ring
    · rw [ite_eq_right hym]
      by_cases hyp : y ∈ mPlus
      · rw [indicatorOn_of_notMem (fun h' ↦ (mem_mMinus.mp h').2 hyp), zero_mul]
      · dsimp only [mPlus] at hyp; rw [Finset.mem_Icc] at hyp
        rw [op1DO2_apply, hv₀, hv₀, hv₀, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]; ring
  let W : ℤ → ℝ := fun j ↦
    if j ≤ (m : ℤ) then -(3 / 4 : ℝ) * h ^ 2 * (j : ℝ)
    else -(1 / 4 : ℝ) * h ^ 2 * (4 * (m : ℝ) - (j : ℝ))
  have hW_ge : ∀ j : ℤ, (m : ℤ) ≤ j →
      W j = -(1 / 4 : ℝ) * h ^ 2 * (4 * (m : ℝ) - (j : ℝ)) := fun j hj ↦ by
    dsimp only [W]; split_ifs with hle
    · have hjm : j = (m : ℤ) := by omega
      subst hjm; push_cast; ring
    · rfl
  have hW_bc : homBC1DO2 N W := (homBC1DO2_iff N W).mpr fun j hj ↦ by
    rw [Finset.mem_sdiff, nZero_uniform1DGrid (by dsimp [N]; omega) 1, uniform1DGrid_m0,
      Finset.mem_Icc, Finset.mem_Icc, hN_cast] at hj
    rcases (by omega : j = 0 ∨ j = 4 * (m : ℤ)) with rfl | rfl
    · dsimp only [W]; rw [ite_eq_left (by omega)]; simp
    · rw [hW_ge _ (by omega)]; push_cast; ring
  have hW_op : ∀ y ∈ grid.m0, op1DO2 h W y = if y = (m : ℤ) then 1 else 0 := fun y hy ↦ by
    dsimp only [grid] at hy; rw [uniform1DGrid_m0, Finset.mem_Icc, hN_cast] at hy
    by_cases hlt : y < (m : ℤ)
    · rw [ite_eq_right (by omega), op1DO2_apply]; dsimp only [W]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; push_cast; ring
    · by_cases heq : y = (m : ℤ)
      · subst heq; rw [ite_eq_left rfl, op1DO2_apply]; dsimp only [W]
        rw [ite_eq_left (by omega), ite_eq_left le_rfl, ite_eq_right (by omega)]
        push_cast; field_simp; ring
      · rw [ite_eq_right heq, op1DO2_apply, hW_ge _ (by omega), hW_ge _ (by omega),
          hW_ge _ (by omega)]; push_cast; ring
  let aux := auxProblem1DO2 N hh.ne'
  have hsol_W : aux.IsSolution
      (fun y ↦ indicatorOn (mMinus grid mPlus) y * aux.op (zeroExtOn (gamma grid mPlus) u_γ) y)
      W := ⟨fun y hy ↦ by dsimp only; rw [auxProblem1DO2_op, hW_op y hy, hrhs y hy],
        by rwa [auxProblem1DO2_homBC]⟩
  have hm1_n0 : (m : ℤ) + 1 ∈ grid.m0.biUnion grid.stencil := by
    rw [← nZero_def]; exact nPlus_subset_nZero hmPlus hm1_np
  have hdp_eq : diffPotential aux mPlus u_γ ((m : ℤ) + 1) = W ((m : ℤ) + 1) := by
    rw [diffPotential_apply]
    exact aux.eq_on_nZero_of_isSolution (aux.isSolution_solve _) hsol_W ((m : ℤ) + 1) hm1_n0
  have hW_val : W ((m : ℤ) + 1) = -(((3 * (m : ℝ) - 1) / 4) * h ^ 2) := by
    rw [hW_ge _ (by omega)]; push_cast; ring
  have hcoeff_pos : 0 < ((3 * (m : ℝ) - 1) / 4) * h ^ 2 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact mul_pos (by linarith) (pow_pos hh 2)
  refine ⟨hdom, hmPlus, hnPlus, hu_γ_le, hm1_np, ?_⟩
  rw [hdp_eq, hW_val, abs_neg, abs_of_pos hcoeff_pos]

/-- **Source erratum counterexample (, `theory.tex:217-226`)**: without BEP
compatibility on `u_γ`, no uniform constant `K` can bound `‖P_{N⁺γ} u_γ - Tr_{N⁺} P_{DΓ} u_Γ‖_∞`
by `K h²` across mesh refinements on `[0, 1]`, even for exact zero continuous data `u ≡ 0`, `z ≡ 0`
and `‖u_γ - Tr_γ u‖_∞ ≤ h²` (`q = 2`). -/
theorem thm_conv_non_bep_counterexample (K : ℝ) :
    ∃ (m : ℕ) (h : ℝ) (hh : 0 < h), 2 ≤ m ∧ h = 1 / (4 * (m : ℝ)) ∧
      let N : ℕ := 4 * m - 1
      let grid := uniform1DGrid N 1
      let mPlus := Finset.Icc ((m : ℤ) + 1) (3 * (m : ℤ) - 1)
      let u_γ : gamma grid mPlus → ℝ := fun y ↦ if y.1 = (m : ℤ) + 1 then h ^ 2 else 0
      (((N : ℝ) + 1) * h = 1) ∧
        (∀ y : gamma grid mPlus, |u_γ y - (0 : ℤ → ℝ) y.1| ≤ h ^ 2) ∧
        (m : ℤ) + 1 ∈ nPlus grid mPlus ∧
        K * h ^ 2 <
          |diffPotential (auxProblem1DO2 N hh.ne') mPlus u_γ ((m : ℤ) + 1) -
            contDiffPotential (0 : ℤ → ℝ) (0 : ℤ → ℝ) ((m : ℤ) + 1)| := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((4 * K + 1) / 3)
  let m : ℕ := max 2 k
  have hm : 2 ≤ m := le_max_left 2 k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let h : ℝ := 1 / (4 * (m : ℝ))
  have hh : 0 < h := by dsimp [h]; positivity
  have hkm : ((4 * K + 1) / 3 : ℝ) < (m : ℝ) :=
    hk.trans_le (by exact_mod_cast le_max_right 2 k)
  obtain ⟨hdom, _, _, hu_γ_le, hm1_np, hval⟩ := thm_conv_non_bep_spike hm hh rfl
  refine ⟨m, h, hh, hm, rfl, hdom, fun y ↦ by simpa using hu_γ_le y, hm1_np, ?_⟩
  simp only [contDiffPotential_apply, Pi.zero_apply, sub_zero]
  rw [hval]
  exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hh 2)

end MainConvergence

end Papers.arxiv_2211_06133
