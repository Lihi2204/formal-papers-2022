module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyao Zhu, Juntao Huang, Yang Yang,
   "Bound-preserving discontinuous Galerkin methods with modified Patankar time integrations for
   chemical reacting flows", arXiv:2211.05600, https://arxiv.org/abs/2211.05600. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05600.Witnesses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composition-Dependent Adiabatic Index `γ(c)` for Section 3.2 and Step 4 Failure

Instantiates the general-EOS convexity and DG convection CFL positivity theorems from `EulerDG.lean`
for Section 1's composition-dependent mixture adiabatic index `mixtureGamma R M_mol C_v`
(`paper.tex:75-82, 415, 434-440`), and proves that Section 3.4 Step 4's pressure-based limiter
formula fails under variable `γ(c)` even with a positive safety margin `ε_p = 1`:

* `Papers.arxiv_2211_05600.convex_inAdmissibleSet_mixtureGamma`: convexity of the admissible set `G`
  (`paper.tex:415`) for arbitrary positive specific heats `C_{v,i} > 0` and molar masses `M_i > 0`.
* `Papers.arxiv_2211_05600.convectionCellAverageUpdate_mixtureGamma_inAdmissibleSet`: `Theorem 3.2`
  (`paper.tex:434-440`) for composition-dependent `mixtureGamma`.
* `Papers.arxiv_2211_05600.convectionCellAverageUpdateOf_inAdmissibleSet_of_tensorPoly`,
  `Papers.arxiv_2211_05600.convectionCellAverageUpdate_mixtureGamma_inAdmissibleSet_of_tensorPoly`:
  `Q^k` tensor-product polynomial CFL corollaries for general `γFn` and `mixtureGamma`.
* `Papers.arxiv_2211_05600.convectionCellAverageUpdate_mixtureGamma_nonvacuous`: unconditional
  non-vacuity witness on a genuine monoatomic/diatomic mixture (`C_v = ![3/2, 5/2]`) with spatially
  varying species composition.
* `Papers.arxiv_2211_05600.variable_gamma_breaks_step4_pressure_limiter`: concrete counterexample
  showing why Section 3.4 Step 4's pressure-limiter formula forces constant `γ > 1`.

## Source correspondence

* `paper.tex` (`Eq. (1.2)`, `G`, `Theorem 3.2`, Section 3.4 Step 4): lines 75–82, 404–440, 505–508.
-/

public section

namespace Papers.arxiv_2211_05600

open scoped BigOperators Polynomial

/-- Convexity of the admissible set `G` (`paper.tex:415`) for Section 1's composition-dependent
mixture adiabatic index `γ(c) = 1 + (R ∑_i c_i / M_i) / (∑_i c_i C_{v,i})`. -/
theorem convex_inAdmissibleSet_mixtureGamma {M : ℕ} (hM_pos : 0 < M) {R : ℝ} (hR : 0 < R)
    {M_mol C_v : Fin M → ℝ} (hM : ∀ i, 0 < M_mol i) (hCv : ∀ i, 0 < C_v i)
    (q : Fin M → ℝ) :
    Convex ℝ {U : ReactiveEulerState M | InAdmissibleSetOf (mixtureGamma R M_mol C_v) q U} :=
  convex_inAdmissibleSetOf (fun _ hc ↦ mixtureGamma_gt_one hM_pos hR hM hCv hc) q

/-- **`Theorem 3.2` (`paper.tex:434-440`) for composition-dependent `mixtureGamma`**: the
forward-Euler DG convection cell-average update preserves `InAdmissibleSetOf (mixtureGamma ...)`
under the CFL condition `α * (Δt / Δx + Δt / Δy) ≤ ω̂₀`. -/
theorem convectionCellAverageUpdate_mixtureGamma_inAdmissibleSet {M : ℕ} (hM_pos : 0 < M)
    {R α Δt xL xR yB yT : ℝ} (hR : 0 < R) {M_mol C_v q : Fin M → ℝ}
    (hM : ∀ i, 0 < M_mol i) (hCv : ∀ i, 0 < C_v i)
    {M_gauss M_lob : ℕ} (hM_lob : 1 ≤ M_lob)
    (hΔt : 0 < Δt) (hΔx : 0 < xR - xL) (hΔy : 0 < yT - yB)
    {U_K : ℝ × ℝ → ReactiveEulerState M} {U_bar : ReactiveEulerState M}
    {U_extL U_extR U_extB U_extT : Fin (M_gauss + 1) → ReactiveEulerState M}
    (hbar_x : U_bar = ∑ r : Fin (M_lob + 1), ∑ β : Fin (M_gauss + 1),
      ((Quadrature.gaussLobattoUnitRule M_lob).weights r *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights β) •
      U_K (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β))
    (hbar_y : U_bar = ∑ β : Fin (M_gauss + 1), ∑ s : Fin (M_lob + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights β *
        (Quadrature.gaussLobattoUnitRule M_lob).weights s) •
      U_K (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob s))
    (hU_S : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSetOf (mixtureGamma R M_mol C_v) q (U_K p))
    (hU_extL : ∀ β, InAdmissibleSetOf (mixtureGamma R M_mol C_v) q (U_extL β))
    (hU_extR : ∀ β, InAdmissibleSetOf (mixtureGamma R M_mol C_v) q (U_extR β))
    (hU_extB : ∀ β, InAdmissibleSetOf (mixtureGamma R M_mol C_v) q (U_extB β))
    (hU_extT : ∀ β, InAdmissibleSetOf (mixtureGamma R M_mol C_v) q (U_extT β))
    (hwave_K : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (U_K p)| +
        ReactiveEulerState.soundSpeedOf (mixtureGamma R M_mol C_v) q (U_K p) ≤ α ∧
      |ReactiveEulerState.velY (U_K p)| +
        ReactiveEulerState.soundSpeedOf (mixtureGamma R M_mol C_v) q (U_K p) ≤ α)
    (hwave_extL : ∀ β, |ReactiveEulerState.velX (U_extL β)| +
      ReactiveEulerState.soundSpeedOf (mixtureGamma R M_mol C_v) q (U_extL β) ≤ α)
    (hwave_extR : ∀ β, |ReactiveEulerState.velX (U_extR β)| +
      ReactiveEulerState.soundSpeedOf (mixtureGamma R M_mol C_v) q (U_extR β) ≤ α)
    (hwave_extB : ∀ β, |ReactiveEulerState.velY (U_extB β)| +
      ReactiveEulerState.soundSpeedOf (mixtureGamma R M_mol C_v) q (U_extB β) ≤ α)
    (hwave_extT : ∀ β, |ReactiveEulerState.velY (U_extT β)| +
      ReactiveEulerState.soundSpeedOf (mixtureGamma R M_mol C_v) q (U_extT β) ≤ α)
    (hcfl : α * (Δt / (xR - xL) + Δt / (yT - yB)) ≤
      (Quadrature.gaussLobattoUnitRule M_lob).weights 0) :
    InAdmissibleSetOf (mixtureGamma R M_mol C_v) q
      (convectionCellAverageUpdateOf (mixtureGamma R M_mol C_v) q α Δt xL xR yB yT M_gauss U_K
        U_bar U_extL U_extR U_extB U_extT) :=
  convectionCellAverageUpdateOf_inAdmissibleSet
    (fun _ hc ↦ mixtureGamma_gt_one hM_pos hR hM hCv hc)
    hM_lob hΔt hΔx hΔy hbar_x hbar_y hU_S hU_extL hU_extR hU_extB hU_extT
    hwave_K hwave_extL hwave_extR hwave_extB hwave_extT hcfl

/-- **`Q^k` Tensor-Product Polynomial CFL Corollary (`Theorem 3.2`) for general `γFn`**:
for any `Q^k` polynomial state with `1 ≤ M_lob`, `k ≤ 2 * M_gauss + 1`, and
`k ≤ 2 * M_lob - 1`, `convectionCellAverageUpdateOf` preserves `InAdmissibleSetOf γFn q`. -/
theorem convectionCellAverageUpdateOf_inAdmissibleSet_of_tensorPoly
    {M N k M_gauss M_lob : ℕ} {γFn : (Fin M → ℝ) → ℝ} {α Δt xL xR yB yT : ℝ}
    (hγ : ∀ c : Fin M → ℝ, (∀ i, 0 < c i) → 1 < γFn c) (hM_lob : 1 ≤ M_lob)
    (hdeg_gauss : k ≤ 2 * M_gauss + 1) (hdeg_lob : k ≤ 2 * M_lob - 1)
    (hΔt : 0 < Δt) (hΔx : 0 < xR - xL) (hΔy : 0 < yT - yB)
    {q : Fin M → ℝ}
    (Px Py : Fin N → ℝ[X]) (V : Fin N → ReactiveEulerState M)
    (hdeg : ∀ m, (Px m).natDegree ≤ k ∧ (Py m).natDegree ≤ k)
    {U_extL U_extR U_extB U_extT : Fin (M_gauss + 1) → ReactiveEulerState M}
    (hU_S : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSetOf γFn q (tensorPolyState Px Py V p))
    (hU_extL : ∀ β, InAdmissibleSetOf γFn q (U_extL β))
    (hU_extR : ∀ β, InAdmissibleSetOf γFn q (U_extR β))
    (hU_extB : ∀ β, InAdmissibleSetOf γFn q (U_extB β))
    (hU_extT : ∀ β, InAdmissibleSetOf γFn q (U_extT β))
    (hwave_K : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (tensorPolyState Px Py V p)| +
        ReactiveEulerState.soundSpeedOf γFn q (tensorPolyState Px Py V p) ≤ α ∧
      |ReactiveEulerState.velY (tensorPolyState Px Py V p)| +
        ReactiveEulerState.soundSpeedOf γFn q (tensorPolyState Px Py V p) ≤ α)
    (hwave_extL : ∀ β, |ReactiveEulerState.velX (U_extL β)| +
      ReactiveEulerState.soundSpeedOf γFn q (U_extL β) ≤ α)
    (hwave_extR : ∀ β, |ReactiveEulerState.velX (U_extR β)| +
      ReactiveEulerState.soundSpeedOf γFn q (U_extR β) ≤ α)
    (hwave_extB : ∀ β, |ReactiveEulerState.velY (U_extB β)| +
      ReactiveEulerState.soundSpeedOf γFn q (U_extB β) ≤ α)
    (hwave_extT : ∀ β, |ReactiveEulerState.velY (U_extT β)| +
      ReactiveEulerState.soundSpeedOf γFn q (U_extT β) ≤ α)
    (hcfl : α * (Δt / (xR - xL) + Δt / (yT - yB)) ≤
      (Quadrature.gaussLobattoUnitRule M_lob).weights 0) :
    InAdmissibleSetOf γFn q
      (convectionCellAverageUpdateOf γFn q α Δt xL xR yB yT M_gauss
        (tensorPolyState Px Py V)
        (tensorPolyCellAvg xL xR yB yT Px Py V)
        U_extL U_extR U_extB U_extT) :=
  convectionCellAverageUpdateOf_inAdmissibleSet hγ hM_lob hΔt hΔx hΔy
    (tensorPolyCellAvg_eq_lobatto_gauss hM_lob hdeg_lob hdeg_gauss xL xR yB yT Px Py V hdeg)
    (tensorPolyCellAvg_eq_gauss_lobatto hM_lob hdeg_gauss hdeg_lob xL xR yB yT Px Py V hdeg)
    hU_S hU_extL hU_extR hU_extB hU_extT hwave_K hwave_extL hwave_extR hwave_extB hwave_extT hcfl

/-- **`Q^k` Tensor-Product Polynomial CFL Corollary (`Theorem 3.2`) for `mixtureGamma`**:
instantiation of `convectionCellAverageUpdateOf_inAdmissibleSet_of_tensorPoly` for Section 1's
composition-dependent `mixtureGamma`. -/
theorem convectionCellAverageUpdate_mixtureGamma_inAdmissibleSet_of_tensorPoly
    {M N k M_gauss M_lob : ℕ} (hM_pos : 0 < M) {R α Δt xL xR yB yT : ℝ} (hR : 0 < R)
    {M_mol C_v q : Fin M → ℝ} (hM : ∀ i, 0 < M_mol i) (hCv : ∀ i, 0 < C_v i)
    (hM_lob : 1 ≤ M_lob)
    (hdeg_gauss : k ≤ 2 * M_gauss + 1) (hdeg_lob : k ≤ 2 * M_lob - 1)
    (hΔt : 0 < Δt) (hΔx : 0 < xR - xL) (hΔy : 0 < yT - yB)
    (Px Py : Fin N → ℝ[X]) (V : Fin N → ReactiveEulerState M)
    (hdeg : ∀ m, (Px m).natDegree ≤ k ∧ (Py m).natDegree ≤ k)
    {U_extL U_extR U_extB U_extT : Fin (M_gauss + 1) → ReactiveEulerState M}
    (hU_S : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSetOf (mixtureGamma R M_mol C_v) q (tensorPolyState Px Py V p))
    (hU_extL : ∀ β, InAdmissibleSetOf (mixtureGamma R M_mol C_v) q (U_extL β))
    (hU_extR : ∀ β, InAdmissibleSetOf (mixtureGamma R M_mol C_v) q (U_extR β))
    (hU_extB : ∀ β, InAdmissibleSetOf (mixtureGamma R M_mol C_v) q (U_extB β))
    (hU_extT : ∀ β, InAdmissibleSetOf (mixtureGamma R M_mol C_v) q (U_extT β))
    (hwave_K : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (tensorPolyState Px Py V p)| +
        ReactiveEulerState.soundSpeedOf (mixtureGamma R M_mol C_v) q
          (tensorPolyState Px Py V p) ≤ α ∧
      |ReactiveEulerState.velY (tensorPolyState Px Py V p)| +
        ReactiveEulerState.soundSpeedOf (mixtureGamma R M_mol C_v) q
          (tensorPolyState Px Py V p) ≤ α)
    (hwave_extL : ∀ β, |ReactiveEulerState.velX (U_extL β)| +
      ReactiveEulerState.soundSpeedOf (mixtureGamma R M_mol C_v) q (U_extL β) ≤ α)
    (hwave_extR : ∀ β, |ReactiveEulerState.velX (U_extR β)| +
      ReactiveEulerState.soundSpeedOf (mixtureGamma R M_mol C_v) q (U_extR β) ≤ α)
    (hwave_extB : ∀ β, |ReactiveEulerState.velY (U_extB β)| +
      ReactiveEulerState.soundSpeedOf (mixtureGamma R M_mol C_v) q (U_extB β) ≤ α)
    (hwave_extT : ∀ β, |ReactiveEulerState.velY (U_extT β)| +
      ReactiveEulerState.soundSpeedOf (mixtureGamma R M_mol C_v) q (U_extT β) ≤ α)
    (hcfl : α * (Δt / (xR - xL) + Δt / (yT - yB)) ≤
      (Quadrature.gaussLobattoUnitRule M_lob).weights 0) :
    InAdmissibleSetOf (mixtureGamma R M_mol C_v) q
      (convectionCellAverageUpdateOf (mixtureGamma R M_mol C_v) q α Δt xL xR yB yT M_gauss
        (tensorPolyState Px Py V)
        (tensorPolyCellAvg xL xR yB yT Px Py V)
        U_extL U_extR U_extB U_extT) :=
  convectionCellAverageUpdateOf_inAdmissibleSet_of_tensorPoly
    (fun _ hc ↦ mixtureGamma_gt_one hM_pos hR hM hCv hc)
    hM_lob hdeg_gauss hdeg_lob hΔt hΔx hΔy Px Py V hdeg
    hU_S hU_extL hU_extR hU_extB hU_extT
    hwave_K hwave_extL hwave_extR hwave_extB hwave_extT hcfl

/-- Unconditional non-vacuity witness for
`convectionCellAverageUpdate_mixtureGamma_inAdmissibleSet_of_tensorPoly` on a non-constant
`Q^1` monoatomic/diatomic mixture (`C_v = ![3/2, 5/2]`, `M_mol = ![1, 1]`, `R = 1`) where the
effective adiabatic index `γ(c)` varies genuinely across the cell (`γ(0, y) = 19/13` vs
`γ(1, y) = 3/2`). -/
theorem convectionCellAverageUpdate_mixtureGamma_nonvacuous :
    let R : ℝ := 1
    let M_mol : Fin 2 → ℝ := ![1, 1]
    let C_v : Fin 2 → ℝ := ![3 / 2, 5 / 2]
    let q : Fin 2 → ℝ := ![1, 0]
    let V₀ : ReactiveEulerState 2 :=
      { rho := 1, momX := 1 / 4, momY := 0, energy := 5, species := ![1 / 3, 2 / 3]
        sum_species := by simp [Fin.sum_univ_two]; norm_num }
    let V₁ : ReactiveEulerState 2 :=
      { rho := 2, momX := 1 / 2, momY := 0, energy := 8, species := ![1, 1]
        sum_species := by simp [Fin.sum_univ_two]; norm_num }
    let Px : Fin 2 → ℝ[X] := ![1 - Polynomial.X, Polynomial.X]
    let Py : Fin 2 → ℝ[X] := ![1, 1]
    let V : Fin 2 → ReactiveEulerState 2 := ![V₀, V₁]
    ∃ U_upd : ReactiveEulerState 2,
      U_upd = convectionCellAverageUpdateOf (mixtureGamma R M_mol C_v) q 3 (1 / 12) 0 1 0 1 1
        (tensorPolyState Px Py V) (tensorPolyCellAvg 0 1 0 1 Px Py V)
        (fun _ ↦ V₀) (fun _ ↦ V₁) (fun _ ↦ V₀) (fun _ ↦ V₁) ∧
      InAdmissibleSetOf (mixtureGamma R M_mol C_v) q U_upd := by
  let R : ℝ := 1
  let M_mol : Fin 2 → ℝ := ![1, 1]
  let C_v : Fin 2 → ℝ := ![3 / 2, 5 / 2]
  let q : Fin 2 → ℝ := ![1, 0]
  let V₀ : ReactiveEulerState 2 :=
    { rho := 1, momX := 1 / 4, momY := 0, energy := 5, species := ![1 / 3, 2 / 3]
      sum_species := by simp [Fin.sum_univ_two]; norm_num }
  let V₁ : ReactiveEulerState 2 :=
    { rho := 2, momX := 1 / 2, momY := 0, energy := 8, species := ![1, 1]
      sum_species := by simp [Fin.sum_univ_two]; norm_num }
  let Px : Fin 2 → ℝ[X] := ![1 - Polynomial.X, Polynomial.X]
  let Py : Fin 2 → ℝ[X] := ![1, 1]
  let V : Fin 2 → ReactiveEulerState 2 := ![V₀, V₁]
  have hM_mol : ∀ i, 0 < M_mol i := fun i ↦ by fin_cases i <;> norm_num [M_mol]
  have hCv : ∀ i, 0 < C_v i := fun i ↦ by fin_cases i <;> norm_num [C_v]
  have hdeg : ∀ m, (Px m).natDegree ≤ 1 ∧ (Py m).natDegree ≤ 1 := fun m ↦ by
    fin_cases m
    · constructor
      · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      · simp [Py]
    · simp [Px, Py]
  have hmix_le : ∀ {c : Fin 2 → ℝ}, (∀ i, 0 < c i) → mixtureGamma R M_mol C_v c ≤ 5 / 3 := by
    intro c hc
    have hc0 := hc 0
    have hc1 := hc 1
    rw [mixtureGamma_def]
    simp only [R, M_mol, C_v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_one, one_mul]
    have hden : 0 < c 0 * (3 / 2) + c 1 * (5 / 2) := by positivity
    have hdiv : (c 0 + c 1) / (c 0 * (3 / 2) + c 1 * (5 / 2)) ≤ 2 / 3 :=
      (div_le_iff₀ hden).mpr (by linarith)
    linarith
  have hstate : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      let U := (1 - t) • V₀ + t • V₁
      InAdmissibleSetOf (mixtureGamma R M_mol C_v) q U ∧
      |U.velX| + U.soundSpeedOf (mixtureGamma R M_mol C_v) q ≤ 3 ∧
      |U.velY| + U.soundSpeedOf (mixtureGamma R M_mol C_v) q ≤ 3 := by
    intro t ht0 ht1 U
    have hrho : U.rho = 1 + t := by simp [U, V₀, V₁]; ring
    have hmomX : U.momX = (1 + t) / 4 := by simp [U, V₀, V₁]; ring
    have hmomY : U.momY = 0 := by simp [U, V₀, V₁]
    have hE : U.energy = 5 + 3 * t := by simp [U, V₀, V₁]; ring
    have hc0 : U.species 0 = (1 + 2 * t) / 3 := by simp [U, V₀, V₁]; ring
    have hc1 : U.species 1 = (2 + t) / 3 := by simp [U, V₀, V₁]; ring
    have hsp : ∀ i, 0 < U.species i := fun i ↦ by
      fin_cases i
      · change 0 < U.species 0; rw [hc0]; positivity
      · change 0 < U.species 1; rw [hc1]; positivity
    have hγU : 1 < mixtureGamma R M_mol C_v U.species :=
      mixtureGamma_gt_one (by norm_num) (by norm_num) hM_mol hCv hsp
    have hγU_le : mixtureGamma R M_mol C_v U.species ≤ 5 / 3 := hmix_le hsp
    have hρ_pos : 0 < U.rho := by rw [hrho]; linarith
    have hie_eq : U.internalEnergy q =
        5 + 3 * t - ((1 + t) / 4) ^ 2 / (2 * (1 + t)) - (1 + 2 * t) / 3 := by
      rw [ReactiveEulerState.internalEnergy_def, ReactiveEulerState.kineticEnergy_def,
        Fin.sum_univ_two, hE, hmomX, hmomY, hrho, hc0, hc1]
      simp [q]
    have hie_bounds : 4 < U.internalEnergy q ∧ U.internalEnergy q ≤ 5 + 3 * t := by
      rw [hie_eq]
      have hkin_nonneg : 0 ≤ ((1 + t) / 4) ^ 2 / (2 * (1 + t)) := by positivity
      have hkin_le : ((1 + t) / 4) ^ 2 / (2 * (1 + t)) ≤ 1 / 16 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      constructor <;> linarith
    have hp_pos : 0 < U.pressureOf (mixtureGamma R M_mol C_v) q := by
      rw [ReactiveEulerState.pressureOf_def]
      exact mul_pos (sub_pos.mpr hγU) (by linarith [hie_bounds.1])
    have hp_le : U.pressureOf (mixtureGamma R M_mol C_v) q ≤ (2 / 3) * (5 + 3 * t) := by
      rw [ReactiveEulerState.pressureOf_def]
      nlinarith [hie_bounds.1, hie_bounds.2, hγU, hγU_le]
    have hu : U.velX = 1 / 4 := by
      rw [ReactiveEulerState.velX_def, hmomX, hrho]
      field_simp [hρ_pos.ne']
    have hv : U.velY = 0 := by rw [ReactiveEulerState.velY_def, hmomY, zero_div]
    have hc_le : U.soundSpeedOf (mixtureGamma R M_mol C_v) q ≤ 11 / 4 := by
      rw [ReactiveEulerState.soundSpeedOf_def]
      have hrad : mixtureGamma R M_mol C_v U.species *
          U.pressureOf (mixtureGamma R M_mol C_v) q / U.rho ≤ (11 / 4) ^ 2 := by
        rw [div_le_iff₀ hρ_pos, hrho]
        have hm1 : mixtureGamma R M_mol C_v U.species *
            U.pressureOf (mixtureGamma R M_mol C_v) q ≤ (5 / 3) * ((2 / 3) * (5 + 3 * t)) :=
          mul_le_mul hγU_le hp_le hp_pos.le (by norm_num)
        nlinarith
      calc Real.sqrt (mixtureGamma R M_mol C_v U.species *
              U.pressureOf (mixtureGamma R M_mol C_v) q / U.rho)
          ≤ Real.sqrt ((11 / 4) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = 11 / 4 := Real.sqrt_sq (by norm_num)
    refine ⟨inAdmissibleSetOf_iff.mpr ⟨hρ_pos, hp_pos, hsp⟩, ?_, ?_⟩
    · rw [hu]; norm_num; linarith
    · rw [hv, abs_zero, zero_add]; linarith
  have hpoly_eq : ∀ p : ℝ × ℝ,
      tensorPolyState Px Py V p = (1 - p.1) • V₀ + p.1 • V₁ := by
    intro p
    rw [tensorPolyState_def]
    simp [Fin.sum_univ_two, Px, Py, V]
  have hcoord01 : ∀ p ∈ cellQuadratureNodes 0 1 0 1 1 1, 0 ≤ p.1 ∧ p.1 ≤ 1 := by
    intro p hp
    rcases (mem_cellQuadratureNodes_iff 0 1 0 1 1 1 p).mp hp with
      ⟨β, _, rfl⟩ | ⟨r, _, rfl⟩ | ⟨β₁, _, rfl⟩
    · have h01 := Quadrature.gaussLegendreUnitNodes_mem_Ioo 1 β
      rw [cellGaussNodes_apply, affineNode_def]
      exact ⟨by linarith [h01.1], by linarith [h01.2]⟩
    · have h01 := Quadrature.gaussLobattoUnitNodes_mem_Icc 1 r
      rw [cellLobattoNodes_apply, affineNode_def]
      exact ⟨by linarith [h01.1], by linarith [h01.2]⟩
    · have h01 := Quadrature.gaussLegendreUnitNodes_mem_Ioo 1 β₁
      rw [cellGaussNodes_apply, affineNode_def]
      exact ⟨by linarith [h01.1], by linarith [h01.2]⟩
  have hw0 : (Quadrature.gaussLobattoUnitRule 1).weights 0 = 1 / 2 := by
    have hsum : ∑ i : Fin 2, (Quadrature.gaussLobattoUnitRule 1).weights i = 1 :=
      (Quadrature.isExactOfDegree_gaussLobattoUnitRule (M := 1) le_rfl).sum_weights
    have hsym : (Quadrature.gaussLobattoUnitRule 1).weights 1 =
        (Quadrature.gaussLobattoUnitRule 1).weights 0 :=
      gaussLobattoUnitRule_weights_last_eq_zero (M := 1) le_rfl
    rw [Fin.sum_univ_two, hsym] at hsum; linarith
  refine ⟨_, rfl, ?_⟩
  refine convectionCellAverageUpdate_mixtureGamma_inAdmissibleSet_of_tensorPoly
    (by norm_num) (by norm_num) hM_mol hCv le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) Px Py V hdeg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [hpoly_eq p]
    exact (hstate (hcoord01 p hp).1 (hcoord01 p hp).2).1
  · intro _; simpa [R, q, V₀, V₁] using (hstate le_rfl zero_le_one).1
  · intro _; simpa [R, q, V₀, V₁] using (hstate zero_le_one le_rfl).1
  · intro _; simpa [R, q, V₀, V₁] using (hstate le_rfl zero_le_one).1
  · intro _; simpa [R, q, V₀, V₁] using (hstate zero_le_one le_rfl).1
  · intro p hp
    rw [hpoly_eq p]
    have hs := hstate (hcoord01 p hp).1 (hcoord01 p hp).2
    exact ⟨hs.2.1, hs.2.2⟩
  · intro _; simpa [R, q, V₀, V₁] using (hstate le_rfl zero_le_one).2.1
  · intro _; simpa [R, q, V₀, V₁] using (hstate zero_le_one le_rfl).2.1
  · intro _; simpa [R, q, V₀, V₁] using (hstate le_rfl zero_le_one).2.2
  · intro _; simpa [R, q, V₀, V₁] using (hstate zero_le_one le_rfl).2.2
  · rw [hw0]; norm_num

/-- **Variable `γ(c)` breaks Section 3.4 Step 4's pressure-based limiter formula
(`paper.tex:505-508`)**: on a monoatomic/diatomic mixture (`C_v = ![3/2, 5/2]`, `M_mol = ![1, 1]`,
`R = 1`, `q = ![0, 0]`), even with a positive safety margin `ε_p = 1`, the Step 4 limiter
coefficient `θ = (p_mix(U_bar) - ε_p) / (p_mix(U_bar) - p_mix(U_tilde))` yields `0 < θ < 1`
yet maps `U_new = (1 - θ) • U_bar + θ • U_tilde` to `p_mix(U_new) < 0`. This confirms why
Section 3.4 Step 4 requires constant `γ > 1`, whereas convexity of `G` and Theorem 3.2 hold for
`mixtureGamma`. -/
theorem variable_gamma_breaks_step4_pressure_limiter :
    let R : ℝ := 1
    let M_mol : Fin 2 → ℝ := ![1, 1]
    let C_v : Fin 2 → ℝ := ![3 / 2, 5 / 2]
    let q : Fin 2 → ℝ := ![0, 0]
    let ε_p : ℝ := 1
    ∃ U_bar U_tilde : ReactiveEulerState 2,
      InAdmissibleSetOf (mixtureGamma R M_mol C_v) q U_bar ∧
      ε_p < U_bar.pressureOf (mixtureGamma R M_mol C_v) q ∧
      0 < U_tilde.rho ∧
      (∀ i, 0 < U_tilde.species i) ∧
      U_tilde.pressureOf (mixtureGamma R M_mol C_v) q < 0 ∧
      let θ := (U_bar.pressureOf (mixtureGamma R M_mol C_v) q - ε_p) /
        (U_bar.pressureOf (mixtureGamma R M_mol C_v) q -
          U_tilde.pressureOf (mixtureGamma R M_mol C_v) q)
      let U_new := (1 - θ) • U_bar + θ • U_tilde
      0 < θ ∧ θ < 1 ∧
      U_new.pressureOf (mixtureGamma R M_mol C_v) q < 0 ∧
      ¬ InAdmissibleSetOf (mixtureGamma R M_mol C_v) q U_new := by
  let R : ℝ := 1
  let M_mol : Fin 2 → ℝ := ![1, 1]
  let C_v : Fin 2 → ℝ := ![3 / 2, 5 / 2]
  let q : Fin 2 → ℝ := ![0, 0]
  let U_bar : ReactiveEulerState 2 :=
    { rho := 101, momX := 0, momY := 0, energy := 1525 / 101, species := ![100, 1]
      sum_species := by simp [Fin.sum_univ_two]; norm_num }
  let U_tilde : ReactiveEulerState 2 :=
    { rho := 101, momX := 0, momY := 0, energy := -(2515 / 101), species := ![1, 100]
      sum_species := by simp [Fin.sum_univ_two]; norm_num }
  have hp_bar : U_bar.pressureOf (mixtureGamma R M_mol C_v) q = 10 := by
    rw [ReactiveEulerState.pressureOf_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def, mixtureGamma_def]
    simp only [Fin.sum_univ_two]
    norm_num [R, M_mol, C_v, q, U_bar]
  have hp_tilde : U_tilde.pressureOf (mixtureGamma R M_mol C_v) q = -10 := by
    rw [ReactiveEulerState.pressureOf_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def, mixtureGamma_def]
    simp only [Fin.sum_univ_two]
    norm_num [R, M_mol, C_v, q, U_tilde]
  have hθ_eq : (U_bar.pressureOf (mixtureGamma R M_mol C_v) q - 1) /
      (U_bar.pressureOf (mixtureGamma R M_mol C_v) q -
        U_tilde.pressureOf (mixtureGamma R M_mol C_v) q) = 9 / 20 := by
    rw [hp_bar, hp_tilde]; norm_num
  refine ⟨U_bar, U_tilde, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inAdmissibleSetOf_iff]
    refine ⟨by norm_num [U_bar], by rw [hp_bar]; norm_num, fun i ↦ ?_⟩
    fin_cases i <;> norm_num [U_bar]
  · rw [hp_bar]; norm_num
  · norm_num [U_tilde]
  · intro i; fin_cases i <;> norm_num [U_tilde]
  · rw [hp_tilde]; norm_num
  · dsimp only
    rw [hθ_eq]
    have hsp_new : ∀ i : Fin 2,
        0 < ((1 - (9 / 20 : ℝ)) • U_bar + (9 / 20 : ℝ) • U_tilde).species i :=
      fun i ↦ by fin_cases i <;> norm_num [U_bar, U_tilde]
    have hγ_new : 1 < mixtureGamma R M_mol C_v
        ((1 - (9 / 20 : ℝ)) • U_bar + (9 / 20 : ℝ) • U_tilde).species :=
      mixtureGamma_gt_one (by norm_num) (by norm_num)
        (fun i ↦ by fin_cases i <;> norm_num [M_mol])
        (fun i ↦ by fin_cases i <;> norm_num [C_v]) hsp_new
    have hie_new : ((1 - (9 / 20 : ℝ)) • U_bar + (9 / 20 : ℝ) • U_tilde).internalEnergy q =
        -(293 / 101) := by
      rw [ReactiveEulerState.internalEnergy_def, ReactiveEulerState.kineticEnergy_def]
      simp only [add_energy, add_momX, add_momY, add_rho, add_species,
        smul_energy, smul_momX, smul_momY, smul_rho, smul_species, Fin.sum_univ_two]
      norm_num [q, U_bar, U_tilde]
    have hp_new : ((1 - (9 / 20 : ℝ)) • U_bar + (9 / 20 : ℝ) • U_tilde).pressureOf
        (mixtureGamma R M_mol C_v) q < 0 := by
      rw [ReactiveEulerState.pressureOf_def, hie_new]
      nlinarith
    exact ⟨by norm_num, by norm_num, hp_new, fun hadm ↦ by linarith [hadm.pressure_pos]⟩

end Papers.arxiv_2211_05600
