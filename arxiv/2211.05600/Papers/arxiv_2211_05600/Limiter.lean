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

public import Papers.arxiv_2211_05600.EulerDG

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadrature Point Sets and Bound-Preserving Slope Limiter

Formalization of the rectangular cell quadrature point sets `S_{k_1}`, `S_{k_2}`, `S_{K_{ij}}` and
Section 3.4 of Zhu, Huang, and Yang (`arXiv:2211.05600v1`):
* Finite quadrature point sets `cellGaussPointSet`, `cellInterfacePointSet`, and
  `cellQuadratureNodeSet` on `[xL, xR] × [yB, yT]`, together with weight normalization
  `sum_gaussLegendre_weights_eq_one`,
* Concavity of the ideal-gas pressure (`pressure_convex_comb_ge`),
* The four-step Zhang–Shu bound-preserving slope limiter (`densityLimiterCoeff`,
  `limiterDensityStep`, `speciesLimiterCoeff`, `limiterSpeciesStep`, `pressureLimiterCoeff`,
  `limiterPressureStep`, and `boundPreservingLimiter`), proving both invariance of the admissible
  domain `G` and preservation of cell averages, and
* A concrete counterexample (`paperLimiter_step3_and_step4_boundary_counterexample`) witnessing the
  boundary failures of the paper's un-margined Step 3 and Step 4 formulas.

## Main declarations

* `Papers.arxiv_2211_05600.cellGaussPointSet`,
  `Papers.arxiv_2211_05600.cellInterfacePointSet`,
  `Papers.arxiv_2211_05600.cellQuadratureNodeSet`,
  `Papers.arxiv_2211_05600.sum_gaussLegendre_weights_eq_one`: finite quadrature point sets on
  `ℝ × ℝ` and Gauss–Legendre tensor weight normalization.
* `Papers.arxiv_2211_05600.pressure_convex_comb_ge`: concavity of ideal-gas pressure along convex
  combinations of positive-density states.
* `Papers.arxiv_2211_05600.boundPreservingLimiter`,
  `Papers.arxiv_2211_05600.boundPreservingLimiter_inAdmissibleSet`,
  `Papers.arxiv_2211_05600.boundPreservingLimiter_avg`: four-step bound-preserving slope limiter
  preserving `G` on any finite quadrature set `S` and preserving cell averages.
* `Papers.arxiv_2211_05600.paperLimiter_step3_and_step4_boundary_counterexample`: concrete
  two-species counterexample for the un-margined Step 3 and Step 4 formulas in the source paper.

## Source correspondence

* `paper.tex`:
  - `Eq. (3.5)` and Section 3.5 quadrature sets `S_{k_1}`, `S_{k_2}`, `S_{K_{ij}}` (lines 431,
    522, 529): `cellGaussPointSet`, `cellInterfacePointSet`, `cellQuadratureNodeSet`.
  - Section 3.4 four-step bound-preserving slope limiter (lines 486–510): `densityLimiterCoeff`,
    `limiterDensityStep`, `speciesLimiterCoeff`, `limiterSpeciesStep`, `pressureLimiterCoeff`,
    `limiterPressureStep`, `boundPreservingLimiter`.

## Formalization Notes

* In `paper.tex` (Section 3.4, lines 491, 501, 505–506), the printed
  Step 3 and Step 4 limiter formulas omit positivity safety margins and guard Step 4 by
  `U_tilde ∈ G` rather than `p(U_tilde) < ε_p`: Step 3 maps negative partial densities onto the
  boundary `c̃_i = 0 ∉ G`, Step 4 produces a negative coefficient when `U_tilde ∉ G` yet
  `p(U_tilde) > p(U_bar)`, and Step 4 maps negative pressure onto `p(U_new) = 0 ∉ G`. This is
  witnessed by `paperLimiter_step3_and_step4_boundary_counterexample`, while
  `boundPreservingLimiter` uses the repaired strict positivity margins and is applied over
  `S_{K_{ij}} = S_{k_2} ∪ S_{k_1}` in `CoupledScheme.lean` (see
  `step4_interface_only_counterexample`).
-/

public section

namespace Papers.arxiv_2211_05600

open scoped BigOperators Polynomial

/-! ### Finite Quadrature Point Sets on Rectangular Cells -/

/-- Finite set `S_{k_1} = p_i^x ⊗ p_j^y` of tensor-product Gauss–Legendre quadrature points on
`[xL, xR] × [yB, yT]`. -/
noncomputable def cellGaussPointSet (xL xR yB yT : ℝ) (M_gauss : ℕ) : Finset (ℝ × ℝ) :=
  let _ : DecidableEq ℝ := Classical.decEq _
  Finset.univ.image fun l : Fin (M_gauss + 1) × Fin (M_gauss + 1) ↦
    (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)

/-- Finite set `S_{k_2} = (p̂_i^x ⊗ p_j^y) ∪ (p_i^x ⊗ p̂_j^y)` of Gauss–Lobatto × Gauss–Legendre
interface quadrature points on `[xL, xR] × [yB, yT]`. -/
noncomputable def cellInterfacePointSet (xL xR yB yT : ℝ) (M_gauss M_lob : ℕ) :
    Finset (ℝ × ℝ) :=
  let _ : DecidableEq ℝ := Classical.decEq _
  (Finset.univ.image fun l : Fin (M_lob + 1) × Fin (M_gauss + 1) ↦
      (cellLobattoNodes xL xR M_lob l.1, cellGaussNodes yB yT M_gauss l.2)) ∪
    (Finset.univ.image fun l : Fin (M_gauss + 1) × Fin (M_lob + 1) ↦
      (cellGaussNodes xL xR M_gauss l.1, cellLobattoNodes yB yT M_lob l.2))

/-- Full finite quadrature test point set `S_{K_{ij}} = S_{k_2} ∪ S_{k_1}` on
`[xL, xR] × [yB, yT]`. -/
noncomputable def cellQuadratureNodeSet (xL xR yB yT : ℝ) (M_gauss M_lob : ℕ) :
    Finset (ℝ × ℝ) :=
  let _ : DecidableEq ℝ := Classical.decEq _
  cellInterfacePointSet xL xR yB yT M_gauss M_lob ∪
    cellGaussPointSet xL xR yB yT M_gauss

/-- Every tensor-product Gauss–Legendre node belongs to `cellGaussPointSet`. -/
theorem gaussPoint_mem_cellGaussPointSet (xL xR yB yT : ℝ) (M_gauss : ℕ)
    (β₁ β₂ : Fin (M_gauss + 1)) :
    (cellGaussNodes xL xR M_gauss β₁, cellGaussNodes yB yT M_gauss β₂) ∈
      cellGaussPointSet xL xR yB yT M_gauss := by
  classical
  exact Finset.mem_image.mpr ⟨(β₁, β₂), Finset.mem_univ _, rfl⟩

theorem mem_cellGaussPointSet_iff (xL xR yB yT : ℝ) (M_gauss : ℕ) (p : ℝ × ℝ) :
    p ∈ cellGaussPointSet xL xR yB yT M_gauss ↔
      ∃ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
        (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) = p := by
  classical
  simp [cellGaussPointSet]

theorem mem_cellInterfacePointSet_iff (xL xR yB yT : ℝ) (M_gauss M_lob : ℕ) (p : ℝ × ℝ) :
    p ∈ cellInterfacePointSet xL xR yB yT M_gauss M_lob ↔
      (∃ l : Fin (M_lob + 1) × Fin (M_gauss + 1),
        (cellLobattoNodes xL xR M_lob l.1, cellGaussNodes yB yT M_gauss l.2) = p) ∨
      (∃ l : Fin (M_gauss + 1) × Fin (M_lob + 1),
        (cellGaussNodes xL xR M_gauss l.1, cellLobattoNodes yB yT M_lob l.2) = p) := by
  classical
  simp [cellInterfacePointSet]

/-- `cellGaussPointSet` is nonempty. -/
theorem cellGaussPointSet_nonempty (xL xR yB yT : ℝ) (M_gauss : ℕ) :
    (cellGaussPointSet xL xR yB yT M_gauss).Nonempty :=
  ⟨_, gaussPoint_mem_cellGaussPointSet xL xR yB yT M_gauss 0 0⟩

/-- `cellInterfacePointSet` is nonempty. -/
theorem cellInterfacePointSet_nonempty (xL xR yB yT : ℝ) (M_gauss M_lob : ℕ) :
    (cellInterfacePointSet xL xR yB yT M_gauss M_lob).Nonempty := by
  classical
  exact Finset.Nonempty.mono Finset.subset_union_left (Finset.univ_nonempty.image _)

/-- `cellQuadratureNodeSet` is nonempty. -/
theorem cellQuadratureNodeSet_nonempty (xL xR yB yT : ℝ) (M_gauss M_lob : ℕ) :
    (cellQuadratureNodeSet xL xR yB yT M_gauss M_lob).Nonempty := by
  classical
  exact (cellInterfacePointSet_nonempty xL xR yB yT M_gauss M_lob).mono Finset.subset_union_left

/-- The Gauss point set `S_{k_1}` is a subset of `S_{K_{ij}}`. -/
theorem cellGaussPointSet_subset_cellQuadratureNodeSet (xL xR yB yT : ℝ)
    (M_gauss M_lob : ℕ) :
    cellGaussPointSet xL xR yB yT M_gauss ⊆
      cellQuadratureNodeSet xL xR yB yT M_gauss M_lob := by
  classical
  exact Finset.subset_union_right

/-- The interface point set `S_{k_2}` is a subset of `S_{K_{ij}}`. -/
theorem cellInterfacePointSet_subset_cellQuadratureNodeSet (xL xR yB yT : ℝ)
    (M_gauss M_lob : ℕ) :
    cellInterfacePointSet xL xR yB yT M_gauss M_lob ⊆
      cellQuadratureNodeSet xL xR yB yT M_gauss M_lob := by
  classical
  exact Finset.subset_union_left

/-- Membership in the finite set `cellQuadratureNodeSet` coincides with membership in the set
`cellQuadratureNodes`. -/
theorem mem_cellQuadratureNodeSet_iff (xL xR yB yT : ℝ) (M_gauss M_lob : ℕ) (p : ℝ × ℝ) :
    p ∈ cellQuadratureNodeSet xL xR yB yT M_gauss M_lob ↔
      p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob := by
  classical
  simp only [cellQuadratureNodeSet, cellInterfacePointSet, cellGaussPointSet,
    mem_cellQuadratureNodes_iff, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ((⟨r, β, h⟩ | ⟨β, r, h⟩) | ⟨β₁, β₂, h⟩)
    · exact Or.inr (Or.inl ⟨r, β, h.symm⟩)
    · exact Or.inl ⟨β, r, h.symm⟩
    · exact Or.inr (Or.inr ⟨β₁, β₂, h.symm⟩)
  · rintro (⟨β, r, h⟩ | ⟨r, β, h⟩ | ⟨β₁, β₂, h⟩)
    · exact Or.inl (Or.inr ⟨β, r, h.symm⟩)
    · exact Or.inl (Or.inl ⟨r, β, h.symm⟩)
    · exact Or.inr ⟨β₁, β₂, h.symm⟩

/-- The tensor-product Gauss–Legendre quadrature weights on `[0, 1]^2` sum to `1`. -/
theorem sum_gaussLegendre_weights_eq_one (M_gauss : ℕ) :
    ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      (Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2 = 1 := by
  have h1d : ∑ i : Fin (M_gauss + 1), (Quadrature.gaussLegendreUnitRule M_gauss).weights i = 1 := by
    have hexact := Quadrature.isExactOfDegree_gaussLegendreUnitRule M_gauss (1 : ℝ[X]) (by simp)
    simpa [Quadrature.UnitRule.eval_apply, smul_eq_mul] using hexact
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, h1d, mul_one]

/-! ### Concavity of Ideal-Gas Pressure -/

/-- Concavity of the ideal-gas pressure `p(U)` along convex combinations of positive-density
states (`1 < γ`). -/
theorem pressure_convex_comb_ge {M : ℕ} {γ t : ℝ} (hγ : 1 < γ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {q : Fin M → ℝ} {U₁ U₂ : ReactiveEulerState M}
    (hρ₁ : 0 < U₁.rho) (hρ₂ : 0 < U₂.rho) :
    (1 - t) * U₁.pressure γ q + t * U₂.pressure γ q ≤
      ((1 - t) • U₁ + t • U₂).pressure γ q := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  · rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · simp
    · have hs : 0 < 1 - t := sub_pos.mpr ht1'
      have hρ1s : 0 < ((1 - t) • U₁).rho := mul_pos hs hρ₁
      have hρ2t : 0 < (t • U₂).rho := mul_pos ht0' hρ₂
      have hρsum : 0 < ((1 - t) • U₁).rho + (t • U₂).rho := add_pos hρ1s hρ2t
      have hkin : ((1 - t) • U₁ + t • U₂).kineticEnergy ≤
          ((1 - t) • U₁).kineticEnergy + (t • U₂).kineticEnergy := by
        rw [ReactiveEulerState.kineticEnergy_def, ReactiveEulerState.kineticEnergy_def,
          ReactiveEulerState.kineticEnergy_def]
        simp only [add_momX, add_momY, add_rho]
        rw [← sub_nonneg]
        have hId : (((1 - t) • U₁).momX ^ 2 + ((1 - t) • U₁).momY ^ 2) /
              (2 * ((1 - t) • U₁).rho) +
            ((t • U₂).momX ^ 2 + (t • U₂).momY ^ 2) / (2 * (t • U₂).rho) -
            ((((1 - t) • U₁).momX + (t • U₂).momX) ^ 2 +
              (((1 - t) • U₁).momY + (t • U₂).momY) ^ 2) /
              (2 * (((1 - t) • U₁).rho + (t • U₂).rho)) =
            ((((1 - t) • U₁).momX * (t • U₂).rho - (t • U₂).momX * ((1 - t) • U₁).rho) ^ 2 +
             (((1 - t) • U₁).momY * (t • U₂).rho - (t • U₂).momY * ((1 - t) • U₁).rho) ^ 2) /
              (2 * ((1 - t) • U₁).rho * (t • U₂).rho *
                (((1 - t) • U₁).rho + (t • U₂).rho)) := by
          field_simp [hρ1s.ne', hρ2t.ne', hρsum.ne']
          ring
        rw [hId]
        positivity
      have hp_scale : ∀ (a : ℝ) (U : ReactiveEulerState M), U.rho ≠ 0 →
          (a • U).pressure γ q = a * U.pressure γ q := by
        intro a U hρ
        rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
          ReactiveEulerState.kineticEnergy_def, ReactiveEulerState.pressure_def,
          ReactiveEulerState.internalEnergy_def, ReactiveEulerState.kineticEnergy_def]
        simp only [smul_energy, smul_momX, smul_momY, smul_rho, smul_species]
        have hsum : ∑ i : Fin M, a * U.species i * q i = a * ∑ i : Fin M, U.species i * q i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum]
        field_simp [hρ]
      have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
      have hadd_p : ((1 - t) • U₁).pressure γ q + (t • U₂).pressure γ q ≤
          ((1 - t) • U₁ + t • U₂).pressure γ q := by
        rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
          ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
          ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def]
        simp only [add_energy, add_species, add_mul, Finset.sum_add_distrib]
        nlinarith
      rw [hp_scale (1 - t) U₁ hρ₁.ne', hp_scale t U₂ hρ₂.ne'] at hadd_p
      exact hadd_p

/-! ### Four-Step Zhang–Shu Bound-Preserving Slope Limiter -/

/-- Step 2 density limiter coefficient `θ₁ ∈ (0, 1]` on a finite point set `S`. -/
noncomputable def densityLimiterCoeff {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U : P → ReactiveEulerState M) : ℝ :=
  let ρ_min := S.inf' hS (fun x ↦ (U x).rho)
  if ρ_min < ε then (U_bar.rho - ε) / (U_bar.rho - ρ_min) else 1

theorem densityLimiterCoeff_def {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U : P → ReactiveEulerState M) :
    densityLimiterCoeff U_bar ε S hS U =
      let ρ_min := S.inf' hS (fun x ↦ (U x).rho)
      if ρ_min < ε then (U_bar.rho - ε) / (U_bar.rho - ρ_min) else 1 := by
  rfl

/-- Step 2 density-limited state `U_hat(x)` modifying only total density `ρ` and species partial
densities `c_i`, while leaving momentum `(m, n)` and total energy `E` unchanged. -/
noncomputable def limiterDensityStep {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U : P → ReactiveEulerState M) (x : P) : ReactiveEulerState M :=
  let θ := densityLimiterCoeff U_bar ε S hS U
  { rho := U_bar.rho + θ * ((U x).rho - U_bar.rho)
    momX := (U x).momX
    momY := (U x).momY
    energy := (U x).energy
    species := fun i ↦ U_bar.species i + θ * ((U x).species i - U_bar.species i)
    sum_species := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        U_bar.sum_species, (U x).sum_species] }

@[simp] theorem limiterDensityStep_rho {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U : P → ReactiveEulerState M) (x : P) :
    (limiterDensityStep U_bar ε S hS U x).rho =
      U_bar.rho + densityLimiterCoeff U_bar ε S hS U * ((U x).rho - U_bar.rho) := by rfl

@[simp] theorem limiterDensityStep_momX {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U : P → ReactiveEulerState M) (x : P) :
    (limiterDensityStep U_bar ε S hS U x).momX = (U x).momX := by rfl

@[simp] theorem limiterDensityStep_momY {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U : P → ReactiveEulerState M) (x : P) :
    (limiterDensityStep U_bar ε S hS U x).momY = (U x).momY := by rfl

@[simp] theorem limiterDensityStep_energy {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U : P → ReactiveEulerState M) (x : P) :
    (limiterDensityStep U_bar ε S hS U x).energy = (U x).energy := by rfl

@[simp] theorem limiterDensityStep_species {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U : P → ReactiveEulerState M) (x : P)
    (i : Fin M) :
    (limiterDensityStep U_bar ε S hS U x).species i =
      U_bar.species i +
        densityLimiterCoeff U_bar ε S hS U * ((U x).species i - U_bar.species i) := by rfl

/-- The Step 2 density limiter coefficient lies in `(0, 1]` whenever `ε < U_bar.rho`. -/
theorem densityLimiterCoeff_mem_Ioc {M : ℕ} {U_bar : ReactiveEulerState M} {ε : ℝ}
    (hε : ε < U_bar.rho) {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U : P → ReactiveEulerState M) :
    0 < densityLimiterCoeff U_bar ε S hS U ∧ densityLimiterCoeff U_bar ε S hS U ≤ 1 := by
  dsimp only [densityLimiterCoeff]
  set ρ_min := S.inf' hS (fun x ↦ (U x).rho)
  split_ifs with hlt
  · have hden : 0 < U_bar.rho - ρ_min := by linarith
    refine ⟨div_pos (by linarith) hden, ?_⟩
    rw [div_le_one hden]
    linarith
  · exact ⟨zero_lt_one, le_rfl⟩

/-- Step 2 guarantees `ρ̂(x) ≥ ε` at every point `x ∈ S`. -/
theorem limiterDensityStep_rho_ge {M : ℕ} {U_bar : ReactiveEulerState M} {ε : ℝ}
    (hε : ε < U_bar.rho) {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U : P → ReactiveEulerState M) {x : P} (hx : x ∈ S) :
    ε ≤ (limiterDensityStep U_bar ε S hS U x).rho := by
  have hmin : S.inf' hS (fun y ↦ (U y).rho) ≤ (U x).rho := Finset.inf'_le _ hx
  dsimp only [limiterDensityStep, densityLimiterCoeff]
  set ρ_min := S.inf' hS (fun y ↦ (U y).rho)
  split_ifs with hlt
  · have hden : 0 < U_bar.rho - ρ_min := by linarith
    have hmul : (U_bar.rho - ε) / (U_bar.rho - ρ_min) * (ρ_min - U_bar.rho) ≤
        (U_bar.rho - ε) / (U_bar.rho - ρ_min) * ((U x).rho - U_bar.rho) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_pos (by linarith) hden).le
    have hid : U_bar.rho + (U_bar.rho - ε) / (U_bar.rho - ρ_min) * (ρ_min - U_bar.rho) = ε := by
      field_simp [hden.ne']
      ring
    linarith
  · linarith

/-- Step 2 preserves the quadrature cell average `U_bar`. -/
theorem limiterDensityStep_avg {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U : P → ReactiveEulerState M)
    {N : ℕ} (w : Fin N → ℝ) (pts : Fin N → P) (hw : ∑ m, w m = 1)
    (havg : ∑ m, w m • U (pts m) = U_bar) :
    ∑ m, w m • limiterDensityStep U_bar ε S hS U (pts m) = U_bar := by
  have hrho_avg : ∑ m, w m * (U (pts m)).rho = U_bar.rho := by
    simpa [sum_rho] using congrArg ReactiveEulerState.rho havg
  have hmomX_avg : ∑ m, w m * (U (pts m)).momX = U_bar.momX := by
    simpa [sum_momX] using congrArg ReactiveEulerState.momX havg
  have hmomY_avg : ∑ m, w m * (U (pts m)).momY = U_bar.momY := by
    simpa [sum_momY] using congrArg ReactiveEulerState.momY havg
  have henergy_avg : ∑ m, w m * (U (pts m)).energy = U_bar.energy := by
    simpa [sum_energy] using congrArg ReactiveEulerState.energy havg
  have hspec_avg : ∀ i, ∑ m, w m * (U (pts m)).species i = U_bar.species i := fun i ↦ by
    simpa [sum_species_eval] using congrFun (congrArg ReactiveEulerState.species havg) i
  set θ := densityLimiterCoeff U_bar ε S hS U
  ext i
  · simp only [sum_rho, smul_rho, limiterDensityStep_rho]
    have hexp : ∀ m, w m * (U_bar.rho + θ * ((U (pts m)).rho - U_bar.rho)) =
        (1 - θ) * U_bar.rho * w m + θ * (w m * (U (pts m)).rho) := fun m ↦ by ring
    rw [Finset.sum_congr rfl fun m _ ↦ hexp m, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hw, hrho_avg]
    ring
  · simpa [sum_momX] using hmomX_avg
  · simpa [sum_momY] using hmomY_avg
  · simpa [sum_energy] using henergy_avg
  · simp only [sum_species_eval, smul_species, limiterDensityStep_species]
    have hexp : ∀ m, w m * (U_bar.species i + θ * ((U (pts m)).species i - U_bar.species i)) =
        (1 - θ) * U_bar.species i * w m + θ * (w m * (U (pts m)).species i) := fun m ↦ by ring
    rw [Finset.sum_congr rfl fun m _ ↦ hexp m, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hw, hspec_avg i]
    ring

/-- Step 3 species positivity limiter coefficient `θ₂ ∈ [0, 1)` on a finite point set `S`. -/
noncomputable def speciesLimiterCoeff {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U_hat : P → ReactiveEulerState M) : ℝ :=
  if hM : 0 < M ∧ U_bar.rho ≠ 0 then
    have : Nonempty (Fin M) := ⟨⟨0, hM.1⟩⟩
    S.sup' hS fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin M ↦
      let δ := (1 / 2 : ℝ) * ((U_bar.species i / U_bar.rho) * ε)
      let target := (U_bar.species i / U_bar.rho) * (U_hat x).rho
      if (U_hat x).species i < δ then
        (δ - (U_hat x).species i) / (target - (U_hat x).species i)
      else 0
  else 0

theorem speciesLimiterCoeff_def {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U_hat : P → ReactiveEulerState M) :
    speciesLimiterCoeff U_bar ε S hS U_hat =
      if hM : 0 < M ∧ U_bar.rho ≠ 0 then
        have : Nonempty (Fin M) := ⟨⟨0, hM.1⟩⟩
        S.sup' hS fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin M ↦
          let δ := (1 / 2 : ℝ) * ((U_bar.species i / U_bar.rho) * ε)
          let target := (U_bar.species i / U_bar.rho) * (U_hat x).rho
          if (U_hat x).species i < δ then
            (δ - (U_hat x).species i) / (target - (U_hat x).species i)
          else 0
      else 0 := by
  rfl

/-- Step 3 species-limited state `U_tilde(x)` keeping `(ρ̂, m, n, E)` unchanged and blending
`c_i` toward `(c̄_i / ρ̄) ρ̂`. -/
noncomputable def limiterSpeciesStep {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U_hat : P → ReactiveEulerState M) (x : P) : ReactiveEulerState M :=
  let θ := speciesLimiterCoeff U_bar ε S hS U_hat
  { rho := (U_hat x).rho
    momX := (U_hat x).momX
    momY := (U_hat x).momY
    energy := (U_hat x).energy
    species := fun i ↦ (U_hat x).species i +
      θ * ((U_bar.species i / U_bar.rho) * (U_hat x).rho - (U_hat x).species i)
    sum_species := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.sum_div, ← Finset.sum_mul, U_bar.sum_species, (U_hat x).sum_species]
      by_cases hρ : U_bar.rho = 0
      · have hθ0 : speciesLimiterCoeff U_bar ε S hS U_hat = 0 := by
          simp [speciesLimiterCoeff, hρ]
        dsimp only [θ]
        rw [hθ0]
        ring
      · rw [div_self hρ]
        ring }

@[simp] theorem limiterSpeciesStep_rho {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U_hat : P → ReactiveEulerState M) (x : P) :
    (limiterSpeciesStep U_bar ε S hS U_hat x).rho = (U_hat x).rho := by rfl

@[simp] theorem limiterSpeciesStep_momX {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U_hat : P → ReactiveEulerState M) (x : P) :
    (limiterSpeciesStep U_bar ε S hS U_hat x).momX = (U_hat x).momX := by rfl

@[simp] theorem limiterSpeciesStep_momY {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U_hat : P → ReactiveEulerState M) (x : P) :
    (limiterSpeciesStep U_bar ε S hS U_hat x).momY = (U_hat x).momY := by rfl

@[simp] theorem limiterSpeciesStep_energy {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U_hat : P → ReactiveEulerState M) (x : P) :
    (limiterSpeciesStep U_bar ε S hS U_hat x).energy = (U_hat x).energy := by rfl

@[simp] theorem limiterSpeciesStep_species {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U_hat : P → ReactiveEulerState M) (x : P)
    (i : Fin M) :
    (limiterSpeciesStep U_bar ε S hS U_hat x).species i =
      (U_hat x).species i + speciesLimiterCoeff U_bar ε S hS U_hat *
        ((U_bar.species i / U_bar.rho) * (U_hat x).rho - (U_hat x).species i) := by rfl

/-- The Step 3 species limiter coefficient lies in `[0, 1)`. -/
theorem speciesLimiterCoeff_mem_Ico {M : ℕ} {U_bar : ReactiveEulerState M} {ε : ℝ}
    (hε0 : 0 < ε) (hρ_bar : 0 < U_bar.rho) (hc_bar : ∀ i, 0 < U_bar.species i)
    {P : Type*} (S : Finset P) (hS : S.Nonempty)
    {U_hat : P → ReactiveEulerState M} (hρ_hat : ∀ x ∈ S, ε ≤ (U_hat x).rho) :
    0 ≤ speciesLimiterCoeff U_bar ε S hS U_hat ∧ speciesLimiterCoeff U_bar ε S hS U_hat < 1 := by
  dsimp only [speciesLimiterCoeff]
  split_ifs with hM
  · have : Nonempty (Fin M) := ⟨⟨0, hM.1⟩⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨x₀, hx₀⟩ := hS
      obtain ⟨i₀⟩ := ‹Nonempty (Fin M)›
      refine le_trans ?_ (Finset.le_sup' _ hx₀)
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i₀))
      split_ifs with hlt
      · set δ := (1 / 2 : ℝ) * ((U_bar.species i₀ / U_bar.rho) * ε)
        set target := (U_bar.species i₀ / U_bar.rho) * (U_hat x₀).rho
        have hδ_lt_t : δ < target := by
          have hr : 0 < U_bar.species i₀ / U_bar.rho := div_pos (hc_bar i₀) hρ_bar
          have h1 : (1 / 2 : ℝ) * ε < (U_hat x₀).rho := by linarith [hρ_hat x₀ hx₀]
          calc δ = (U_bar.species i₀ / U_bar.rho) * ((1 / 2 : ℝ) * ε) := by ring
            _ < (U_bar.species i₀ / U_bar.rho) * (U_hat x₀).rho := mul_lt_mul_of_pos_left h1 hr
            _ = target := rfl
        exact div_nonneg (by linarith) (by linarith)
      · exact le_rfl
    · rw [Finset.sup'_lt_iff]
      intro x hx
      rw [Finset.sup'_lt_iff]
      intro i _
      split_ifs with hlt
      · set δ := (1 / 2 : ℝ) * ((U_bar.species i / U_bar.rho) * ε)
        set target := (U_bar.species i / U_bar.rho) * (U_hat x).rho
        have hδ_lt_t : δ < target := by
          have hr : 0 < U_bar.species i / U_bar.rho := div_pos (hc_bar i) hρ_bar
          have h1 : (1 / 2 : ℝ) * ε < (U_hat x).rho := by linarith [hρ_hat x hx]
          calc δ = (U_bar.species i / U_bar.rho) * ((1 / 2 : ℝ) * ε) := by ring
            _ < (U_bar.species i / U_bar.rho) * (U_hat x).rho := mul_lt_mul_of_pos_left h1 hr
            _ = target := rfl
        rw [div_lt_one (by linarith)]
        linarith
      · exact zero_lt_one
  · exact ⟨le_rfl, zero_lt_one⟩

/-- Step 3 guarantees strict positivity of every species partial density at every `x ∈ S`. -/
theorem limiterSpeciesStep_species_pos {M : ℕ} {U_bar : ReactiveEulerState M} {ε : ℝ}
    (hε0 : 0 < ε) (hρ_bar : 0 < U_bar.rho) (hc_bar : ∀ i, 0 < U_bar.species i)
    {P : Type*} (S : Finset P) (hS : S.Nonempty)
    {U_hat : P → ReactiveEulerState M} (hρ_hat : ∀ x ∈ S, ε ≤ (U_hat x).rho)
    {x : P} (hx : x ∈ S) (i : Fin M) :
    0 < (limiterSpeciesStep U_bar ε S hS U_hat x).species i := by
  have hM : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hcond : 0 < M ∧ U_bar.rho ≠ 0 := ⟨hM, hρ_bar.ne'⟩
  have : Nonempty (Fin M) := ⟨i⟩
  set δ := (1 / 2 : ℝ) * ((U_bar.species i / U_bar.rho) * ε)
  set target := (U_bar.species i / U_bar.rho) * (U_hat x).rho
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (mul_pos (div_pos (hc_bar i) hρ_bar) hε0)
  have hδ_lt_t : δ < target := by
    have hr : 0 < U_bar.species i / U_bar.rho := div_pos (hc_bar i) hρ_bar
    have h1 : (1 / 2 : ℝ) * ε < (U_hat x).rho := by linarith [hρ_hat x hx]
    calc δ = (U_bar.species i / U_bar.rho) * ((1 / 2 : ℝ) * ε) := by ring
      _ < (U_bar.species i / U_bar.rho) * (U_hat x).rho := mul_lt_mul_of_pos_left h1 hr
      _ = target := rfl
  have hθ := speciesLimiterCoeff_mem_Ico hε0 hρ_bar hc_bar S hS hρ_hat
  rw [limiterSpeciesStep_species]
  by_cases hlt : (U_hat x).species i < δ
  · have hθ_ge : (δ - (U_hat x).species i) / (target - (U_hat x).species i) ≤
        speciesLimiterCoeff U_bar ε S hS U_hat := by
      have h1 : (if (U_hat x).species i < δ then
          (δ - (U_hat x).species i) / (target - (U_hat x).species i) else 0) ≤
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin M ↦
            let δj := (1 / 2 : ℝ) * ((U_bar.species j / U_bar.rho) * ε)
            let tj := (U_bar.species j / U_bar.rho) * (U_hat x).rho
            if (U_hat x).species j < δj then (δj - (U_hat x).species j) / (tj - (U_hat x).species j)
            else 0 :=
        Finset.le_sup' (f := fun j : Fin M ↦
          let δj := (1 / 2 : ℝ) * ((U_bar.species j / U_bar.rho) * ε)
          let tj := (U_bar.species j / U_bar.rho) * (U_hat x).rho
          if (U_hat x).species j < δj then (δj - (U_hat x).species j) / (tj - (U_hat x).species j)
          else 0) (Finset.mem_univ i)
      simp only [hlt, ↓reduceIte] at h1
      have h2 := Finset.le_sup' (f := fun y ↦ Finset.univ.sup' Finset.univ_nonempty fun j : Fin M ↦
        let δj := (1 / 2 : ℝ) * ((U_bar.species j / U_bar.rho) * ε)
        let tj := (U_bar.species j / U_bar.rho) * (U_hat y).rho
        if (U_hat y).species j < δj then (δj - (U_hat y).species j) / (tj - (U_hat y).species j)
        else 0) hx
      have hdef : speciesLimiterCoeff U_bar ε S hS U_hat =
          S.sup' hS fun y ↦ Finset.univ.sup' Finset.univ_nonempty fun j : Fin M ↦
            let δj := (1 / 2 : ℝ) * ((U_bar.species j / U_bar.rho) * ε)
            let tj := (U_bar.species j / U_bar.rho) * (U_hat y).rho
            if (U_hat y).species j < δj then (δj - (U_hat y).species j) / (tj - (U_hat y).species j)
            else 0 := by
        simp [speciesLimiterCoeff, hcond]
      rw [hdef]
      exact h1.trans h2
    have hden : 0 < target - (U_hat x).species i := by linarith
    have hmul := mul_le_mul_of_nonneg_right hθ_ge hden.le
    have hid : (δ - (U_hat x).species i) / (target - (U_hat x).species i) *
        (target - (U_hat x).species i) = δ - (U_hat x).species i :=
      div_mul_cancel₀ _ hden.ne'
    linarith
  · have hge : δ ≤ (U_hat x).species i := le_of_not_gt hlt
    have hexpr : (U_hat x).species i +
        speciesLimiterCoeff U_bar ε S hS U_hat * (target - (U_hat x).species i) =
        (1 - speciesLimiterCoeff U_bar ε S hS U_hat) * (U_hat x).species i +
          speciesLimiterCoeff U_bar ε S hS U_hat * target := by ring
    rw [hexpr]
    have h1 : 0 < (1 - speciesLimiterCoeff U_bar ε S hS U_hat) * (U_hat x).species i :=
      mul_pos (sub_pos.mpr hθ.2) (lt_of_lt_of_le hδ_pos hge)
    have h2 : 0 ≤ speciesLimiterCoeff U_bar ε S hS U_hat * target :=
      mul_nonneg hθ.1 (le_trans hδ_pos.le hδ_lt_t.le)
    linarith

/-- Step 3 preserves the quadrature cell average `U_bar`. -/
theorem limiterSpeciesStep_avg {M : ℕ} (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U_hat : P → ReactiveEulerState M)
    {N : ℕ} (w : Fin N → ℝ) (pts : Fin N → P)
    (havg : ∑ m, w m • U_hat (pts m) = U_bar) :
    ∑ m, w m • limiterSpeciesStep U_bar ε S hS U_hat (pts m) = U_bar := by
  have hrho_avg : ∑ m, w m * (U_hat (pts m)).rho = U_bar.rho := by
    simpa [sum_rho] using congrArg ReactiveEulerState.rho havg
  have hmomX_avg : ∑ m, w m * (U_hat (pts m)).momX = U_bar.momX := by
    simpa [sum_momX] using congrArg ReactiveEulerState.momX havg
  have hmomY_avg : ∑ m, w m * (U_hat (pts m)).momY = U_bar.momY := by
    simpa [sum_momY] using congrArg ReactiveEulerState.momY havg
  have henergy_avg : ∑ m, w m * (U_hat (pts m)).energy = U_bar.energy := by
    simpa [sum_energy] using congrArg ReactiveEulerState.energy havg
  have hspec_avg : ∀ i, ∑ m, w m * (U_hat (pts m)).species i = U_bar.species i := fun i ↦ by
    simpa [sum_species_eval] using congrFun (congrArg ReactiveEulerState.species havg) i
  ext i
  · simpa [sum_rho] using hrho_avg
  · simpa [sum_momX] using hmomX_avg
  · simpa [sum_momY] using hmomY_avg
  · simpa [sum_energy] using henergy_avg
  · set θ := speciesLimiterCoeff U_bar ε S hS U_hat
    simp only [sum_species_eval, smul_species, limiterSpeciesStep_species]
    have hexp : ∀ m, w m * ((U_hat (pts m)).species i +
        θ * ((U_bar.species i / U_bar.rho) * (U_hat (pts m)).rho - (U_hat (pts m)).species i)) =
        w m * (U_hat (pts m)).species i +
          (θ * (U_bar.species i / U_bar.rho)) * (w m * (U_hat (pts m)).rho) -
          θ * (w m * (U_hat (pts m)).species i) := fun m ↦ by ring
    rw [Finset.sum_congr rfl fun m _ ↦ hexp m, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hspec_avg i, hrho_avg]
    by_cases hρ : U_bar.rho = 0
    · have hθ0 : θ = 0 := by simp [θ, speciesLimiterCoeff, hρ]
      rw [hθ0]
      ring
    · field_simp [hρ]
      ring

/-- Step 4 pressure limiter coefficient `θ₃ ∈ (0, 1]` on a finite point set `S`. -/
noncomputable def pressureLimiterCoeff {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U_tilde : P → ReactiveEulerState M) : ℝ :=
  S.inf' hS fun x ↦
    if (U_tilde x).pressure γ q < ε then
      (U_bar.pressure γ q - ε) / (U_bar.pressure γ q - (U_tilde x).pressure γ q)
    else 1

theorem pressureLimiterCoeff_def {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U_tilde : P → ReactiveEulerState M) :
    pressureLimiterCoeff γ q U_bar ε S hS U_tilde =
      S.inf' hS fun x ↦
        if (U_tilde x).pressure γ q < ε then
          (U_bar.pressure γ q - ε) / (U_bar.pressure γ q - (U_tilde x).pressure γ q)
        else 1 := by rfl

/-- Step 4 pressure-limited state `U_new(x) = U_bar + θ₃ (U_tilde(x) - U_bar)`. -/
noncomputable def limiterPressureStep {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U_tilde : P → ReactiveEulerState M) (x : P) : ReactiveEulerState M :=
  U_bar + pressureLimiterCoeff γ q U_bar ε S hS U_tilde • (U_tilde x - U_bar)

theorem limiterPressureStep_def {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U_tilde : P → ReactiveEulerState M) (x : P) :
    limiterPressureStep γ q U_bar ε S hS U_tilde x =
      U_bar + pressureLimiterCoeff γ q U_bar ε S hS U_tilde • (U_tilde x - U_bar) := by rfl

/-- The Step 4 pressure limiter coefficient lies in `(0, 1]` whenever `ε < U_bar.pressure γ q`. -/
theorem pressureLimiterCoeff_mem_Ioc {M : ℕ} {γ : ℝ} {q : Fin M → ℝ}
    {U_bar : ReactiveEulerState M} {ε : ℝ} (hε : ε < U_bar.pressure γ q)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U_tilde : P → ReactiveEulerState M) :
    0 < pressureLimiterCoeff γ q U_bar ε S hS U_tilde ∧
      pressureLimiterCoeff γ q U_bar ε S hS U_tilde ≤ 1 := by
  dsimp only [pressureLimiterCoeff]
  refine ⟨?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro x _
    split_ifs with hlt
    · exact div_pos (by linarith) (by linarith)
    · exact zero_lt_one
  · obtain ⟨x₀, hx₀⟩ := hS
    refine (Finset.inf'_le _ hx₀).trans ?_
    split_ifs with hlt
    · rw [div_le_one (by linarith)]
      linarith
    · exact le_rfl

/-- Step 4 enforces membership in the invariant domain `G` at every `x ∈ S`. -/
theorem limiterPressureStep_inAdmissibleSet {M : ℕ} {γ : ℝ} (hγ : 1 < γ) {q : Fin M → ℝ}
    {U_bar : ReactiveEulerState M} (hbar : InAdmissibleSet γ q U_bar)
    {ε : ℝ} (hε0 : 0 < ε) (hε_p : ε < U_bar.pressure γ q)
    {P : Type*} (S : Finset P) (hS : S.Nonempty)
    {U_tilde : P → ReactiveEulerState M}
    (hρ_t : ∀ x ∈ S, 0 < (U_tilde x).rho)
    (hc_t : ∀ x ∈ S, ∀ i, 0 < (U_tilde x).species i)
    {x : P} (hx : x ∈ S) :
    InAdmissibleSet γ q (limiterPressureStep γ q U_bar ε S hS U_tilde x) := by
  set θ := pressureLimiterCoeff γ q U_bar ε S hS U_tilde
  have hθ := pressureLimiterCoeff_mem_Ioc hε_p S hS U_tilde
  have hconv_eq : limiterPressureStep γ q U_bar ε S hS U_tilde x =
      (1 - θ) • U_bar + θ • U_tilde x := by
    ext <;> simp [limiterPressureStep, θ] <;> ring
  rw [hconv_eq]
  have hp_conc := pressure_convex_comb_ge hγ hθ.1.le hθ.2 (q := q) hbar.rho_pos (hρ_t x hx)
  have hp_ge : ε ≤ (1 - θ) * U_bar.pressure γ q + θ * (U_tilde x).pressure γ q := by
    have hθ_le : θ ≤ if (U_tilde x).pressure γ q < ε then
        (U_bar.pressure γ q - ε) / (U_bar.pressure γ q - (U_tilde x).pressure γ q) else 1 :=
      Finset.inf'_le _ hx
    split_ifs at hθ_le with hlt
    · have hden : 0 < U_bar.pressure γ q - (U_tilde x).pressure γ q := by linarith
      have hmul : θ * (U_bar.pressure γ q - (U_tilde x).pressure γ q) ≤
          (U_bar.pressure γ q - ε) / (U_bar.pressure γ q - (U_tilde x).pressure γ q) *
            (U_bar.pressure γ q - (U_tilde x).pressure γ q) :=
        mul_le_mul_of_nonneg_right hθ_le hden.le
      rw [div_mul_cancel₀ _ hden.ne'] at hmul
      linarith
    · push Not at hlt
      nlinarith [hθ.1, hθ.2]
  rw [inAdmissibleSet_iff]
  refine ⟨?_, lt_of_lt_of_le hε0 (hp_ge.trans hp_conc), fun i ↦ ?_⟩
  · simp only [add_rho, smul_rho]
    nlinarith [hbar.rho_pos, hρ_t x hx, hθ.1, hθ.2]
  · simp only [add_species, smul_species]
    nlinarith [hbar.species_pos i, hc_t x hx i, hθ.1, hθ.2]

/-- Step 4 preserves the quadrature cell average `U_bar`. -/
theorem limiterPressureStep_avg {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U_tilde : P → ReactiveEulerState M)
    {N : ℕ} (w : Fin N → ℝ) (pts : Fin N → P) (hw : ∑ m, w m = 1)
    (havg : ∑ m, w m • U_tilde (pts m) = U_bar) :
    ∑ m, w m • limiterPressureStep γ q U_bar ε S hS U_tilde (pts m) = U_bar := by
  let θ := pressureLimiterCoeff γ q U_bar ε S hS U_tilde
  have hlin : ∀ m, w m • limiterPressureStep γ q U_bar ε S hS U_tilde (pts m) =
      (w m * (1 - θ)) • U_bar + (w m * θ) • U_tilde (pts m) := by
    intro m
    ext <;> simp [limiterPressureStep, θ] <;> ring
  calc ∑ m, w m • limiterPressureStep γ q U_bar ε S hS U_tilde (pts m)
      = (∑ m, w m) • ((1 - θ) • U_bar) + θ • (∑ m, w m • U_tilde (pts m)) := by
        simp_rw [hlin, Finset.sum_add_distrib]
        congr 1
        · simp_rw [mul_smul, ← Finset.sum_smul]
        · simp_rw [mul_comm (w _) θ, mul_smul, ← Finset.smul_sum]
    _ = (1 : ℝ) • ((1 - θ) • U_bar) + θ • U_bar := by rw [hw, havg]
    _ = U_bar := by
      ext <;> simp only [add_rho, add_momX, add_momY, add_energy, add_species,
        smul_rho, smul_momX, smul_momY, smul_energy, smul_species] <;> ring

/-- **Four-step Zhang–Shu bound-preserving slope limiter** on a finite quadrature set `S`:
1. If `U_bar.rho ≤ ε`, set `U_new(x) = U_bar`;
2. Enforce density positivity `ρ̂(x) ≥ ε` (`limiterDensityStep`);
3. Enforce partial density positivity `c̃_i(x) > 0` (`limiterSpeciesStep`);
4. Enforce pressure positivity `p(U_new(x)) ≥ min(ε, p(U_bar) / 2)` (`limiterPressureStep`). -/
noncomputable def boundPreservingLimiter {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U : P → ReactiveEulerState M) (x : P) : ReactiveEulerState M :=
  if U_bar.rho ≤ ε then U_bar
  else
    let U_hat := limiterDensityStep U_bar ε S hS U
    let U_tilde := limiterSpeciesStep U_bar ε S hS U_hat
    let ε_p := min ε (U_bar.pressure γ q / 2)
    limiterPressureStep γ q U_bar ε_p S hS U_tilde x

theorem boundPreservingLimiter_def {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U : P → ReactiveEulerState M) (x : P) :
    boundPreservingLimiter γ q U_bar ε S hS U x =
      if U_bar.rho ≤ ε then U_bar
      else
        let U_hat := limiterDensityStep U_bar ε S hS U
        let U_tilde := limiterSpeciesStep U_bar ε S hS U_hat
        let ε_p := min ε (U_bar.pressure γ q / 2)
        limiterPressureStep γ q U_bar ε_p S hS U_tilde x := by
  rfl

/-- **Bound preservation of the four-step limiter**: whenever `1 < γ`, `U_bar ∈ G`, and `0 < ε`,
every limited point value on `S` belongs to `G`. -/
theorem boundPreservingLimiter_inAdmissibleSet {M : ℕ} {γ : ℝ} (hγ : 1 < γ) {q : Fin M → ℝ}
    {U_bar : ReactiveEulerState M} (hbar : InAdmissibleSet γ q U_bar)
    {ε : ℝ} (hε0 : 0 < ε) {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U : P → ReactiveEulerState M) {x : P} (hx : x ∈ S) :
    InAdmissibleSet γ q (boundPreservingLimiter γ q U_bar ε S hS U x) := by
  dsimp only [boundPreservingLimiter]
  split_ifs with hle
  · exact hbar
  · push Not at hle
    have hρ_hat : ∀ y ∈ S, ε ≤ (limiterDensityStep U_bar ε S hS U y).rho :=
      fun y hy ↦ limiterDensityStep_rho_ge hle S hS U hy
    have hρ_tilde : ∀ y ∈ S, 0 < (limiterSpeciesStep U_bar ε S hS
        (limiterDensityStep U_bar ε S hS U) y).rho :=
      fun y hy ↦ lt_of_lt_of_le hε0 (hρ_hat y hy)
    have hc_tilde : ∀ y ∈ S, ∀ i, 0 < (limiterSpeciesStep U_bar ε S hS
        (limiterDensityStep U_bar ε S hS U) y).species i :=
      fun y hy i ↦ limiterSpeciesStep_species_pos hε0 hbar.rho_pos hbar.species_pos S hS
        hρ_hat hy i
    have hε_p0 : 0 < min ε (U_bar.pressure γ q / 2) :=
      lt_min hε0 (half_pos hbar.pressure_pos)
    have hε_p_lt : min ε (U_bar.pressure γ q / 2) < U_bar.pressure γ q :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hbar.pressure_pos)
    exact limiterPressureStep_inAdmissibleSet hγ hbar hε_p0 hε_p_lt S hS hρ_tilde hc_tilde hx

/-- **Cell-average preservation of the four-step limiter**: for any quadrature rule with weights
summing to `1` that reproduces `U_bar`, the limited polynomial has the exact same cell average. -/
theorem boundPreservingLimiter_avg {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U_bar : ReactiveEulerState M) (ε : ℝ)
    {P : Type*} (S : Finset P) (hS : S.Nonempty) (U : P → ReactiveEulerState M)
    {N : ℕ} (w : Fin N → ℝ) (pts : Fin N → P) (hw : ∑ m, w m = 1)
    (havg : ∑ m, w m • U (pts m) = U_bar) :
    ∑ m, w m • boundPreservingLimiter γ q U_bar ε S hS U (pts m) = U_bar := by
  dsimp only [boundPreservingLimiter]
  split_ifs with hle
  · rw [← Finset.sum_smul, hw, one_smul]
  · have havg1 := limiterDensityStep_avg U_bar ε S hS U w pts hw havg
    have havg2 := limiterSpeciesStep_avg U_bar ε S hS (limiterDensityStep U_bar ε S hS U)
      w pts havg1
    exact limiterPressureStep_avg γ q U_bar (min ε (U_bar.pressure γ q / 2)) S hS
      (limiterSpeciesStep U_bar ε S hS (limiterDensityStep U_bar ε S hS U)) w pts hw havg2

/-! ### Counterexample for the Un-Margined Limiter Formulas -/

/-- **Boundary counterexample for the source paper's un-margined Step 3 and Step 4 limiter
formulas**: on `M = 2` species with `γ = 2` and `q = 0`, there exist an admissible cell average
`U_bar ∈ G` and concrete states `U_hat`, `U_tilde`, `U_tilde_neg` showing that:
1. In Step 3, from `U_hat` with `ρ̂ > 0` and `ĉ₀ < 0`, the exact formula
   `θ = (-ĉ₀ * ρ̄) / (c̄₀ * ρ̂ - ĉ₀ * ρ̄)` maps `U_hat` to `U_tilde` with `c̃₀ = 0`, so
   `U_tilde ∉ G`;
2. In Step 4, at `U_tilde ∉ G` with `p(U_tilde) > p(U_bar)`, the formula
   `θ_x = p(U_bar) / (p(U_bar) - p(U_tilde))` is strictly negative (outside `[0, 1]`);
3. In Step 4, for a zero-velocity state `U_tilde_neg` with positive density and species partial
   densities and `p(U_tilde_neg) < 0`, `θ_x' = p(U_bar) / (p(U_bar) - p(U_tilde_neg))` produces
   `U_bar + θ_x' • (U_tilde_neg - U_bar)` with zero pressure, hence outside `G`. -/
theorem paperLimiter_step3_and_step4_boundary_counterexample :
    let γ : ℝ := 2
    let q : Fin 2 → ℝ := fun _ ↦ 0
    ∃ (U_bar U_hat U_tilde U_tilde_neg : ReactiveEulerState 2),
      InAdmissibleSet γ q U_bar ∧
      0 < U_hat.rho ∧ U_hat.species 0 < 0 ∧
      (let θ₃ := (-U_hat.species 0 * U_bar.rho) /
          (U_bar.species 0 * U_hat.rho - U_hat.species 0 * U_bar.rho);
        U_tilde.rho = U_hat.rho ∧
        U_tilde.momX = U_hat.momX ∧
        U_tilde.momY = U_hat.momY ∧
        U_tilde.energy = U_hat.energy ∧
        (∀ i : Fin 2, U_tilde.species i = U_hat.species i +
          θ₃ * ((U_bar.species i / U_bar.rho) * U_hat.rho - U_hat.species i)) ∧
        U_tilde.species 0 = 0 ∧
        ¬ InAdmissibleSet γ q U_tilde) ∧
      (U_bar.pressure γ q < U_tilde.pressure γ q ∧
        U_bar.pressure γ q / (U_bar.pressure γ q - U_tilde.pressure γ q) < 0) ∧
      (0 < U_tilde_neg.rho ∧ (∀ i : Fin 2, 0 < U_tilde_neg.species i) ∧
        U_tilde_neg.pressure γ q < 0 ∧
        let θ₄ := U_bar.pressure γ q / (U_bar.pressure γ q - U_tilde_neg.pressure γ q);
        (U_bar + θ₄ • (U_tilde_neg - U_bar)).pressure γ q = 0 ∧
        ¬ InAdmissibleSet γ q (U_bar + θ₄ • (U_tilde_neg - U_bar))) := by
  let U_bar : ReactiveEulerState 2 :=
    { rho := 2, momX := 0, momY := 0, energy := 1, species := fun _ ↦ 1
      sum_species := by simp }
  let U_hat : ReactiveEulerState 2 :=
    { rho := 1, momX := 0, momY := 0, energy := 2, species := fun i ↦ if i = 0 then -1 else 2
      sum_species := by simp [Fin.sum_univ_two]; norm_num }
  let U_tilde : ReactiveEulerState 2 :=
    { rho := 1, momX := 0, momY := 0, energy := 2, species := fun i ↦ if i = 0 then 0 else 1
      sum_species := by simp [Fin.sum_univ_two] }
  let U_tilde_neg : ReactiveEulerState 2 :=
    { rho := 1, momX := 0, momY := 0, energy := -1, species := fun _ ↦ (1 / 2 : ℝ)
      sum_species := by simp }
  have hp_bar : U_bar.pressure 2 (fun _ ↦ 0) = 1 := by
    rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [U_bar]
    norm_num
  have hp_tilde : U_tilde.pressure 2 (fun _ ↦ 0) = 2 := by
    rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [U_tilde]
    norm_num
  have hp_neg : U_tilde_neg.pressure 2 (fun _ ↦ 0) = -1 := by
    rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [U_tilde_neg]
    norm_num
  have hnot_tilde : ¬ InAdmissibleSet 2 (fun _ ↦ 0) U_tilde := fun h ↦ by
    have h0 := h.species_pos 0
    simp [U_tilde] at h0
  have hp_new : (U_bar + (U_bar.pressure 2 (fun _ ↦ 0) /
      (U_bar.pressure 2 (fun _ ↦ 0) - U_tilde_neg.pressure 2 (fun _ ↦ 0))) •
        (U_tilde_neg - U_bar)).pressure 2 (fun _ ↦ 0) = 0 := by
    rw [hp_bar, hp_neg, ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [U_bar, U_tilde_neg]
    norm_num
  refine ⟨U_bar, U_hat, U_tilde, U_tilde_neg, ?_, by norm_num [U_bar, U_hat],
    by norm_num [U_hat], ?_, ?_, ?_⟩
  · rw [inAdmissibleSet_iff]
    refine ⟨by norm_num [U_bar], by rw [hp_bar]; norm_num, fun _ ↦ by norm_num [U_bar]⟩
  · refine ⟨rfl, rfl, rfl, rfl, fun i ↦ ?_, by simp [U_tilde], hnot_tilde⟩
    fin_cases i <;> simp [U_bar, U_hat, U_tilde] <;> norm_num
  · rw [hp_bar, hp_tilde]
    norm_num
  · refine ⟨by norm_num [U_tilde_neg], fun _ ↦ by norm_num [U_tilde_neg],
      by rw [hp_neg]; norm_num, hp_new, fun h ↦ ?_⟩
    linarith [h.pressure_pos]

end Papers.arxiv_2211_05600
