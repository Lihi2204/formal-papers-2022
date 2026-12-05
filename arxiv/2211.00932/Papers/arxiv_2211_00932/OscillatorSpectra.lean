module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "PDM Klein-Gordon particles
   in Som-Raychaudhuri cosmic string spacetime with space-like dislocation and a non-uniform
   magnetic field: spacetime associated degeneracies, vorticity-energy, and charge-energy
   correlations", arXiv:2211.00932 (v2), https://arxiv.org/abs/2211.00932, DOI:
   https://doi.org/10.1142/S0219887823502213. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LaguerreSturmLiouville
public import Papers.arxiv_2211_00932.KleinGordonSeparation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Constant-Mass and PDM Klein-Gordon Oscillators, Vorticity-Energy and Charge-Energy Correlations

Formalization of Sections 2.1, 3.1, and 3.2 (`e14`–`e28.1`) of Omar Mustafa (`arXiv:2211.00932v2`):

1. **Section 2.1 — Constant-mass KG oscillators (`e14`–`e17.5`)**:
   Specialization `g = 1`, `B₀ = 0`, `φB = 0`, `S = 0`; Laguerre Sturm-Liouville eigenfunctions,
   admissibility, and `L²((0, ∞))` orthonormality; bidirectional equivalence between `(e15.2)` and
   the sign-branch disjunction of `(e15.4)` and `(e15.5)`; energy branches `E_{±,1}`, `E_{±,2}`,
   `E_{±,Ω_±}`; vorticity-energy correlations and STAD collapse onto `ℒ = 0` (`ℓ = δ * k`).
2. **Section 3.1 — Power-law PDM KG oscillators (`e17.1`–`e21.3`)**:
   Effective potential `M(r) = υ² / (16 r²)` for `g(r) = A * r ^ υ`; local discrepancy in `(e18)`
   and exact match with repaired `kgSpectralLambda`; Laguerre eigenfunctions and energy branches;
   vorticity-energy correlations; STAD degeneracy lifting for `υ ≠ 0`, `Ω ≠ 0`.
3. **Section 3.2 — Non-rotating exponential PDM KG oscillators (`e21.1`–`e28.1`)**:
   Effective potential `M(r) = ξ² r² + 2 ξ` for `g(r) = exp(2 ξ r²)`; Laguerre eigenfunctions
   `(24)`; energy formulas `(e25)`–`(e28)` and radicand positivity; charge-energy correlations;
   STAD reappearance at `ξ = 0` and degeneracy lifting for `ξ > 0`.

## Main declarations

* `Papers.arxiv_2211_00932.kgEffPotentialM_const_one`, `kgRadialODEReal_constMass`,
  `kgOscEigenfunction_ode`, `kgOperatorE8Repaired_constMass_eigenfunction`,
  `kgOscEqE15_5`, `kgOscEqE15_2_iff_e15_4_or_e15_5`,
  `kgOscEPlusOmegaPlus_neg_L`, `kgOscEPlusOmegaPlus_collapse`.
* `Papers.arxiv_2211_00932.kgEffPotentialM_powerLaw`,
  `not_kgPdmLambdaLiteral_eq_kgSpectralLambda`, `kgRadialODEReal_powerLaw`,
  `kgPdmEigenfunction_ode`, `kgOperatorE8Repaired_powerLaw_eigenfunction`,
  `kgPdmNPlus_strictMono`, `kgPdmNMinus_strictAnti`.
* `Papers.arxiv_2211_00932.kgEffPotentialM_expQuad`, `kgRadialODEReal_nonrotExp`,
  `kgNonrotEigenfunction_ode`, `kgOperatorE8Repaired_nonrot_eigenfunction`,
  `kgNonrotEqE23_iff_posCharge`, `kgNonrotEqE23_iff_negCharge`, `kgChargeEPlusPos_neg_L`.

## Source correspondence

* `GodelPDM1.tex` (`arXiv:2211.00932v2`): Sec 2.1 (`L195-298`, `e14`–`e17.5`), Sec 3.1
  (`L304-376`, `e17.1`–`e21.3`), Sec 3.2 (`L377-430`, `e21.1`–`e28.1`).

## Source notes

* Local discrepancy (`GodelPDM1.tex:315`): `(e18)` writes `λ̃ = E² - e B₀ ℒ - (k² + m₀²)` instead of
  `E² - 2 Ω E ℒ - (k² + m₀²)` at `B₀ = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_00932

open Filter MeasureTheory Set Topology
open scoped Nat Topology

/-! ### Private Algebraic and Sturm-Liouville Helpers -/

private lemma sturm_const_pos (β ξ : ℝ) (hβ : 0 < β) (hξ : -1 < ξ) (n_r : ℕ) :
    0 < Real.sqrt (2 * β ^ (1 + ξ) * (n_r ! : ℝ) / Real.Gamma (n_r + ξ + 1)) :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hβ (1 + ξ)))
    (Nat.cast_pos.mpr (Nat.factorial_pos n_r))) (Real.Gamma_pos_of_pos (by linarith)))

private lemma abs_mul_le_branch_sqrt (Ω m₀ k N : ℝ) :
    |Ω| * |N| ≤ Real.sqrt (Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2) := by
  have h1 : (|Ω| * |N|) ^ 2 ≤ Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]; linarith [sq_nonneg m₀, sq_nonneg k]
  simpa [Real.sqrt_sq (mul_nonneg (abs_nonneg Ω) (abs_nonneg N))] using Real.sqrt_le_sqrt h1

private lemma quad_root_pos_unique {E Ω m₀ k N : ℝ} (hN : 0 ≤ N) (hE : 0 < E)
    (heq : E ^ 2 - 2 * |Ω| * E * N - (k ^ 2 + m₀ ^ 2) = 0) :
    E = |Ω| * N + Real.sqrt (Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2) := by
  set R := Real.sqrt (Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2)
  have hR_sq : R ^ 2 = |Ω| ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2 := by
    rw [Real.sq_sqrt (by positivity), sq_abs]
  have hsq : (E - |Ω| * N) ^ 2 = R ^ 2 := by rw [hR_sq]; linear_combination heq
  have hle : |Ω| * N ≤ R := by simpa [abs_of_nonneg hN] using abs_mul_le_branch_sqrt Ω m₀ k N
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> linarith

private lemma quad_root_neg_unique {E Ω m₀ k N : ℝ} (hN : 0 ≤ N) (hE : E < 0)
    (heq : E ^ 2 + 2 * |Ω| * E * N - (k ^ 2 + m₀ ^ 2) = 0) :
    E = -|Ω| * N - Real.sqrt (Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2) := by
  set R := Real.sqrt (Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2)
  have hR_sq : R ^ 2 = |Ω| ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2 := by
    rw [Real.sq_sqrt (by positivity), sq_abs]
  have hsq : (E + |Ω| * N) ^ 2 = R ^ 2 := by rw [hR_sq]; linear_combination heq
  have hle : |Ω| * N ≤ R := by simpa [abs_of_nonneg hN] using abs_mul_le_branch_sqrt Ω m₀ k N
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> linarith

private lemma quad_root_pos_solves (Ω m₀ k : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    let E := |Ω| * N + Real.sqrt (Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2)
    0 ≤ E ∧ E ^ 2 - 2 * |Ω| * E * N - (k ^ 2 + m₀ ^ 2) = 0 := by
  have hR_sq : Real.sqrt (Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2) ^ 2 =
      |Ω| ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2 := by rw [Real.sq_sqrt (by positivity), sq_abs]
  exact ⟨by positivity, by linear_combination hR_sq⟩

private lemma quad_root_neg_solves (Ω m₀ k : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    let E := -|Ω| * N - Real.sqrt (Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2)
    E ≤ 0 ∧ E ^ 2 + 2 * |Ω| * E * N - (k ^ 2 + m₀ ^ 2) = 0 := by
  have hR_sq : Real.sqrt (Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2) ^ 2 =
      |Ω| ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2 := by rw [Real.sq_sqrt (by positivity), sq_abs]
  have hnp : -|Ω| * N - Real.sqrt (Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2) ≤ 0 := by
    have : 0 ≤ |Ω| * N := mul_nonneg (abs_nonneg Ω) hN
    linarith [Real.sqrt_nonneg (Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2)]
  exact ⟨hnp, by linear_combination hR_sq⟩

private lemma gen_e15_2_iff_branches_nonneg {E Ω k m₀ Ltilde ℒ : ℝ} (n_r : ℕ)
    (hL : |ℒ| ≤ Ltilde) (hkm : 0 < k ^ 2 + m₀ ^ 2) (hΩ : 0 ≤ Ω) :
    let NPlus := 2 * (n_r : ℝ) + Ltilde + ℒ + 1
    let NMinus := 2 * (n_r : ℝ) + Ltilde - ℒ + 1
    E ^ 2 - 2 * ℒ * Ω * E - (k ^ 2 + m₀ ^ 2) = 2 * |Ω * E| * (2 * (n_r : ℝ) + Ltilde + 1) ↔
      E = |Ω| * NPlus + Real.sqrt (Ω ^ 2 * NPlus ^ 2 + m₀ ^ 2 + k ^ 2) ∨
      E = -|Ω| * NMinus - Real.sqrt (Ω ^ 2 * NMinus ^ 2 + m₀ ^ 2 + k ^ 2) := by
  intro NPlus NMinus
  have hNp : 0 ≤ NPlus := by linarith [neg_le_abs ℒ, Nat.cast_nonneg (α := ℝ) n_r]
  have hNm : 0 ≤ NMinus := by linarith [le_abs_self ℒ, Nat.cast_nonneg (α := ℝ) n_r]
  constructor
  · intro h
    have hE_ne : E ≠ 0 := fun h0 ↦ by
      subst h0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, abs_zero, zero_mul] at h
      linarith
    rcases lt_or_gt_of_ne hE_ne with hE | hE
    · right
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hΩ hE.le)] at h
      refine quad_root_neg_unique hNm hE ?_
      rw [abs_of_nonneg hΩ]; dsimp only [NMinus]; linear_combination h
    · left
      rw [abs_of_nonneg (mul_nonneg hΩ hE.le)] at h
      refine quad_root_pos_unique hNp hE ?_
      rw [abs_of_nonneg hΩ]; dsimp only [NPlus]; linear_combination h
  · rintro (rfl | rfl)
    · obtain ⟨hE_nn, heq⟩ := quad_root_pos_solves Ω m₀ k hNp
      rw [abs_of_nonneg (mul_nonneg hΩ hE_nn)]
      rw [abs_of_nonneg hΩ] at heq ⊢; dsimp only [NPlus] at heq ⊢; linear_combination heq
    · obtain ⟨hE_np, heq⟩ := quad_root_neg_solves Ω m₀ k hNm
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hΩ hE_np)]
      rw [abs_of_nonneg hΩ] at heq ⊢; dsimp only [NMinus] at heq ⊢; linear_combination heq

private lemma gen_e15_2_iff_branches_nonpos {E Ω k m₀ Ltilde ℒ : ℝ} (n_r : ℕ)
    (hL : |ℒ| ≤ Ltilde) (hkm : 0 < k ^ 2 + m₀ ^ 2) (hΩ : Ω ≤ 0) :
    let NPlus := 2 * (n_r : ℝ) + Ltilde + ℒ + 1
    let NMinus := 2 * (n_r : ℝ) + Ltilde - ℒ + 1
    E ^ 2 - 2 * ℒ * Ω * E - (k ^ 2 + m₀ ^ 2) = 2 * |Ω * E| * (2 * (n_r : ℝ) + Ltilde + 1) ↔
      E = |Ω| * NMinus + Real.sqrt (Ω ^ 2 * NMinus ^ 2 + m₀ ^ 2 + k ^ 2) ∨
      E = -|Ω| * NPlus - Real.sqrt (Ω ^ 2 * NPlus ^ 2 + m₀ ^ 2 + k ^ 2) := by
  intro NPlus NMinus
  have h1 := gen_e15_2_iff_branches_nonneg (E := E) (Ω := -Ω) (k := k) (m₀ := m₀)
    (Ltilde := Ltilde) (ℒ := -ℒ) n_r (by simpa using hL) hkm (neg_nonneg.mpr hΩ)
  have hN1 : 2 * (n_r : ℝ) + Ltilde + -ℒ + 1 = NMinus := by dsimp only [NMinus]; ring
  have hN2 : 2 * (n_r : ℝ) + Ltilde - -ℒ + 1 = NPlus := by dsimp only [NPlus]; ring
  simp only [abs_neg, neg_sq, mul_neg, neg_mul, neg_neg, hN1, hN2] at h1
  simpa only [neg_mul] using h1

private lemma gen_branch_plus_strictMonoOn (Ω m₀ k : ℝ) (hΩ : Ω ≠ 0) :
    StrictMonoOn (fun N : ℝ ↦ |Ω| * N + Real.sqrt (Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2))
      (Set.Ici 0) := by
  intro N₁ hN₁ N₂ _ hlt
  have h1 : |Ω| * N₁ < |Ω| * N₂ := mul_lt_mul_of_pos_left hlt (abs_pos.mpr hΩ)
  have h2 : Real.sqrt (Ω ^ 2 * N₁ ^ 2 + m₀ ^ 2 + k ^ 2) <
      Real.sqrt (Ω ^ 2 * N₂ ^ 2 + m₀ ^ 2 + k ^ 2) := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hsq : N₁ ^ 2 < N₂ ^ 2 := by nlinarith [Set.mem_Ici.mp hN₁]
    nlinarith [sq_pos_of_ne_zero hΩ]
  linarith

private lemma gen_branch_minus_strictAntiOn (Ω m₀ k : ℝ) (hΩ : Ω ≠ 0) :
    StrictAntiOn (fun N : ℝ ↦ -|Ω| * N - Real.sqrt (Ω ^ 2 * N ^ 2 + m₀ ^ 2 + k ^ 2))
      (Set.Ici 0) :=
  fun _ h1 _ h2 hlt ↦ by linarith [gen_branch_plus_strictMonoOn Ω m₀ k hΩ h1 h2 hlt]

private lemma separatedAnsatz_laguerre_eq_zero {α Ω δ m₀ e B₀ φB k E : ℝ} (hα : α ≠ 0)
    (ℓ : ℤ) {g S : ℝ → ℝ} {β ξ : ℝ} (n_r : ℕ) {x : EuclideanSpace ℝ (Fin 4)}
    (hr : 0 < x 1) (hg_pos : 0 < g (x 1)) (hg : ContDiffAt ℝ 2 g (x 1))
    (hode : kgRadialODEReal α Ω δ m₀ e B₀ φB k E ℓ g S
      (ODE.laguerreSturmFunction β ξ n_r) (x 1) = 0) :
    kgOperatorE8Repaired α Ω δ m₀ e (kgVectorPotential α B₀ φB) g S
      (kgSeparatedAnsatz E k ℓ (fun r ↦ (ODE.laguerreSturmFunction β ξ n_r r : ℂ))) x = 0 := by
  have hR_cd : ContDiffOn ℝ ⊤ (fun r : ℝ ↦ (ODE.laguerreSturmFunction β ξ n_r r : ℂ))
      (Set.Ioi 0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (ODE.contDiffOn_laguerreSturmFunction β ξ n_r)
  have hR_at : ContDiffAt ℝ 2 (fun r : ℝ ↦ (ODE.laguerreSturmFunction β ξ n_r r : ℂ)) (x 1) :=
    (hR_cd.contDiffAt (Ioi_mem_nhds hr)).of_le (by norm_cast)
  rw [kgOperatorE8Repaired_separatedAnsatz_eq_zero_iff hα ℓ hr hg_pos hg hR_at,
    kgRadialODEReal_iff_complex]
  exact hode

/-! ### 1. Section 2.1 — Constant-Mass KG Oscillators (`e14`–`e17.5`) -/

/-- Effective PDM radial potential vanishes identically for constant mass `g = 1` on `r ≠ 0`
(`L197`). -/
theorem kgEffPotentialM_const_one {r : ℝ} (_hr : r ≠ 0) :
    kgEffPotentialM (fun _ ↦ (1 : ℝ)) r = 0 := by
  simp [kgEffPotentialM_apply]

/-- Zero Aharonov-Bohm flux (`φB = 0`) formula for `ℒ = (ℓ - δ k) / α` (`α ≠ 0`, `e13`,
`L197`). -/
theorem kgIrrationalL_zero_flux {α : ℝ} (_hα : α ≠ 0) (δ e k : ℝ) (ℓ : ℤ) :
    kgIrrationalL α δ e 0 k ℓ = (ℓ : ℝ) / α - (δ / α) * k := by
  simp [kgIrrationalL_def, kgMagGaugePhi_def]

/-- Exact specialization (`e14`) of the radial KG ODE for `B₀ = 0`, `φB = 0`, `S = 0`, `g = 1`. -/
theorem kgRadialODEReal_constMass (α Ω δ m₀ e k E : ℝ) (ℓ : ℤ) (R : ℝ → ℝ)
    {r : ℝ} (hr : r ≠ 0) :
    let ℒ := kgIrrationalL α δ e 0 k ℓ
    kgRadialODEReal α Ω δ m₀ e 0 0 k E ℓ (fun _ ↦ 1) (fun _ ↦ 0) R r =
      deriv (deriv R) r + (-(ℒ ^ 2 - 1 / 4) / r ^ 2 - (Ω * E) ^ 2 * r ^ 2 +
        (E ^ 2 - 2 * ℒ * Ω * E - k ^ 2 - m₀ ^ 2)) * R r := by
  simp only [kgRadialODEReal_apply, kgEffPotentialM_const_one hr, kgEffFreqSq_def,
    kgSpectralLambda_def]
  ring

/-- Constant-mass Laguerre eigenfunction solves (`e14`) on `0 < r` when (`e15.2`) holds. -/
theorem kgOscEigenfunction_ode (α Ω δ m₀ e k E : ℝ) (ℓ : ℤ) (n_r : ℕ) {r : ℝ} (hr : 0 < r)
    (heig : let ℒ := kgIrrationalL α δ e 0 k ℓ
      E ^ 2 - 2 * ℒ * Ω * E - (k ^ 2 + m₀ ^ 2) = 2 * |Ω * E| * (2 * (n_r : ℝ) + |ℒ| + 1)) :
    let ℒ := kgIrrationalL α δ e 0 k ℓ
    kgRadialODEReal α Ω δ m₀ e 0 0 k E ℓ (fun _ ↦ 1) (fun _ ↦ 0)
      (ODE.laguerreSturmFunction |Ω * E| |ℒ| n_r) r = 0 := by
  intro ℒ
  rw [kgRadialODEReal_constMass α Ω δ m₀ e k E ℓ _ hr.ne']
  have hode := ODE.laguerreSturmFunction_ode |Ω * E| |ℒ| n_r hr
  rw [sq_abs, sq_abs] at hode
  linear_combination (ODE.laguerreSturmFunction |Ω * E| |ℒ| n_r r) * heig - hode

/-- Explicit (`e15`) formula for `ODE.laguerreSturmFunction |Ω * E| |ℒ| n_r` with `c > 0`. -/
theorem kgOscEigenfunction_formula {Ω E : ℝ} (hΩE : Ω * E ≠ 0) (ℒ : ℝ) (n_r : ℕ) :
    ∃ c > 0, ∀ r : ℝ,
      ODE.laguerreSturmFunction |Ω * E| |ℒ| n_r r =
        c * r ^ (1 / 2 + |ℒ|) * Real.exp (-(1 / 2) * |Ω * E| * r ^ 2) *
          (Polynomial.genLaguerre ℝ |ℒ| n_r).eval (|Ω * E| * r ^ 2) :=
  ⟨_, sturm_const_pos |Ω * E| |ℒ| (abs_pos.mpr hΩE) (by linarith [abs_nonneg ℒ]) n_r,
    ODE.laguerreSturmFunction_def |Ω * E| |ℒ| n_r⟩

theorem kgOscEigenfunction_contDiffOn (Ω E ℒ : ℝ) (n_r : ℕ) :
    ContDiffOn ℝ ⊤ (ODE.laguerreSturmFunction |Ω * E| |ℒ| n_r) (Set.Ioi (0 : ℝ)) :=
  ODE.contDiffOn_laguerreSturmFunction |Ω * E| |ℒ| n_r

theorem kgOscEigenfunction_tendsto_zero_right (Ω E ℒ : ℝ) (n_r : ℕ) :
    Tendsto (ODE.laguerreSturmFunction |Ω * E| |ℒ| n_r) (𝓝[>] 0) (𝓝 0) :=
  ODE.tendsto_laguerreSturmFunction_zero_right |Ω * E| (by linarith [abs_nonneg ℒ]) n_r

theorem kgOscEigenfunction_tendsto_atTop {Ω E : ℝ} (hΩE : Ω * E ≠ 0) (ℒ : ℝ) (n_r : ℕ) :
    Tendsto (ODE.laguerreSturmFunction |Ω * E| |ℒ| n_r) atTop (𝓝 0) :=
  ODE.tendsto_laguerreSturmFunction_atTop (abs_pos.mpr hΩE) |ℒ| n_r

theorem kgOscEigenfunction_integrableOn_mul {Ω E : ℝ} (hΩE : Ω * E ≠ 0) (ℒ : ℝ) (j k' : ℕ) :
    IntegrableOn (fun r : ℝ ↦ ODE.laguerreSturmFunction |Ω * E| |ℒ| j r *
      ODE.laguerreSturmFunction |Ω * E| |ℒ| k' r) (Set.Ioi 0) :=
  ODE.integrableOn_laguerreSturmFunction_mul (abs_pos.mpr hΩE) (by linarith [abs_nonneg ℒ]) j k'

/-- Exact `L²((0, ∞))` orthonormality of constant-mass eigenfunctions (`Ω * E ≠ 0`). -/
theorem kgOscEigenfunction_orthonormal {Ω E : ℝ} (hΩE : Ω * E ≠ 0) (ℒ : ℝ) (j k' : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), ODE.laguerreSturmFunction |Ω * E| |ℒ| j r *
      ODE.laguerreSturmFunction |Ω * E| |ℒ| k' r = if j = k' then 1 else 0 :=
  ODE.integral_laguerreSturmFunction_mul (abs_pos.mpr hΩE) (by linarith [abs_nonneg ℒ]) j k'

/-- Full 4D separated solution `(e8)` + `(e9)` built from the constant-mass eigenfunction. -/
theorem kgOperatorE8Repaired_constMass_eigenfunction {α Ω δ m₀ e k E : ℝ} (hα : α ≠ 0)
    (ℓ : ℤ) (n_r : ℕ) {x : EuclideanSpace ℝ (Fin 4)} (hr : 0 < x 1)
    (heig : let ℒ := kgIrrationalL α δ e 0 k ℓ
      E ^ 2 - 2 * ℒ * Ω * E - (k ^ 2 + m₀ ^ 2) = 2 * |Ω * E| * (2 * (n_r : ℝ) + |ℒ| + 1)) :
    let ℒ := kgIrrationalL α δ e 0 k ℓ
    kgOperatorE8Repaired α Ω δ m₀ e (kgVectorPotential α 0 0) (fun _ ↦ 1) (fun _ ↦ 0)
      (kgSeparatedAnsatz E k ℓ
        (fun r ↦ (ODE.laguerreSturmFunction |Ω * E| |ℒ| n_r r : ℂ))) x = 0 :=
  separatedAnsatz_laguerre_eq_zero hα ℓ n_r hr zero_lt_one contDiffAt_const
    (kgOscEigenfunction_ode α Ω δ m₀ e k E ℓ n_r hr heig)

/-- Radial quantum number combination `𝒩_+ = 2 n_r + |ℒ| + ℒ + 1` (`e15.3`). -/
def kgOscNPlus (n_r : ℕ) (ℒ : ℝ) : ℝ := 2 * (n_r : ℝ) + |ℒ| + ℒ + 1

theorem kgOscNPlus_def (n_r : ℕ) (ℒ : ℝ) : kgOscNPlus n_r ℒ = 2 * (n_r : ℝ) + |ℒ| + ℒ + 1 := by
  rfl

/-- Radial quantum number combination `𝒩_- = 2 n_r + |ℒ| - ℒ + 1` (`e15.3`). -/
def kgOscNMinus (n_r : ℕ) (ℒ : ℝ) : ℝ := 2 * (n_r : ℝ) + |ℒ| - ℒ + 1

theorem kgOscNMinus_def (n_r : ℕ) (ℒ : ℝ) : kgOscNMinus n_r ℒ = 2 * (n_r : ℝ) + |ℒ| - ℒ + 1 := by
  rfl

theorem one_le_kgOscNPlus (n_r : ℕ) (ℒ : ℝ) : 1 ≤ kgOscNPlus n_r ℒ := by
  rw [kgOscNPlus_def]; linarith [neg_le_abs ℒ, Nat.cast_nonneg (α := ℝ) n_r]

theorem one_le_kgOscNMinus (n_r : ℕ) (ℒ : ℝ) : 1 ≤ kgOscNMinus n_r ℒ := by
  rw [kgOscNMinus_def]; linarith [le_abs_self ℒ, Nat.cast_nonneg (α := ℝ) n_r]

theorem kgOscNPlus_neg (n_r : ℕ) (ℒ : ℝ) : kgOscNPlus n_r (-ℒ) = kgOscNMinus n_r ℒ := by
  simp only [kgOscNPlus_def, kgOscNMinus_def, abs_neg]; ring

theorem kgOscNMinus_neg (n_r : ℕ) (ℒ : ℝ) : kgOscNMinus n_r (-ℒ) = kgOscNPlus n_r ℒ := by
  simp only [kgOscNPlus_def, kgOscNMinus_def, abs_neg]; ring

/-- Quantization condition (`e15.2`). -/
def kgOscEqE15_2 (E Ω k m₀ : ℝ) (n_r : ℕ) (ℒ : ℝ) : Prop :=
  E ^ 2 - 2 * ℒ * Ω * E - (k ^ 2 + m₀ ^ 2) = 2 * |Ω * E| * (2 * (n_r : ℝ) + |ℒ| + 1)

theorem kgOscEqE15_2_def (E Ω k m₀ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEqE15_2 E Ω k m₀ n_r ℒ = (E ^ 2 - 2 * ℒ * Ω * E - (k ^ 2 + m₀ ^ 2) =
      2 * |Ω * E| * (2 * (n_r : ℝ) + |ℒ| + 1)) := by rfl

@[simp]
theorem kgOscEqE15_2_iff (E Ω k m₀ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEqE15_2 E Ω k m₀ n_r ℒ ↔ E ^ 2 - 2 * ℒ * Ω * E - (k ^ 2 + m₀ ^ 2) =
      2 * |Ω * E| * (2 * (n_r : ℝ) + |ℒ| + 1) := by rfl

/-- First sign-branch quadratic equation (`e15.4`). -/
def kgOscEqE15_4 (E Ω k m₀ : ℝ) (n_r : ℕ) (ℒ : ℝ) : Prop :=
  E ^ 2 - 2 * Ω * E * kgOscNPlus n_r ℒ - (k ^ 2 + m₀ ^ 2) = 0

theorem kgOscEqE15_4_def (E Ω k m₀ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEqE15_4 E Ω k m₀ n_r ℒ =
      (E ^ 2 - 2 * Ω * E * kgOscNPlus n_r ℒ - (k ^ 2 + m₀ ^ 2) = 0) := by rfl

@[simp]
theorem kgOscEqE15_4_iff (E Ω k m₀ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEqE15_4 E Ω k m₀ n_r ℒ ↔
      E ^ 2 - 2 * Ω * E * kgOscNPlus n_r ℒ - (k ^ 2 + m₀ ^ 2) = 0 := by rfl

/-- Second sign-branch quadratic equation (`e15.5`, `GodelPDM1.tex:228-233`, holding verbatim
with `+ 2 Ω E 𝒩_-` when `Ω E ≤ 0`). -/
def kgOscEqE15_5 (E Ω k m₀ : ℝ) (n_r : ℕ) (ℒ : ℝ) : Prop :=
  E ^ 2 + 2 * Ω * E * kgOscNMinus n_r ℒ - (k ^ 2 + m₀ ^ 2) = 0

theorem kgOscEqE15_5_def (E Ω k m₀ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEqE15_5 E Ω k m₀ n_r ℒ =
      (E ^ 2 + 2 * Ω * E * kgOscNMinus n_r ℒ - (k ^ 2 + m₀ ^ 2) = 0) := by rfl

@[simp]
theorem kgOscEqE15_5_iff (E Ω k m₀ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEqE15_5 E Ω k m₀ n_r ℒ ↔
      E ^ 2 + 2 * Ω * E * kgOscNMinus n_r ℒ - (k ^ 2 + m₀ ^ 2) = 0 := by rfl

/-- Positive energy branch `E_{+,1}` (`e16`). -/
def kgOscEPlusBranch1 (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ :=
  |Ω| * kgOscNPlus n_r ℒ + Real.sqrt (Ω ^ 2 * kgOscNPlus n_r ℒ ^ 2 + m₀ ^ 2 + k ^ 2)

theorem kgOscEPlusBranch1_def (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEPlusBranch1 Ω m₀ k n_r ℒ =
      |Ω| * kgOscNPlus n_r ℒ + Real.sqrt (Ω ^ 2 * kgOscNPlus n_r ℒ ^ 2 + m₀ ^ 2 + k ^ 2) := by
  rfl

/-- Negative energy branch `E_{-,1}` (`e16`). -/
def kgOscEMinusBranch1 (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ :=
  -|Ω| * kgOscNPlus n_r ℒ - Real.sqrt (Ω ^ 2 * kgOscNPlus n_r ℒ ^ 2 + m₀ ^ 2 + k ^ 2)

theorem kgOscEMinusBranch1_def (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEMinusBranch1 Ω m₀ k n_r ℒ =
      -|Ω| * kgOscNPlus n_r ℒ - Real.sqrt (Ω ^ 2 * kgOscNPlus n_r ℒ ^ 2 + m₀ ^ 2 + k ^ 2) := by
  rfl

/-- Positive energy branch `E_{+,2}` (`e17`). -/
def kgOscEPlusBranch2 (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ :=
  |Ω| * kgOscNMinus n_r ℒ + Real.sqrt (Ω ^ 2 * kgOscNMinus n_r ℒ ^ 2 + m₀ ^ 2 + k ^ 2)

theorem kgOscEPlusBranch2_def (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEPlusBranch2 Ω m₀ k n_r ℒ =
      |Ω| * kgOscNMinus n_r ℒ + Real.sqrt (Ω ^ 2 * kgOscNMinus n_r ℒ ^ 2 + m₀ ^ 2 + k ^ 2) := by
  rfl

/-- Negative energy branch `E_{-,2}` (`e17`). -/
def kgOscEMinusBranch2 (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ :=
  -|Ω| * kgOscNMinus n_r ℒ - Real.sqrt (Ω ^ 2 * kgOscNMinus n_r ℒ ^ 2 + m₀ ^ 2 + k ^ 2)

theorem kgOscEMinusBranch2_def (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEMinusBranch2 Ω m₀ k n_r ℒ =
      -|Ω| * kgOscNMinus n_r ℒ - Real.sqrt (Ω ^ 2 * kgOscNMinus n_r ℒ ^ 2 + m₀ ^ 2 + k ^ 2) := by
  rfl

/-- Positive-vorticity positive energy branch `E_{+,Ω_+} = E_{+,1}` (`e17.2`). -/
def kgOscEPlusOmegaPlus (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ := kgOscEPlusBranch1 Ω m₀ k n_r ℒ

theorem kgOscEPlusOmegaPlus_def (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEPlusOmegaPlus Ω m₀ k n_r ℒ = kgOscEPlusBranch1 Ω m₀ k n_r ℒ := by rfl

/-- Positive-vorticity negative energy branch `E_{-,Ω_+} = E_{-,2}` (`e17.2`). -/
def kgOscEMinusOmegaPlus (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ := kgOscEMinusBranch2 Ω m₀ k n_r ℒ

theorem kgOscEMinusOmegaPlus_def (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEMinusOmegaPlus Ω m₀ k n_r ℒ = kgOscEMinusBranch2 Ω m₀ k n_r ℒ := by rfl

/-- Negative-vorticity positive energy branch `E_{+,Ω_-} = E_{+,2}` (`e17.3`). -/
def kgOscEPlusOmegaMinus (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ := kgOscEPlusBranch2 Ω m₀ k n_r ℒ

theorem kgOscEPlusOmegaMinus_def (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEPlusOmegaMinus Ω m₀ k n_r ℒ = kgOscEPlusBranch2 Ω m₀ k n_r ℒ := by rfl

/-- Negative-vorticity negative energy branch `E_{-,Ω_-} = E_{-,1}` (`e17.3`). -/
def kgOscEMinusOmegaMinus (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ := kgOscEMinusBranch1 Ω m₀ k n_r ℒ

theorem kgOscEMinusOmegaMinus_def (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEMinusOmegaMinus Ω m₀ k n_r ℒ = kgOscEMinusBranch1 Ω m₀ k n_r ℒ := by rfl

/-- **Bidirectional equivalence (`e15.2` ↔ `(e15.4)` ∨ `(e15.5)`)**: `(e15.5)`
(`GodelPDM1.tex:228-233`) holds verbatim and `(e15.2)` is equivalent to the sign-branch disjunction
of `(e15.4)` and `(e15.5)`. -/
theorem kgOscEqE15_2_iff_e15_4_or_e15_5 (E Ω k m₀ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEqE15_2 E Ω k m₀ n_r ℒ ↔
      (0 ≤ Ω * E ∧ kgOscEqE15_4 E Ω k m₀ n_r ℒ) ∨
      (Ω * E ≤ 0 ∧ kgOscEqE15_5 E Ω k m₀ n_r ℒ) := by
  simp only [kgOscEqE15_2_iff, kgOscEqE15_4_iff, kgOscEqE15_5_iff,
    kgOscNPlus_def, kgOscNMinus_def]
  rcases le_or_gt 0 (Ω * E) with h | h
  · rw [abs_of_nonneg h]
    refine ⟨fun heq ↦ Or.inl ⟨h, by linear_combination heq⟩, ?_⟩
    rintro (⟨_, h1⟩ | ⟨h2, h1⟩)
    · linear_combination h1
    · have h0 : Ω * E = 0 := le_antisymm h2 h
      linear_combination h1 - (8 * (n_r : ℝ) + 4 * |ℒ| + 4) * h0
  · rw [abs_of_neg h]
    refine ⟨fun heq ↦ Or.inr ⟨h.le, by linear_combination heq⟩, ?_⟩
    rintro (⟨h1, _⟩ | ⟨_, h1⟩)
    · exfalso; linarith
    · linear_combination h1

theorem kgOscEPlusOmegaPlus_solves_e15_2 (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEqE15_2 (kgOscEPlusOmegaPlus Ω m₀ k n_r ℒ) |Ω| k m₀ n_r ℒ := by
  have hN := le_trans zero_le_one (one_le_kgOscNPlus n_r ℒ)
  obtain ⟨hnn, heq⟩ := quad_root_pos_solves Ω m₀ k hN
  rw [kgOscEqE15_2_iff, kgOscEPlusOmegaPlus_def, kgOscEPlusBranch1_def,
    abs_of_nonneg (mul_nonneg (abs_nonneg Ω) hnn)]
  rw [kgOscNPlus_def] at heq ⊢; linear_combination heq

theorem kgOscEMinusOmegaPlus_solves_e15_2 (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEqE15_2 (kgOscEMinusOmegaPlus Ω m₀ k n_r ℒ) |Ω| k m₀ n_r ℒ := by
  have hN := le_trans zero_le_one (one_le_kgOscNMinus n_r ℒ)
  obtain ⟨hnp, heq⟩ := quad_root_neg_solves Ω m₀ k hN
  rw [kgOscEqE15_2_iff, kgOscEMinusOmegaPlus_def, kgOscEMinusBranch2_def,
    abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg Ω) hnp)]
  rw [kgOscNMinus_def] at heq ⊢; linear_combination heq

theorem kgOscEPlusOmegaMinus_solves_e15_2 (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEqE15_2 (kgOscEPlusOmegaMinus Ω m₀ k n_r ℒ) (-|Ω|) k m₀ n_r ℒ := by
  have h := kgOscEPlusOmegaPlus_solves_e15_2 (-Ω) m₀ k n_r (-ℒ)
  simpa only [kgOscEqE15_2_iff, kgOscEPlusOmegaPlus_def, kgOscEPlusBranch1_def,
    kgOscEPlusOmegaMinus_def, kgOscEPlusBranch2_def, kgOscNPlus_neg, abs_neg, neg_sq,
    mul_neg, neg_mul, neg_neg] using h

theorem kgOscEMinusOmegaMinus_solves_e15_2 (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEqE15_2 (kgOscEMinusOmegaMinus Ω m₀ k n_r ℒ) (-|Ω|) k m₀ n_r ℒ := by
  have h := kgOscEMinusOmegaPlus_solves_e15_2 (-Ω) m₀ k n_r (-ℒ)
  simpa only [kgOscEqE15_2_iff, kgOscEMinusOmegaPlus_def, kgOscEMinusBranch2_def,
    kgOscEMinusOmegaMinus_def, kgOscEMinusBranch1_def, kgOscNMinus_neg, abs_neg, neg_sq,
    mul_neg, neg_mul, neg_neg] using h

theorem kgOscEqE15_2_iff_branches_of_omega_nonneg {E Ω k m₀ : ℝ} (hkm : 0 < k ^ 2 + m₀ ^ 2)
    (hΩ : 0 ≤ Ω) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEqE15_2 E Ω k m₀ n_r ℒ ↔
      E = kgOscEPlusOmegaPlus Ω m₀ k n_r ℒ ∨ E = kgOscEMinusOmegaPlus Ω m₀ k n_r ℒ := by
  simpa only [kgOscEqE15_2_iff, kgOscEPlusOmegaPlus_def, kgOscEPlusBranch1_def,
    kgOscEMinusOmegaPlus_def, kgOscEMinusBranch2_def, kgOscNPlus_def, kgOscNMinus_def] using
    gen_e15_2_iff_branches_nonneg n_r (le_refl |ℒ|) hkm hΩ

theorem kgOscEqE15_2_iff_branches_of_omega_nonpos {E Ω k m₀ : ℝ} (hkm : 0 < k ^ 2 + m₀ ^ 2)
    (hΩ : Ω ≤ 0) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEqE15_2 E Ω k m₀ n_r ℒ ↔
      E = kgOscEPlusOmegaMinus Ω m₀ k n_r ℒ ∨ E = kgOscEMinusOmegaMinus Ω m₀ k n_r ℒ := by
  simpa only [kgOscEqE15_2_iff, kgOscEPlusOmegaMinus_def, kgOscEPlusBranch2_def,
    kgOscEMinusOmegaMinus_def, kgOscEMinusBranch1_def, kgOscNPlus_def, kgOscNMinus_def] using
    gen_e15_2_iff_branches_nonpos n_r (le_refl |ℒ|) hkm hΩ

theorem kgOscEqE15_2_eq_plus_omegaPlus {E Ω k m₀ : ℝ} (hΩ : 0 ≤ Ω) (hE : 0 < E) (n_r : ℕ)
    (ℒ : ℝ) (heq : kgOscEqE15_2 E Ω k m₀ n_r ℒ) :
    E = kgOscEPlusOmegaPlus Ω m₀ k n_r ℒ := by
  rw [kgOscEqE15_2_iff, abs_of_nonneg (mul_nonneg hΩ hE.le)] at heq
  refine quad_root_pos_unique (le_trans zero_le_one (one_le_kgOscNPlus n_r ℒ)) hE ?_
  rw [abs_of_nonneg hΩ, kgOscNPlus_def]; linear_combination heq

theorem kgOscEqE15_2_eq_minus_omegaPlus {E Ω k m₀ : ℝ} (hΩ : 0 ≤ Ω) (hE : E < 0) (n_r : ℕ)
    (ℒ : ℝ) (heq : kgOscEqE15_2 E Ω k m₀ n_r ℒ) :
    E = kgOscEMinusOmegaPlus Ω m₀ k n_r ℒ := by
  rw [kgOscEqE15_2_iff, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hΩ hE.le)] at heq
  refine quad_root_neg_unique (le_trans zero_le_one (one_le_kgOscNMinus n_r ℒ)) hE ?_
  rw [abs_of_nonneg hΩ, kgOscNMinus_def]; linear_combination heq

theorem kgOscEqE15_2_eq_plus_omegaMinus {E Ω k m₀ : ℝ} (hΩ : Ω ≤ 0) (hE : 0 < E) (n_r : ℕ)
    (ℒ : ℝ) (heq : kgOscEqE15_2 E Ω k m₀ n_r ℒ) :
    E = kgOscEPlusOmegaMinus Ω m₀ k n_r ℒ := by
  rw [kgOscEqE15_2_iff, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hΩ hE.le)] at heq
  refine quad_root_pos_unique (le_trans zero_le_one (one_le_kgOscNMinus n_r ℒ)) hE ?_
  rw [abs_of_nonpos hΩ, kgOscNMinus_def]; linear_combination heq

theorem kgOscEqE15_2_eq_minus_omegaMinus {E Ω k m₀ : ℝ} (hΩ : Ω ≤ 0) (hE : E < 0) (n_r : ℕ)
    (ℒ : ℝ) (heq : kgOscEqE15_2 E Ω k m₀ n_r ℒ) :
    E = kgOscEMinusOmegaMinus Ω m₀ k n_r ℒ := by
  rw [kgOscEqE15_2_iff, abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hΩ hE.le)] at heq
  refine quad_root_neg_unique (le_trans zero_le_one (one_le_kgOscNPlus n_r ℒ)) hE ?_
  rw [abs_of_nonpos hΩ, kgOscNPlus_def]; linear_combination heq

/-- Vorticity-energy correlation between `E_{+,Ω_+}` and `E_{+,Ω_-}` (`e17.4`, `L288-290`). -/
theorem kgOscEPlusOmegaPlus_neg_L (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEPlusOmegaPlus Ω m₀ k n_r (-ℒ) = kgOscEPlusOmegaMinus Ω m₀ k n_r ℒ := by
  simp only [kgOscEPlusOmegaPlus_def, kgOscEPlusBranch1_def, kgOscEPlusOmegaMinus_def,
    kgOscEPlusBranch2_def, kgOscNPlus_neg]

/-- Vorticity-energy correlation between `E_{-,Ω_+}` and `E_{-,Ω_-}` (`e17.5`, `L292-294`). -/
theorem kgOscEMinusOmegaPlus_neg_L (Ω m₀ k : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgOscEMinusOmegaPlus Ω m₀ k n_r (-ℒ) = kgOscEMinusOmegaMinus Ω m₀ k n_r ℒ := by
  simp only [kgOscEMinusOmegaPlus_def, kgOscEMinusBranch2_def, kgOscEMinusOmegaMinus_def,
    kgOscEMinusBranch1_def, kgOscNMinus_neg]

theorem kgOscNPlus_of_nonpos (n_r : ℕ) {ℒ : ℝ} (hℒ : ℒ ≤ 0) :
    kgOscNPlus n_r ℒ = 2 * (n_r : ℝ) + 1 := by
  rw [kgOscNPlus_def, abs_of_nonpos hℒ]; ring

theorem kgOscNMinus_of_nonneg (n_r : ℕ) {ℒ : ℝ} (hℒ : 0 ≤ ℒ) :
    kgOscNMinus n_r ℒ = 2 * (n_r : ℝ) + 1 := by
  rw [kgOscNMinus_def, abs_of_nonneg hℒ]; ring

/-- STAD collapse of `E_{+,Ω_+}` onto `ℒ = 0` for `ℒ ≤ 0`. -/
theorem kgOscEPlusOmegaPlus_collapse (Ω m₀ k : ℝ) (n_r : ℕ) {ℒ : ℝ} (hℒ : ℒ ≤ 0) :
    kgOscEPlusOmegaPlus Ω m₀ k n_r ℒ = kgOscEPlusOmegaPlus Ω m₀ k n_r 0 := by
  simp only [kgOscEPlusOmegaPlus_def, kgOscEPlusBranch1_def, kgOscNPlus_of_nonpos n_r hℒ,
    kgOscNPlus_of_nonpos n_r le_rfl]

theorem kgOscEMinusOmegaMinus_collapse (Ω m₀ k : ℝ) (n_r : ℕ) {ℒ : ℝ} (hℒ : ℒ ≤ 0) :
    kgOscEMinusOmegaMinus Ω m₀ k n_r ℒ = kgOscEMinusOmegaMinus Ω m₀ k n_r 0 := by
  simp only [kgOscEMinusOmegaMinus_def, kgOscEMinusBranch1_def, kgOscNPlus_of_nonpos n_r hℒ,
    kgOscNPlus_of_nonpos n_r le_rfl]

theorem kgOscEMinusOmegaPlus_collapse (Ω m₀ k : ℝ) (n_r : ℕ) {ℒ : ℝ} (hℒ : 0 ≤ ℒ) :
    kgOscEMinusOmegaPlus Ω m₀ k n_r ℒ = kgOscEMinusOmegaPlus Ω m₀ k n_r 0 := by
  simp only [kgOscEMinusOmegaPlus_def, kgOscEMinusBranch2_def, kgOscNMinus_of_nonneg n_r hℒ,
    kgOscNMinus_of_nonneg n_r le_rfl]

theorem kgOscEPlusOmegaMinus_collapse (Ω m₀ k : ℝ) (n_r : ℕ) {ℒ : ℝ} (hℒ : 0 ≤ ℒ) :
    kgOscEPlusOmegaMinus Ω m₀ k n_r ℒ = kgOscEPlusOmegaMinus Ω m₀ k n_r 0 := by
  simp only [kgOscEPlusOmegaMinus_def, kgOscEPlusBranch2_def, kgOscNMinus_of_nonneg n_r hℒ,
    kgOscNMinus_of_nonneg n_r le_rfl]

theorem kgIrrationalL_eq_zero_of_dislocation {α δ e k : ℝ} (hα : α ≠ 0) {ℓ : ℤ}
    (hres : (ℓ : ℝ) = δ * k) : kgIrrationalL α δ e 0 k ℓ = 0 := by
  rw [kgIrrationalL_zero_flux hα, hres]; field_simp [hα]; ring

/-! ### 2. Section 3.1 — Power-Law PDM KG Oscillators (`e17.1`–`e21.3`) -/

/-- Effective PDM potential `M(r) = υ² / (16 r²)` for `g(r) = A * r ^ υ` (`L306-307`). -/
theorem kgEffPotentialM_powerLaw {A υ r : ℝ} (hA : A ≠ 0) (hr : 0 < r) :
    kgEffPotentialM (fun s ↦ A * s ^ υ) r = υ ^ 2 / (16 * r ^ 2) := by
  have hd1 : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ A * t ^ υ) (A * υ * s ^ (υ - 1)) s := fun s hs ↦ by
    simpa [mul_assoc] using (Real.hasDerivAt_rpow_const (p := υ) (Or.inl hs.ne')).const_mul A
  have hev : deriv (fun t : ℝ ↦ A * t ^ υ) =ᶠ[𝓝 r] fun t : ℝ ↦ A * υ * t ^ (υ - 1) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs; exact (hd1 s hs).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ A * υ * t ^ (υ - 1))
      (A * υ * (υ - 1) * r ^ (υ - 2)) r := by
    simpa [show υ - 1 - 1 = υ - 2 by ring, mul_assoc] using
      (Real.hasDerivAt_rpow_const (p := υ - 1) (Or.inl hr.ne')).const_mul (A * υ)
  have hr_pow_ne : r ^ υ ≠ 0 := (Real.rpow_pos_of_pos hr υ).ne'
  rw [kgEffPotentialM_apply, (hd1 r hr).deriv, (hd2.congr_of_eventuallyEq hev).deriv,
    Real.rpow_sub hr, Real.rpow_one, Real.rpow_sub hr, Real.rpow_two]
  field_simp [hA, hr.ne', hr_pow_ne]; ring

/-- Shifted angular parameter square `ℒ̃² = ℒ² + υ² / 16` (`e18`). -/
def kgLtildeSq (ℒ υ : ℝ) : ℝ := ℒ ^ 2 + υ ^ 2 / 16

theorem kgLtildeSq_def (ℒ υ : ℝ) : kgLtildeSq ℒ υ = ℒ ^ 2 + υ ^ 2 / 16 := by rfl

/-- Literal typeset (`e18`) spectral parameter `E² - e B₀ ℒ - (k² + m₀²)` (`GodelPDM1.tex:315`).
-/
def kgPdmLambdaLiteral (E e B₀ k m₀ ℒ : ℝ) : ℝ := E ^ 2 - e * B₀ * ℒ - (k ^ 2 + m₀ ^ 2)

theorem kgPdmLambdaLiteral_def (E e B₀ k m₀ ℒ : ℝ) :
    kgPdmLambdaLiteral E e B₀ k m₀ ℒ = E ^ 2 - e * B₀ * ℒ - (k ^ 2 + m₀ ^ 2) := by rfl

/-- **Local discrepancy counterexample (`GodelPDM1.tex:315`)**: literal `(e18)` drops
`- 2 Ω E ℒ` and differs from `kgSpectralLambda E Ω 0 0 k m₀ ℒ` at `B₀ = 0`. -/
theorem not_kgPdmLambdaLiteral_eq_kgSpectralLambda :
    ∃ E Ω e k m₀ ℒ : ℝ, kgPdmLambdaLiteral E e 0 k m₀ ℒ ≠ kgSpectralLambda E Ω 0 0 k m₀ ℒ := by
  refine ⟨1, 1, 0, 0, 0, 1, ?_⟩
  simp only [kgPdmLambdaLiteral_def, kgSpectralLambda_def]
  norm_num

/-- Exact specialization `(e17.1)` of `kgRadialODEReal` for `g(r) = A * r ^ υ` (`A ≠ 0`,
`r > 0`) using `kgLtildeSq` and repaired `kgSpectralLambda`. -/
theorem kgRadialODEReal_powerLaw (α Ω δ m₀ e φB k E : ℝ) (ℓ : ℤ) {A υ r : ℝ} (hA : A ≠ 0)
    (hr : 0 < r) (R : ℝ → ℝ) :
    let ℒ := kgIrrationalL α δ e φB k ℓ
    kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun _ ↦ 0) R r =
      deriv (deriv R) r + (-(kgLtildeSq ℒ υ - 1 / 4) / r ^ 2 - (Ω * E) ^ 2 * r ^ 2 +
        kgSpectralLambda E Ω 0 0 k m₀ ℒ) * R r := by
  simp only [kgRadialODEReal_apply, kgEffPotentialM_powerLaw hA hr, kgEffFreqSq_def,
    kgSpectralLambda_def, kgLtildeSq_def]
  field_simp [hr.ne']; ring

/-- Effective centrifugal index `ℒ̃ = √(ℒ² + υ² / 16)` (`e19`). -/
def kgPdmLtilde (ℒ υ : ℝ) : ℝ := Real.sqrt (kgLtildeSq ℒ υ)

theorem kgPdmLtilde_def (ℒ υ : ℝ) : kgPdmLtilde ℒ υ = Real.sqrt (ℒ ^ 2 + υ ^ 2 / 16) := by rfl

theorem kgPdmLtilde_nonneg (ℒ υ : ℝ) : 0 ≤ kgPdmLtilde ℒ υ := Real.sqrt_nonneg _

theorem kgPdmLtilde_sq (ℒ υ : ℝ) : kgPdmLtilde ℒ υ ^ 2 = kgLtildeSq ℒ υ :=
  Real.sq_sqrt (by rw [kgLtildeSq_def]; positivity)

theorem abs_le_kgPdmLtilde (ℒ υ : ℝ) : |ℒ| ≤ kgPdmLtilde ℒ υ := by
  rw [kgPdmLtilde_def, ← Real.sqrt_sq_eq_abs ℒ]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (υ / 4)])

/-- Power-law PDM radial combination `𝒩̀_+ = 2 n_r + ℒ̃ + ℒ + 1` (`e19.1`). -/
def kgPdmNPlus (n_r : ℕ) (ℒ υ : ℝ) : ℝ := 2 * (n_r : ℝ) + kgPdmLtilde ℒ υ + ℒ + 1

theorem kgPdmNPlus_def (n_r : ℕ) (ℒ υ : ℝ) :
    kgPdmNPlus n_r ℒ υ = 2 * (n_r : ℝ) + kgPdmLtilde ℒ υ + ℒ + 1 := by rfl

/-- Power-law PDM radial combination `𝒩̀_- = 2 n_r + ℒ̃ - ℒ + 1` (`e19.1`). -/
def kgPdmNMinus (n_r : ℕ) (ℒ υ : ℝ) : ℝ := 2 * (n_r : ℝ) + kgPdmLtilde ℒ υ - ℒ + 1

theorem kgPdmNMinus_def (n_r : ℕ) (ℒ υ : ℝ) :
    kgPdmNMinus n_r ℒ υ = 2 * (n_r : ℝ) + kgPdmLtilde ℒ υ - ℒ + 1 := by rfl

theorem one_le_kgPdmNPlus (n_r : ℕ) (ℒ υ : ℝ) : 1 ≤ kgPdmNPlus n_r ℒ υ := by
  rw [kgPdmNPlus_def]
  linarith [neg_le_abs ℒ, abs_le_kgPdmLtilde ℒ υ, Nat.cast_nonneg (α := ℝ) n_r]

theorem one_le_kgPdmNMinus (n_r : ℕ) (ℒ υ : ℝ) : 1 ≤ kgPdmNMinus n_r ℒ υ := by
  rw [kgPdmNMinus_def]
  linarith [le_abs_self ℒ, abs_le_kgPdmLtilde ℒ υ, Nat.cast_nonneg (α := ℝ) n_r]

theorem kgPdmNPlus_neg (n_r : ℕ) (ℒ υ : ℝ) : kgPdmNPlus n_r (-ℒ) υ = kgPdmNMinus n_r ℒ υ := by
  simp only [kgPdmNPlus_def, kgPdmNMinus_def, kgPdmLtilde_def, neg_sq]; ring

theorem kgPdmNMinus_neg (n_r : ℕ) (ℒ υ : ℝ) : kgPdmNMinus n_r (-ℒ) υ = kgPdmNPlus n_r ℒ υ := by
  simp only [kgPdmNPlus_def, kgPdmNMinus_def, kgPdmLtilde_def, neg_sq]; ring

/-- Repaired quantization equation (`e19`) for power-law PDM oscillators. -/
def kgPdmEqE19 (E Ω k m₀ υ : ℝ) (n_r : ℕ) (ℒ : ℝ) : Prop :=
  kgSpectralLambda E Ω 0 0 k m₀ ℒ = 2 * |Ω * E| * (2 * (n_r : ℝ) + kgPdmLtilde ℒ υ + 1)

theorem kgPdmEqE19_def (E Ω k m₀ υ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgPdmEqE19 E Ω k m₀ υ n_r ℒ = (kgSpectralLambda E Ω 0 0 k m₀ ℒ =
      2 * |Ω * E| * (2 * (n_r : ℝ) + kgPdmLtilde ℒ υ + 1)) := by rfl

@[simp]
theorem kgPdmEqE19_iff (E Ω k m₀ υ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgPdmEqE19 E Ω k m₀ υ n_r ℒ ↔ kgSpectralLambda E Ω 0 0 k m₀ ℒ =
      2 * |Ω * E| * (2 * (n_r : ℝ) + kgPdmLtilde ℒ υ + 1) := by rfl

/-- Laguerre eigenfunction solves the power-law PDM radial ODE (`e17.1`) on `0 < r`. -/
theorem kgPdmEigenfunction_ode (α Ω δ m₀ e φB k E : ℝ) (ℓ : ℤ) {A υ r : ℝ} (hA : A ≠ 0)
    (hr : 0 < r) (n_r : ℕ) (heig : kgPdmEqE19 E Ω k m₀ υ n_r (kgIrrationalL α δ e φB k ℓ)) :
    let ℒ := kgIrrationalL α δ e φB k ℓ
    kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun _ ↦ 0)
      (ODE.laguerreSturmFunction |Ω * E| (kgPdmLtilde ℒ υ) n_r) r = 0 := by
  intro ℒ
  rw [kgRadialODEReal_powerLaw α Ω δ m₀ e φB k E ℓ hA hr]
  have heig' : kgSpectralLambda E Ω 0 0 k m₀ ℒ =
      2 * |Ω * E| * (2 * (n_r : ℝ) + kgPdmLtilde ℒ υ + 1) := heig
  rw [heig']
  have hode := ODE.laguerreSturmFunction_ode |Ω * E| (kgPdmLtilde ℒ υ) n_r hr
  rw [sq_abs, kgPdmLtilde_sq] at hode
  linear_combination -hode

theorem kgPdmEigenfunction_formula {Ω E : ℝ} (hΩE : Ω * E ≠ 0) (ℒ υ : ℝ) (n_r : ℕ) :
    ∃ c > 0, ∀ r : ℝ, ODE.laguerreSturmFunction |Ω * E| (kgPdmLtilde ℒ υ) n_r r =
      c * r ^ (1 / 2 + kgPdmLtilde ℒ υ) * Real.exp (-(1 / 2) * |Ω * E| * r ^ 2) *
        (Polynomial.genLaguerre ℝ (kgPdmLtilde ℒ υ) n_r).eval (|Ω * E| * r ^ 2) :=
  ⟨_, sturm_const_pos |Ω * E| (kgPdmLtilde ℒ υ) (abs_pos.mpr hΩE)
    (by linarith [kgPdmLtilde_nonneg ℒ υ]) n_r,
    ODE.laguerreSturmFunction_def |Ω * E| (kgPdmLtilde ℒ υ) n_r⟩

theorem kgPdmEigenfunction_contDiffOn (Ω E ℒ υ : ℝ) (n_r : ℕ) :
    ContDiffOn ℝ ⊤ (ODE.laguerreSturmFunction |Ω * E| (kgPdmLtilde ℒ υ) n_r) (Set.Ioi (0 : ℝ)) :=
  ODE.contDiffOn_laguerreSturmFunction |Ω * E| (kgPdmLtilde ℒ υ) n_r

theorem kgPdmEigenfunction_tendsto_zero_right (Ω E ℒ υ : ℝ) (n_r : ℕ) :
    Tendsto (ODE.laguerreSturmFunction |Ω * E| (kgPdmLtilde ℒ υ) n_r) (𝓝[>] 0) (𝓝 0) :=
  ODE.tendsto_laguerreSturmFunction_zero_right |Ω * E| (by linarith [kgPdmLtilde_nonneg ℒ υ]) n_r

theorem kgPdmEigenfunction_tendsto_atTop {Ω E : ℝ} (hΩE : Ω * E ≠ 0) (ℒ υ : ℝ) (n_r : ℕ) :
    Tendsto (ODE.laguerreSturmFunction |Ω * E| (kgPdmLtilde ℒ υ) n_r) atTop (𝓝 0) :=
  ODE.tendsto_laguerreSturmFunction_atTop (abs_pos.mpr hΩE) (kgPdmLtilde ℒ υ) n_r

theorem kgPdmEigenfunction_integrableOn_mul {Ω E : ℝ} (hΩE : Ω * E ≠ 0) (ℒ υ : ℝ) (j k' : ℕ) :
    IntegrableOn (fun r : ℝ ↦ ODE.laguerreSturmFunction |Ω * E| (kgPdmLtilde ℒ υ) j r *
      ODE.laguerreSturmFunction |Ω * E| (kgPdmLtilde ℒ υ) k' r) (Set.Ioi 0) :=
  ODE.integrableOn_laguerreSturmFunction_mul (abs_pos.mpr hΩE)
    (by linarith [kgPdmLtilde_nonneg ℒ υ]) j k'

/-- `L²((0, ∞))` orthonormality of power-law PDM oscillator eigenfunctions (`Ω * E ≠ 0`). -/
theorem kgPdmEigenfunction_orthonormal {Ω E : ℝ} (hΩE : Ω * E ≠ 0) (ℒ υ : ℝ) (j k' : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), ODE.laguerreSturmFunction |Ω * E| (kgPdmLtilde ℒ υ) j r *
      ODE.laguerreSturmFunction |Ω * E| (kgPdmLtilde ℒ υ) k' r = if j = k' then 1 else 0 :=
  ODE.integral_laguerreSturmFunction_mul (abs_pos.mpr hΩE)
    (by linarith [kgPdmLtilde_nonneg ℒ υ]) j k'

/-- Full 4D separated solution `(e8)` + `(e9)` built from the power-law PDM eigenfunction
(`e19`). -/
theorem kgOperatorE8Repaired_powerLaw_eigenfunction {α Ω δ m₀ e φB k E A : ℝ}
    (hα : α ≠ 0) (hA : 0 < A) (ℓ : ℤ) (υ : ℝ) (n_r : ℕ)
    {x : EuclideanSpace ℝ (Fin 4)} (hr : 0 < x 1)
    (heig : kgPdmEqE19 E Ω k m₀ υ n_r (kgIrrationalL α δ e φB k ℓ)) :
    let ℒ := kgIrrationalL α δ e φB k ℓ
    kgOperatorE8Repaired α Ω δ m₀ e (kgVectorPotential α 0 φB)
        (fun s ↦ A * s ^ υ) (fun _ ↦ 0)
      (kgSeparatedAnsatz E k ℓ
        (fun r ↦ (ODE.laguerreSturmFunction |Ω * E| (kgPdmLtilde ℒ υ) n_r r : ℂ))) x = 0 :=
  separatedAnsatz_laguerre_eq_zero hα ℓ n_r hr
    (mul_pos hA (Real.rpow_pos_of_pos hr υ))
    (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hr.ne'))
    (kgPdmEigenfunction_ode α Ω δ m₀ e φB k E ℓ hA.ne' hr n_r heig)

/-- Power-law PDM branch `E_{+,1}` (`e20`). -/
def kgPdmEPlusBranch1 (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) : ℝ :=
  |Ω| * kgPdmNPlus n_r ℒ υ + Real.sqrt (Ω ^ 2 * kgPdmNPlus n_r ℒ υ ^ 2 + m₀ ^ 2 + k ^ 2)

theorem kgPdmEPlusBranch1_def (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEPlusBranch1 Ω m₀ k n_r υ ℒ = |Ω| * kgPdmNPlus n_r ℒ υ +
      Real.sqrt (Ω ^ 2 * kgPdmNPlus n_r ℒ υ ^ 2 + m₀ ^ 2 + k ^ 2) := by rfl

/-- Power-law PDM branch `E_{-,1}` (`e20`). -/
def kgPdmEMinusBranch1 (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) : ℝ :=
  -|Ω| * kgPdmNPlus n_r ℒ υ - Real.sqrt (Ω ^ 2 * kgPdmNPlus n_r ℒ υ ^ 2 + m₀ ^ 2 + k ^ 2)

theorem kgPdmEMinusBranch1_def (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEMinusBranch1 Ω m₀ k n_r υ ℒ = -|Ω| * kgPdmNPlus n_r ℒ υ -
      Real.sqrt (Ω ^ 2 * kgPdmNPlus n_r ℒ υ ^ 2 + m₀ ^ 2 + k ^ 2) := by rfl

/-- Power-law PDM branch `E_{+,2}` (`e21`). -/
def kgPdmEPlusBranch2 (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) : ℝ :=
  |Ω| * kgPdmNMinus n_r ℒ υ + Real.sqrt (Ω ^ 2 * kgPdmNMinus n_r ℒ υ ^ 2 + m₀ ^ 2 + k ^ 2)

theorem kgPdmEPlusBranch2_def (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEPlusBranch2 Ω m₀ k n_r υ ℒ = |Ω| * kgPdmNMinus n_r ℒ υ +
      Real.sqrt (Ω ^ 2 * kgPdmNMinus n_r ℒ υ ^ 2 + m₀ ^ 2 + k ^ 2) := by rfl

/-- Power-law PDM branch `E_{-,2}` (`e21`). -/
def kgPdmEMinusBranch2 (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) : ℝ :=
  -|Ω| * kgPdmNMinus n_r ℒ υ - Real.sqrt (Ω ^ 2 * kgPdmNMinus n_r ℒ υ ^ 2 + m₀ ^ 2 + k ^ 2)

theorem kgPdmEMinusBranch2_def (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEMinusBranch2 Ω m₀ k n_r υ ℒ = -|Ω| * kgPdmNMinus n_r ℒ υ -
      Real.sqrt (Ω ^ 2 * kgPdmNMinus n_r ℒ υ ^ 2 + m₀ ^ 2 + k ^ 2) := by rfl

/-- Positive-vorticity power-law PDM branch `E_{+,Ω_+} = E_{+,1}` (`e21.2`). -/
def kgPdmEPlusOmegaPlus (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) : ℝ :=
  kgPdmEPlusBranch1 Ω m₀ k n_r υ ℒ

theorem kgPdmEPlusOmegaPlus_def (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEPlusOmegaPlus Ω m₀ k n_r υ ℒ = kgPdmEPlusBranch1 Ω m₀ k n_r υ ℒ := by rfl

/-- Positive-vorticity power-law PDM branch `E_{-,Ω_+} = E_{-,2}` (`e21.2`). -/
def kgPdmEMinusOmegaPlus (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) : ℝ :=
  kgPdmEMinusBranch2 Ω m₀ k n_r υ ℒ

theorem kgPdmEMinusOmegaPlus_def (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEMinusOmegaPlus Ω m₀ k n_r υ ℒ = kgPdmEMinusBranch2 Ω m₀ k n_r υ ℒ := by rfl

/-- Negative-vorticity power-law PDM branch `E_{+,Ω_-} = E_{+,2}` (`e21.3`). -/
def kgPdmEPlusOmegaMinus (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) : ℝ :=
  kgPdmEPlusBranch2 Ω m₀ k n_r υ ℒ

theorem kgPdmEPlusOmegaMinus_def (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEPlusOmegaMinus Ω m₀ k n_r υ ℒ = kgPdmEPlusBranch2 Ω m₀ k n_r υ ℒ := by rfl

/-- Negative-vorticity power-law PDM branch `E_{-,Ω_-} = E_{-,1}` (`e21.3`). -/
def kgPdmEMinusOmegaMinus (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) : ℝ :=
  kgPdmEMinusBranch1 Ω m₀ k n_r υ ℒ

theorem kgPdmEMinusOmegaMinus_def (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEMinusOmegaMinus Ω m₀ k n_r υ ℒ = kgPdmEMinusBranch1 Ω m₀ k n_r υ ℒ := by rfl

theorem kgPdmEPlusOmegaPlus_solves_e19 (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEqE19 (kgPdmEPlusOmegaPlus Ω m₀ k n_r υ ℒ) |Ω| k m₀ υ n_r ℒ := by
  have hN := le_trans zero_le_one (one_le_kgPdmNPlus n_r ℒ υ)
  obtain ⟨hnn, heq⟩ := quad_root_pos_solves Ω m₀ k hN
  rw [kgPdmEqE19_iff, kgSpectralLambda_def, kgPdmEPlusOmegaPlus_def, kgPdmEPlusBranch1_def,
    abs_of_nonneg (mul_nonneg (abs_nonneg Ω) hnn)]
  rw [kgPdmNPlus_def] at heq ⊢; linear_combination heq

theorem kgPdmEMinusOmegaPlus_solves_e19 (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEqE19 (kgPdmEMinusOmegaPlus Ω m₀ k n_r υ ℒ) |Ω| k m₀ υ n_r ℒ := by
  have hN := le_trans zero_le_one (one_le_kgPdmNMinus n_r ℒ υ)
  obtain ⟨hnp, heq⟩ := quad_root_neg_solves Ω m₀ k hN
  rw [kgPdmEqE19_iff, kgSpectralLambda_def, kgPdmEMinusOmegaPlus_def, kgPdmEMinusBranch2_def,
    abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg Ω) hnp)]
  rw [kgPdmNMinus_def] at heq ⊢; linear_combination heq

theorem kgPdmEPlusOmegaMinus_solves_e19 (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEqE19 (kgPdmEPlusOmegaMinus Ω m₀ k n_r υ ℒ) (-|Ω|) k m₀ υ n_r ℒ := by
  have h := kgPdmEPlusOmegaPlus_solves_e19 (-Ω) m₀ k n_r υ (-ℒ)
  simpa only [kgPdmEqE19_iff, kgSpectralLambda_def, kgPdmEPlusOmegaPlus_def,
    kgPdmEPlusBranch1_def, kgPdmEPlusOmegaMinus_def, kgPdmEPlusBranch2_def, kgPdmNPlus_neg,
    kgPdmLtilde_def, abs_neg, neg_sq, mul_zero, zero_div, add_zero, mul_neg, neg_mul,
    neg_neg] using h

theorem kgPdmEMinusOmegaMinus_solves_e19 (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEqE19 (kgPdmEMinusOmegaMinus Ω m₀ k n_r υ ℒ) (-|Ω|) k m₀ υ n_r ℒ := by
  have h := kgPdmEMinusOmegaPlus_solves_e19 (-Ω) m₀ k n_r υ (-ℒ)
  simpa only [kgPdmEqE19_iff, kgSpectralLambda_def, kgPdmEMinusOmegaPlus_def,
    kgPdmEMinusBranch2_def, kgPdmEMinusOmegaMinus_def, kgPdmEMinusBranch1_def, kgPdmNMinus_neg,
    kgPdmLtilde_def, abs_neg, neg_sq, mul_zero, zero_div, add_zero, mul_neg, neg_mul,
    neg_neg] using h

theorem kgPdmEqE19_iff_branches_of_omega_nonneg {E Ω k m₀ : ℝ} (hkm : 0 < k ^ 2 + m₀ ^ 2)
    (hΩ : 0 ≤ Ω) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEqE19 E Ω k m₀ υ n_r ℒ ↔
      E = kgPdmEPlusOmegaPlus Ω m₀ k n_r υ ℒ ∨ E = kgPdmEMinusOmegaPlus Ω m₀ k n_r υ ℒ := by
  rw [kgPdmEqE19_iff, kgSpectralLambda_def, kgPdmEPlusOmegaPlus_def, kgPdmEPlusBranch1_def,
    kgPdmEMinusOmegaPlus_def, kgPdmEMinusBranch2_def, kgPdmNPlus_def, kgPdmNMinus_def,
    show 2 * (Ω * E + 0 * 0 / 2) * ℒ = 2 * ℒ * Ω * E by ring]
  exact gen_e15_2_iff_branches_nonneg n_r (abs_le_kgPdmLtilde ℒ υ) hkm hΩ

theorem kgPdmEqE19_iff_branches_of_omega_nonpos {E Ω k m₀ : ℝ} (hkm : 0 < k ^ 2 + m₀ ^ 2)
    (hΩ : Ω ≤ 0) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEqE19 E Ω k m₀ υ n_r ℒ ↔
      E = kgPdmEPlusOmegaMinus Ω m₀ k n_r υ ℒ ∨ E = kgPdmEMinusOmegaMinus Ω m₀ k n_r υ ℒ := by
  rw [kgPdmEqE19_iff, kgSpectralLambda_def, kgPdmEPlusOmegaMinus_def, kgPdmEPlusBranch2_def,
    kgPdmEMinusOmegaMinus_def, kgPdmEMinusBranch1_def, kgPdmNPlus_def, kgPdmNMinus_def,
    show 2 * (Ω * E + 0 * 0 / 2) * ℒ = 2 * ℒ * Ω * E by ring]
  exact gen_e15_2_iff_branches_nonpos n_r (abs_le_kgPdmLtilde ℒ υ) hkm hΩ

/-- Vorticity-energy correlation between `E_{+,Ω_+}` and `E_{+,Ω_-}` for power-law PDM. -/
theorem kgPdmEPlusOmegaPlus_neg_L (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEPlusOmegaPlus Ω m₀ k n_r υ (-ℒ) = kgPdmEPlusOmegaMinus Ω m₀ k n_r υ ℒ := by
  simp only [kgPdmEPlusOmegaPlus_def, kgPdmEPlusBranch1_def, kgPdmEPlusOmegaMinus_def,
    kgPdmEPlusBranch2_def, kgPdmNPlus_neg]

/-- Vorticity-energy correlation between `E_{-,Ω_+}` and `E_{-,Ω_-}` for power-law PDM. -/
theorem kgPdmEMinusOmegaPlus_neg_L (Ω m₀ k : ℝ) (n_r : ℕ) (υ ℒ : ℝ) :
    kgPdmEMinusOmegaPlus Ω m₀ k n_r υ (-ℒ) = kgPdmEMinusOmegaMinus Ω m₀ k n_r υ ℒ := by
  simp only [kgPdmEMinusOmegaPlus_def, kgPdmEMinusBranch2_def, kgPdmEMinusOmegaMinus_def,
    kgPdmEMinusBranch1_def, kgPdmNMinus_neg]

private lemma kgPdmLtilde_abs_sub_lt {υ ℒ₁ ℒ₂ : ℝ} (hυ : υ ≠ 0) (hlt : ℒ₁ < ℒ₂) :
    |kgPdmLtilde ℒ₁ υ - kgPdmLtilde ℒ₂ υ| < ℒ₂ - ℒ₁ := by
  have hυ2 : 0 < υ ^ 2 / 16 := div_pos (sq_pos_of_ne_zero hυ) (by norm_num)
  have h1 : |ℒ₁| < kgPdmLtilde ℒ₁ υ := by
    rw [kgPdmLtilde_def, ← Real.sqrt_sq_eq_abs ℒ₁]
    exact Real.sqrt_lt_sqrt (sq_nonneg ℒ₁) (by linarith)
  have h2 : |ℒ₂| < kgPdmLtilde ℒ₂ υ := by
    rw [kgPdmLtilde_def, ← Real.sqrt_sq_eq_abs ℒ₂]
    exact Real.sqrt_lt_sqrt (sq_nonneg ℒ₂) (by linarith)
  have hsum_pos : 0 < kgPdmLtilde ℒ₁ υ + kgPdmLtilde ℒ₂ υ := by
    linarith [abs_nonneg ℒ₁, abs_nonneg ℒ₂]
  have hdiff : (kgPdmLtilde ℒ₁ υ - kgPdmLtilde ℒ₂ υ) * (kgPdmLtilde ℒ₁ υ + kgPdmLtilde ℒ₂ υ) =
      (ℒ₁ - ℒ₂) * (ℒ₁ + ℒ₂) := by
    have hs1 := kgPdmLtilde_sq ℒ₁ υ
    have hs2 := kgPdmLtilde_sq ℒ₂ υ
    rw [kgLtildeSq_def] at hs1 hs2; linear_combination hs1 - hs2
  have hmul : |kgPdmLtilde ℒ₁ υ - kgPdmLtilde ℒ₂ υ| * (kgPdmLtilde ℒ₁ υ + kgPdmLtilde ℒ₂ υ) <
      (ℒ₂ - ℒ₁) * (kgPdmLtilde ℒ₁ υ + kgPdmLtilde ℒ₂ υ) := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff, abs_mul,
      show |ℒ₁ - ℒ₂| = ℒ₂ - ℒ₁ from abs_sub_comm ℒ₁ ℒ₂ ▸ abs_of_pos (sub_pos.mpr hlt),
      abs_of_pos hsum_pos]
    exact mul_lt_mul_of_pos_left ((abs_add_le ℒ₁ ℒ₂).trans_lt (add_lt_add h1 h2))
      (sub_pos.mpr hlt)
  exact lt_of_mul_lt_mul_right hmul hsum_pos.le

/-- **STAD lifting (`𝒩̀_+`)**: for `υ ≠ 0`, `ℒ ↦ kgPdmNPlus n_r ℒ υ` is strictly increasing. -/
theorem kgPdmNPlus_strictMono (n_r : ℕ) {υ : ℝ} (hυ : υ ≠ 0) :
    StrictMono (fun ℒ ↦ kgPdmNPlus n_r ℒ υ) := fun ℒ₁ ℒ₂ hlt ↦ by
  have h := (abs_lt.mp (kgPdmLtilde_abs_sub_lt hυ hlt)).2
  simp only [kgPdmNPlus_def]; linarith

/-- **STAD lifting (`𝒩̀_-`)**: for `υ ≠ 0`, `ℒ ↦ kgPdmNMinus n_r ℒ υ` is strictly decreasing. -/
theorem kgPdmNMinus_strictAnti (n_r : ℕ) {υ : ℝ} (hυ : υ ≠ 0) :
    StrictAnti (fun ℒ ↦ kgPdmNMinus n_r ℒ υ) := fun ℒ₁ ℒ₂ hlt ↦ by
  have h := (abs_lt.mp (kgPdmLtilde_abs_sub_lt hυ hlt)).1
  simp only [kgPdmNMinus_def]; linarith

theorem kgPdmEPlusOmegaPlus_strictMono {Ω : ℝ} (hΩ : Ω ≠ 0) (m₀ k : ℝ) (n_r : ℕ) {υ : ℝ}
    (hυ : υ ≠ 0) : StrictMono (fun ℒ ↦ kgPdmEPlusOmegaPlus Ω m₀ k n_r υ ℒ) := fun ℒ₁ ℒ₂ hlt ↦
  gen_branch_plus_strictMonoOn Ω m₀ k hΩ (one_le_kgPdmNPlus n_r ℒ₁ υ |>.trans' zero_le_one)
    (one_le_kgPdmNPlus n_r ℒ₂ υ |>.trans' zero_le_one) (kgPdmNPlus_strictMono n_r hυ hlt)

theorem kgPdmEMinusOmegaMinus_strictAnti {Ω : ℝ} (hΩ : Ω ≠ 0) (m₀ k : ℝ) (n_r : ℕ) {υ : ℝ}
    (hυ : υ ≠ 0) : StrictAnti (fun ℒ ↦ kgPdmEMinusOmegaMinus Ω m₀ k n_r υ ℒ) := fun ℒ₁ ℒ₂ hlt ↦
  gen_branch_minus_strictAntiOn Ω m₀ k hΩ (one_le_kgPdmNPlus n_r ℒ₁ υ |>.trans' zero_le_one)
    (one_le_kgPdmNPlus n_r ℒ₂ υ |>.trans' zero_le_one) (kgPdmNPlus_strictMono n_r hυ hlt)

theorem kgPdmEPlusOmegaMinus_strictAnti {Ω : ℝ} (hΩ : Ω ≠ 0) (m₀ k : ℝ) (n_r : ℕ) {υ : ℝ}
    (hυ : υ ≠ 0) : StrictAnti (fun ℒ ↦ kgPdmEPlusOmegaMinus Ω m₀ k n_r υ ℒ) := fun ℒ₁ ℒ₂ hlt ↦
  gen_branch_plus_strictMonoOn Ω m₀ k hΩ (one_le_kgPdmNMinus n_r ℒ₂ υ |>.trans' zero_le_one)
    (one_le_kgPdmNMinus n_r ℒ₁ υ |>.trans' zero_le_one) (kgPdmNMinus_strictAnti n_r hυ hlt)

theorem kgPdmEMinusOmegaPlus_strictMono {Ω : ℝ} (hΩ : Ω ≠ 0) (m₀ k : ℝ) (n_r : ℕ) {υ : ℝ}
    (hυ : υ ≠ 0) : StrictMono (fun ℒ ↦ kgPdmEMinusOmegaPlus Ω m₀ k n_r υ ℒ) := fun ℒ₁ ℒ₂ hlt ↦
  gen_branch_minus_strictAntiOn Ω m₀ k hΩ (one_le_kgPdmNMinus n_r ℒ₂ υ |>.trans' zero_le_one)
    (one_le_kgPdmNMinus n_r ℒ₁ υ |>.trans' zero_le_one) (kgPdmNMinus_strictAnti n_r hυ hlt)

/-- Distinct `ℒ₁ ≠ ℒ₂` yield distinct energies across all four power-law PDM branches (`Ω ≠ 0`,
`υ ≠ 0`), lifting all STAD degeneracies (`L375`). -/
theorem kgPdmEnergy_ne_of_ne {Ω : ℝ} (hΩ : Ω ≠ 0) (m₀ k : ℝ) (n_r : ℕ) {υ ℒ₁ ℒ₂ : ℝ}
    (hυ : υ ≠ 0) (hne : ℒ₁ ≠ ℒ₂) :
    kgPdmEPlusOmegaPlus Ω m₀ k n_r υ ℒ₁ ≠ kgPdmEPlusOmegaPlus Ω m₀ k n_r υ ℒ₂ ∧
    kgPdmEMinusOmegaPlus Ω m₀ k n_r υ ℒ₁ ≠ kgPdmEMinusOmegaPlus Ω m₀ k n_r υ ℒ₂ ∧
    kgPdmEPlusOmegaMinus Ω m₀ k n_r υ ℒ₁ ≠ kgPdmEPlusOmegaMinus Ω m₀ k n_r υ ℒ₂ ∧
    kgPdmEMinusOmegaMinus Ω m₀ k n_r υ ℒ₁ ≠ kgPdmEMinusOmegaMinus Ω m₀ k n_r υ ℒ₂ :=
  ⟨(kgPdmEPlusOmegaPlus_strictMono hΩ m₀ k n_r hυ).injective.ne hne,
   (kgPdmEMinusOmegaPlus_strictMono hΩ m₀ k n_r hυ).injective.ne hne,
   (kgPdmEPlusOmegaMinus_strictAnti hΩ m₀ k n_r hυ).injective.ne hne,
   (kgPdmEMinusOmegaMinus_strictAnti hΩ m₀ k n_r hυ).injective.ne hne⟩

/-! ### 3. Section 3.2 — Non-Rotating Exponential PDM KG Oscillators (`e21.1`–`e28.1`) -/

/-- Effective PDM potential `M(r) = ξ² r² + 2 ξ` for `g(r) = exp(2 ξ r²)` when `r ≠ 0`
(`L379-380`). -/
theorem kgEffPotentialM_expQuad (ξ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    kgEffPotentialM (fun s ↦ Real.exp (2 * ξ * s ^ 2)) r = ξ ^ 2 * r ^ 2 + 2 * ξ := by
  have hd1 : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (2 * ξ * t ^ 2))
      (4 * ξ * s * Real.exp (2 * ξ * s ^ 2)) s := fun s ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ 2 * ξ * t ^ 2) (4 * ξ * s) s :=
      ((hasDerivAt_pow 2 s).const_mul (2 * ξ)).congr_deriv (by ring)
    exact (hq.exp).congr_deriv (by ring)
  have hev : deriv (fun t : ℝ ↦ Real.exp (2 * ξ * t ^ 2)) =
      fun t : ℝ ↦ 4 * ξ * t * Real.exp (2 * ξ * t ^ 2) := funext fun s ↦ (hd1 s).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ 4 * ξ * t * Real.exp (2 * ξ * t ^ 2))
      ((4 * ξ + 16 * ξ ^ 2 * r ^ 2) * Real.exp (2 * ξ * r ^ 2)) r := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 4 * ξ * t) (4 * ξ) r := by
      simpa using (hasDerivAt_id r).const_mul (4 * ξ)
    exact (hlin.mul (hd1 r)).congr_deriv (by ring)
  have h2 : deriv (deriv (fun t : ℝ ↦ Real.exp (2 * ξ * t ^ 2))) r =
      (4 * ξ + 16 * ξ ^ 2 * r ^ 2) * Real.exp (2 * ξ * r ^ 2) := by
    rw [hev]; exact hd2.deriv
  have hexp_ne : Real.exp (2 * ξ * r ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [kgEffPotentialM_apply, (hd1 r).deriv, h2]
  field_simp [hr, hexp_ne]; ring

/-- Effective non-rotating exponential PDM frequency `Ω̃ = √((e B₀ / 2)² + ξ²)` (`e21.1`). -/
def kgNonrotEffFreq (e B₀ ξ : ℝ) : ℝ := Real.sqrt ((e * B₀ / 2) ^ 2 + ξ ^ 2)

theorem kgNonrotEffFreq_def (e B₀ ξ : ℝ) :
    kgNonrotEffFreq e B₀ ξ = Real.sqrt ((e * B₀ / 2) ^ 2 + ξ ^ 2) := by rfl

theorem kgNonrotEffFreq_sq (e B₀ ξ : ℝ) :
    kgNonrotEffFreq e B₀ ξ ^ 2 = (e * B₀ / 2) ^ 2 + ξ ^ 2 := Real.sq_sqrt (by positivity)

theorem kgNonrotEffFreq_pos {e B₀ ξ : ℝ} (h : e * B₀ ≠ 0 ∨ ξ ≠ 0) :
    0 < kgNonrotEffFreq e B₀ ξ := by
  rw [kgNonrotEffFreq_def, Real.sqrt_pos]
  rcases h with h1 | h2
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (div_ne_zero h1 two_ne_zero)) (sq_nonneg ξ)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg (e * B₀ / 2)) (sq_pos_of_ne_zero h2)

/-- Effective spectral parameter `λ̃ = E² - e B₀ ℒ - (k² + m₀² + 2 ξ)` (`e23`). -/
def kgNonrotLambda (E e B₀ k m₀ ξ ℒ : ℝ) : ℝ := E ^ 2 - e * B₀ * ℒ - (k ^ 2 + m₀ ^ 2 + 2 * ξ)

theorem kgNonrotLambda_def (E e B₀ k m₀ ξ ℒ : ℝ) :
    kgNonrotLambda E e B₀ k m₀ ξ ℒ = E ^ 2 - e * B₀ * ℒ - (k ^ 2 + m₀ ^ 2 + 2 * ξ) := by rfl

/-- Exact specialization `(e21.1)` of `kgRadialODEReal` at `Ω = 0`, `S = 0`, `g(r) = exp(2 ξ r²)`.
-/
theorem kgRadialODEReal_nonrotExp (α δ m₀ e B₀ φB k E : ℝ) (ℓ : ℤ) (ξ : ℝ) (R : ℝ → ℝ)
    {r : ℝ} (hr : r ≠ 0) :
    let ℒ := kgIrrationalL α δ e φB k ℓ
    kgRadialODEReal α 0 δ m₀ e B₀ φB k E ℓ (fun s ↦ Real.exp (2 * ξ * s ^ 2)) (fun _ ↦ 0) R r =
      deriv (deriv R) r + (-(ℒ ^ 2 - 1 / 4) / r ^ 2 - (kgNonrotEffFreq e B₀ ξ) ^ 2 * r ^ 2 +
        kgNonrotLambda E e B₀ k m₀ ξ ℒ) * R r := by
  simp only [kgRadialODEReal_apply, kgEffPotentialM_expQuad ξ hr, kgEffFreqSq_def,
    kgSpectralLambda_def, kgNonrotEffFreq_sq, kgNonrotLambda_def]
  ring

/-- Non-rotating exponential PDM quantization condition (`e23`). -/
def kgNonrotEqE23 (E e B₀ k m₀ ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) : Prop :=
  kgNonrotLambda E e B₀ k m₀ ξ ℒ = 2 * kgNonrotEffFreq e B₀ ξ * (2 * (n_r : ℝ) + |ℒ| + 1)

theorem kgNonrotEqE23_def (E e B₀ k m₀ ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgNonrotEqE23 E e B₀ k m₀ ξ n_r ℒ = (kgNonrotLambda E e B₀ k m₀ ξ ℒ =
      2 * kgNonrotEffFreq e B₀ ξ * (2 * (n_r : ℝ) + |ℒ| + 1)) := by rfl

@[simp]
theorem kgNonrotEqE23_iff (E e B₀ k m₀ ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgNonrotEqE23 E e B₀ k m₀ ξ n_r ℒ ↔ kgNonrotLambda E e B₀ k m₀ ξ ℒ =
      2 * kgNonrotEffFreq e B₀ ξ * (2 * (n_r : ℝ) + |ℒ| + 1) := by rfl

/-- Laguerre eigenfunction `(24)` solves `(e21.1)` on `0 < r` when `(e23)` holds. -/
theorem kgNonrotEigenfunction_ode (α δ m₀ e B₀ φB k E : ℝ) (ℓ : ℤ) (ξ : ℝ) (n_r : ℕ)
    {r : ℝ} (hr : 0 < r) (heig : kgNonrotEqE23 E e B₀ k m₀ ξ n_r (kgIrrationalL α δ e φB k ℓ)) :
    let ℒ := kgIrrationalL α δ e φB k ℓ
    kgRadialODEReal α 0 δ m₀ e B₀ φB k E ℓ (fun s ↦ Real.exp (2 * ξ * s ^ 2)) (fun _ ↦ 0)
      (ODE.laguerreSturmFunction (kgNonrotEffFreq e B₀ ξ) |ℒ| n_r) r = 0 := by
  intro ℒ
  rw [kgRadialODEReal_nonrotExp α δ m₀ e B₀ φB k E ℓ ξ _ hr.ne']
  have heig' : kgNonrotLambda E e B₀ k m₀ ξ ℒ =
      2 * kgNonrotEffFreq e B₀ ξ * (2 * (n_r : ℝ) + |ℒ| + 1) := heig
  rw [heig']
  have hode := ODE.laguerreSturmFunction_ode (kgNonrotEffFreq e B₀ ξ) |ℒ| n_r hr
  rw [sq_abs] at hode
  linear_combination -hode

theorem kgNonrotEigenfunction_formula {e B₀ ξ : ℝ} (hΩ : 0 < kgNonrotEffFreq e B₀ ξ) (ℒ : ℝ)
    (n_r : ℕ) :
    ∃ c > 0, ∀ r : ℝ, ODE.laguerreSturmFunction (kgNonrotEffFreq e B₀ ξ) |ℒ| n_r r =
      c * r ^ (1 / 2 + |ℒ|) * Real.exp (-(1 / 2) * kgNonrotEffFreq e B₀ ξ * r ^ 2) *
        (Polynomial.genLaguerre ℝ |ℒ| n_r).eval (kgNonrotEffFreq e B₀ ξ * r ^ 2) :=
  ⟨_, sturm_const_pos (kgNonrotEffFreq e B₀ ξ) |ℒ| hΩ (by linarith [abs_nonneg ℒ]) n_r,
    ODE.laguerreSturmFunction_def (kgNonrotEffFreq e B₀ ξ) |ℒ| n_r⟩

theorem kgNonrotEigenfunction_contDiffOn (e B₀ ξ ℒ : ℝ) (n_r : ℕ) :
    ContDiffOn ℝ ⊤ (ODE.laguerreSturmFunction (kgNonrotEffFreq e B₀ ξ) |ℒ| n_r)
      (Set.Ioi (0 : ℝ)) :=
  ODE.contDiffOn_laguerreSturmFunction (kgNonrotEffFreq e B₀ ξ) |ℒ| n_r

theorem kgNonrotEigenfunction_tendsto_zero_right (e B₀ ξ ℒ : ℝ) (n_r : ℕ) :
    Tendsto (ODE.laguerreSturmFunction (kgNonrotEffFreq e B₀ ξ) |ℒ| n_r) (𝓝[>] 0) (𝓝 0) :=
  ODE.tendsto_laguerreSturmFunction_zero_right (kgNonrotEffFreq e B₀ ξ)
    (by linarith [abs_nonneg ℒ]) n_r

theorem kgNonrotEigenfunction_tendsto_atTop {e B₀ ξ : ℝ} (hΩ : 0 < kgNonrotEffFreq e B₀ ξ)
    (ℒ : ℝ) (n_r : ℕ) :
    Tendsto (ODE.laguerreSturmFunction (kgNonrotEffFreq e B₀ ξ) |ℒ| n_r) atTop (𝓝 0) :=
  ODE.tendsto_laguerreSturmFunction_atTop hΩ |ℒ| n_r

theorem kgNonrotEigenfunction_integrableOn_mul {e B₀ ξ : ℝ} (hΩ : 0 < kgNonrotEffFreq e B₀ ξ)
    (ℒ : ℝ) (j k' : ℕ) :
    IntegrableOn (fun r : ℝ ↦ ODE.laguerreSturmFunction (kgNonrotEffFreq e B₀ ξ) |ℒ| j r *
      ODE.laguerreSturmFunction (kgNonrotEffFreq e B₀ ξ) |ℒ| k' r) (Set.Ioi 0) :=
  ODE.integrableOn_laguerreSturmFunction_mul hΩ (by linarith [abs_nonneg ℒ]) j k'

/-- `L²((0, ∞))` orthonormality of non-rotating exponential PDM eigenfunctions. -/
theorem kgNonrotEigenfunction_orthonormal {e B₀ ξ : ℝ} (hΩ : 0 < kgNonrotEffFreq e B₀ ξ)
    (ℒ : ℝ) (j k' : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), ODE.laguerreSturmFunction (kgNonrotEffFreq e B₀ ξ) |ℒ| j r *
      ODE.laguerreSturmFunction (kgNonrotEffFreq e B₀ ξ) |ℒ| k' r = if j = k' then 1 else 0 :=
  ODE.integral_laguerreSturmFunction_mul hΩ (by linarith [abs_nonneg ℒ]) j k'

/-- Full 4D separated solution `(e8)` + `(e9)` built from the non-rotating exponential PDM
eigenfunction (`24`). -/
theorem kgOperatorE8Repaired_nonrot_eigenfunction {α δ m₀ e B₀ φB k E : ℝ}
    (hα : α ≠ 0) (ℓ : ℤ) (ξ : ℝ) (n_r : ℕ) {x : EuclideanSpace ℝ (Fin 4)} (hr : 0 < x 1)
    (heig : kgNonrotEqE23 E e B₀ k m₀ ξ n_r (kgIrrationalL α δ e φB k ℓ)) :
    let ℒ := kgIrrationalL α δ e φB k ℓ
    kgOperatorE8Repaired α 0 δ m₀ e (kgVectorPotential α B₀ φB)
        (fun s ↦ Real.exp (2 * ξ * s ^ 2)) (fun _ ↦ 0)
      (kgSeparatedAnsatz E k ℓ
        (fun r ↦ (ODE.laguerreSturmFunction (kgNonrotEffFreq e B₀ ξ) |ℒ| n_r r : ℂ))) x = 0 :=
  separatedAnsatz_laguerre_eq_zero hα ℓ n_r hr (Real.exp_pos _)
    (by fun_prop : ContDiff ℝ 2 (fun s ↦ Real.exp (2 * ξ * s ^ 2))).contDiffAt
    (kgNonrotEigenfunction_ode α δ m₀ e B₀ φB k E ℓ ξ n_r hr heig)

/-- Factorized frequency identity `2 Ω̃ = |e| B₀ √(1 + 4 ξ² / (e² B₀²))` (`24`). -/
theorem two_mul_kgNonrotEffFreq {e B₀ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (ξ : ℝ) :
    2 * kgNonrotEffFreq e B₀ ξ = |e| * B₀ * Real.sqrt (1 + 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2)) := by
  have hne : e ^ 2 * B₀ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 he) (pow_ne_zero 2 hB₀.ne')
  have hsq : (2 * kgNonrotEffFreq e B₀ ξ) ^ 2 =
      (|e| * B₀ * Real.sqrt (1 + 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2))) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, kgNonrotEffFreq_sq, sq_abs, Real.sq_sqrt (by positivity)]
    field_simp [hne]; ring
  exact (sq_eq_sq₀ (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) (by positivity)).mp hsq

/-- Charge-energy radial quantum combination `𝒩̃_+` (`e26`). -/
def kgChargeNPlus (e B₀ ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ :=
  Real.sqrt (1 + 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2)) * (2 * (n_r : ℝ) + |ℒ| + 1) + ℒ

theorem kgChargeNPlus_def (e B₀ ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgChargeNPlus e B₀ ξ n_r ℒ =
      Real.sqrt (1 + 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2)) * (2 * (n_r : ℝ) + |ℒ| + 1) + ℒ := by rfl

/-- Charge-energy radial quantum combination `𝒩̃_-` (`e26`). -/
def kgChargeNMinus (e B₀ ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ :=
  Real.sqrt (1 + 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2)) * (2 * (n_r : ℝ) + |ℒ| + 1) - ℒ

theorem kgChargeNMinus_def (e B₀ ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgChargeNMinus e B₀ ξ n_r ℒ =
      Real.sqrt (1 + 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2)) * (2 * (n_r : ℝ) + |ℒ| + 1) - ℒ := by rfl

theorem one_le_kgChargeNPlus (e B₀ ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) : 1 ≤ kgChargeNPlus e B₀ ξ n_r ℒ := by
  have h0 : 0 ≤ 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2) := by positivity
  have hsq : 1 ≤ Real.sqrt (1 + 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2)) :=
    Real.one_le_sqrt.mpr (by linarith)
  have h1 : 1 + |ℒ| ≤ 2 * (n_r : ℝ) + |ℒ| + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n_r]
  have h2 : 1 + |ℒ| ≤ Real.sqrt (1 + 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2)) *
      (2 * (n_r : ℝ) + |ℒ| + 1) := le_trans h1 (le_mul_of_one_le_left (by positivity) hsq)
  rw [kgChargeNPlus_def]; linarith [neg_le_abs ℒ]

theorem one_le_kgChargeNMinus (e B₀ ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    1 ≤ kgChargeNMinus e B₀ ξ n_r ℒ := by
  have h := one_le_kgChargeNPlus e B₀ ξ n_r (-ℒ)
  simpa only [kgChargeNPlus_def, kgChargeNMinus_def, abs_neg, sub_eq_add_neg] using h

theorem kgChargeNPlus_pos (e B₀ ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) : 0 < kgChargeNPlus e B₀ ξ n_r ℒ :=
  lt_of_lt_of_le zero_lt_one (one_le_kgChargeNPlus e B₀ ξ n_r ℒ)

theorem kgChargeNMinus_pos (e B₀ ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) : 0 < kgChargeNMinus e B₀ ξ n_r ℒ :=
  lt_of_lt_of_le zero_lt_one (one_le_kgChargeNMinus e B₀ ξ n_r ℒ)

/-- Positive-energy branch for positively charged particle `E_{+,+ve}` (`e27`). -/
def kgChargeEPlusPos (e B₀ m₀ k ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ :=
  Real.sqrt (m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNPlus e B₀ ξ n_r ℒ)

theorem kgChargeEPlusPos_def (e B₀ m₀ k ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgChargeEPlusPos e B₀ m₀ k ξ n_r ℒ =
      Real.sqrt (m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNPlus e B₀ ξ n_r ℒ) := by rfl

/-- Negative-energy branch for positively charged particle `E_{-,+ve}` (`e27`). -/
def kgChargeEMinusPos (e B₀ m₀ k ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ :=
  -Real.sqrt (m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNPlus e B₀ ξ n_r ℒ)

theorem kgChargeEMinusPos_def (e B₀ m₀ k ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgChargeEMinusPos e B₀ m₀ k ξ n_r ℒ =
      -Real.sqrt (m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNPlus e B₀ ξ n_r ℒ) := by rfl

/-- Positive-energy branch for negatively charged particle `E_{+,-ve}` (`e28`). -/
def kgChargeEPlusNeg (e B₀ m₀ k ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ :=
  Real.sqrt (m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNMinus e B₀ ξ n_r ℒ)

theorem kgChargeEPlusNeg_def (e B₀ m₀ k ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgChargeEPlusNeg e B₀ m₀ k ξ n_r ℒ =
      Real.sqrt (m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNMinus e B₀ ξ n_r ℒ) := by rfl

/-- Negative-energy branch for negatively charged particle `E_{-,-ve}` (`e28`). -/
def kgChargeEMinusNeg (e B₀ m₀ k ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) : ℝ :=
  -Real.sqrt (m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNMinus e B₀ ξ n_r ℒ)

theorem kgChargeEMinusNeg_def (e B₀ m₀ k ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgChargeEMinusNeg e B₀ m₀ k ξ n_r ℒ =
      -Real.sqrt (m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNMinus e B₀ ξ n_r ℒ) := by rfl

theorem kgChargePos_radicand_pos {e B₀ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (m₀ k : ℝ) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (n_r : ℕ) (ℒ : ℝ) :
    0 < m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNPlus e B₀ ξ n_r ℒ := by
  have h3 := mul_pos (mul_pos (abs_pos.mpr he) hB₀) (kgChargeNPlus_pos e B₀ ξ n_r ℒ)
  linarith [sq_nonneg m₀, sq_nonneg k]

theorem kgChargeNeg_radicand_pos {e B₀ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (m₀ k : ℝ) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (n_r : ℕ) (ℒ : ℝ) :
    0 < m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNMinus e B₀ ξ n_r ℒ := by
  have h3 := mul_pos (mul_pos (abs_pos.mpr he) hB₀) (kgChargeNMinus_pos e B₀ ξ n_r ℒ)
  linarith [sq_nonneg m₀, sq_nonneg k]

/-- Exact equivalence between `(e23)` and `(e25)` for `e ≠ 0`, `0 < B₀`, `0 ≤ ξ`. -/
theorem kgNonrotEqE23_iff_e25 {E e B₀ k m₀ ξ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (hξ : 0 ≤ ξ)
    (n_r : ℕ) (ℒ : ℝ) :
    let rad := k ^ 2 + m₀ ^ 2 + 2 * ξ + e * B₀ * ℒ +
      |e| * B₀ * Real.sqrt (1 + 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2)) * (2 * (n_r : ℝ) + |ℒ| + 1)
    kgNonrotEqE23 E e B₀ k m₀ ξ n_r ℒ ↔ E = Real.sqrt rad ∨ E = -Real.sqrt rad := by
  intro rad
  have hrad_nn : 0 ≤ rad := by
    rcases le_or_gt 0 e with h | h
    · have hr_eq : rad = m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNPlus e B₀ ξ n_r ℒ := by
        dsimp only [rad]; rw [kgChargeNPlus_def, abs_of_nonneg h]; ring
      rw [hr_eq]; exact (kgChargePos_radicand_pos he hB₀ m₀ k hξ n_r ℒ).le
    · have hr_eq : rad = m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNMinus e B₀ ξ n_r ℒ := by
        dsimp only [rad]; rw [kgChargeNMinus_def, abs_of_neg h]; ring
      rw [hr_eq]; exact (kgChargeNeg_radicand_pos he hB₀ m₀ k hξ n_r ℒ).le
  rw [kgNonrotEqE23_iff, kgNonrotLambda_def, two_mul_kgNonrotEffFreq he hB₀ ξ]
  have hsq : E ^ 2 - e * B₀ * ℒ - (k ^ 2 + m₀ ^ 2 + 2 * ξ) =
      |e| * B₀ * Real.sqrt (1 + 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2)) * (2 * (n_r : ℝ) + |ℒ| + 1) ↔
      E ^ 2 = Real.sqrt rad ^ 2 := by
    rw [Real.sq_sqrt hrad_nn]; dsimp only [rad]; constructor <;> intro h <;> linear_combination h
  rw [hsq, sq_eq_sq_iff_eq_or_eq_neg]

/-- Exact energy characterization `(e27)` for positively charged particles (`0 < e`). -/
theorem kgNonrotEqE23_iff_posCharge {E e B₀ k m₀ ξ : ℝ} (he : 0 < e) (hB₀ : 0 < B₀)
    (hξ : 0 ≤ ξ) (n_r : ℕ) (ℒ : ℝ) :
    kgNonrotEqE23 E e B₀ k m₀ ξ n_r ℒ ↔
      E = kgChargeEPlusPos e B₀ m₀ k ξ n_r ℒ ∨ E = kgChargeEMinusPos e B₀ m₀ k ξ n_r ℒ := by
  have h := kgNonrotEqE23_iff_e25 (E := E) (k := k) (m₀ := m₀) he.ne' hB₀ hξ n_r ℒ
  have heq : k ^ 2 + m₀ ^ 2 + 2 * ξ + e * B₀ * ℒ +
      |e| * B₀ * Real.sqrt (1 + 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2)) * (2 * (n_r : ℝ) + |ℒ| + 1) =
      m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNPlus e B₀ ξ n_r ℒ := by
    rw [kgChargeNPlus_def, abs_of_pos he]; ring
  simpa only [kgChargeEPlusPos_def, kgChargeEMinusPos_def, heq] using h

/-- Exact energy characterization `(e28)` for negatively charged particles (`e < 0`). -/
theorem kgNonrotEqE23_iff_negCharge {E e B₀ k m₀ ξ : ℝ} (he : e < 0) (hB₀ : 0 < B₀)
    (hξ : 0 ≤ ξ) (n_r : ℕ) (ℒ : ℝ) :
    kgNonrotEqE23 E e B₀ k m₀ ξ n_r ℒ ↔
      E = kgChargeEPlusNeg e B₀ m₀ k ξ n_r ℒ ∨ E = kgChargeEMinusNeg e B₀ m₀ k ξ n_r ℒ := by
  have h := kgNonrotEqE23_iff_e25 (E := E) (k := k) (m₀ := m₀) he.ne hB₀ hξ n_r ℒ
  have heq : k ^ 2 + m₀ ^ 2 + 2 * ξ + e * B₀ * ℒ +
      |e| * B₀ * Real.sqrt (1 + 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2)) * (2 * (n_r : ℝ) + |ℒ| + 1) =
      m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * kgChargeNMinus e B₀ ξ n_r ℒ := by
    rw [kgChargeNMinus_def, abs_of_neg he]; ring
  simpa only [kgChargeEPlusNeg_def, kgChargeEMinusNeg_def, heq] using h

/-- Charge-energy correlation between `E_{+,+ve}` and `E_{+,-ve}` (`e28.1`, `L424-428`). -/
theorem kgChargeEPlusPos_neg_L (e B₀ m₀ k ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgChargeEPlusPos e B₀ m₀ k ξ n_r ℒ = kgChargeEPlusNeg (-e) B₀ m₀ k ξ n_r (-ℒ) := by
  simp only [kgChargeEPlusPos_def, kgChargeEPlusNeg_def, kgChargeNPlus_def, kgChargeNMinus_def,
    abs_neg, neg_sq]; ring_nf

/-- Charge-energy correlation between `E_{-,+ve}` and `E_{-,-ve}` (`e28.1`, `L424-428`). -/
theorem kgChargeEMinusPos_neg_L (e B₀ m₀ k ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgChargeEMinusPos e B₀ m₀ k ξ n_r ℒ = kgChargeEMinusNeg (-e) B₀ m₀ k ξ n_r (-ℒ) := by
  simp only [kgChargeEMinusPos_def, kgChargeEMinusNeg_def, kgChargeNPlus_def, kgChargeNMinus_def,
    abs_neg, neg_sq]; ring_nf

/-- Parameter-symmetric charge-energy correlation `E_{+,+ve}(|e|, ℒ) = E_{+,-ve}(|e|, -ℒ)`. -/
theorem kgChargeEPlusPos_abs_neg_L (e B₀ m₀ k ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgChargeEPlusPos |e| B₀ m₀ k ξ n_r ℒ = kgChargeEPlusNeg |e| B₀ m₀ k ξ n_r (-ℒ) := by
  simp only [kgChargeEPlusPos_def, kgChargeEPlusNeg_def, kgChargeNPlus_def, kgChargeNMinus_def,
    abs_neg]; ring_nf

/-- Parameter-symmetric charge-energy correlation `E_{-,+ve}(|e|, ℒ) = E_{-,-ve}(|e|, -ℒ)`. -/
theorem kgChargeEMinusPos_abs_neg_L (e B₀ m₀ k ξ : ℝ) (n_r : ℕ) (ℒ : ℝ) :
    kgChargeEMinusPos |e| B₀ m₀ k ξ n_r ℒ = kgChargeEMinusNeg |e| B₀ m₀ k ξ n_r (-ℒ) := by
  simp only [kgChargeEMinusPos_def, kgChargeEMinusNeg_def, kgChargeNPlus_def, kgChargeNMinus_def,
    abs_neg]; ring_nf

theorem kgChargeNPlus_zero_of_nonpos (e B₀ : ℝ) (n_r : ℕ) {ℒ : ℝ} (hℒ : ℒ ≤ 0) :
    kgChargeNPlus e B₀ 0 n_r ℒ = 2 * (n_r : ℝ) + 1 := by
  simp only [kgChargeNPlus_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_div, add_zero, Real.sqrt_one, one_mul, abs_of_nonpos hℒ]; ring

theorem kgChargeNMinus_zero_of_nonneg (e B₀ : ℝ) (n_r : ℕ) {ℒ : ℝ} (hℒ : 0 ≤ ℒ) :
    kgChargeNMinus e B₀ 0 n_r ℒ = 2 * (n_r : ℝ) + 1 := by
  simp only [kgChargeNMinus_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_div, add_zero, Real.sqrt_one, one_mul, abs_of_nonneg hℒ]; ring

theorem kgChargeEPlusPos_collapse_zero (e B₀ m₀ k : ℝ) (n_r : ℕ) {ℒ : ℝ} (hℒ : ℒ ≤ 0) :
    kgChargeEPlusPos e B₀ m₀ k 0 n_r ℒ = kgChargeEPlusPos e B₀ m₀ k 0 n_r 0 := by
  simp only [kgChargeEPlusPos_def, kgChargeNPlus_zero_of_nonpos e B₀ n_r hℒ,
    kgChargeNPlus_zero_of_nonpos e B₀ n_r le_rfl]

theorem kgChargeEMinusPos_collapse_zero (e B₀ m₀ k : ℝ) (n_r : ℕ) {ℒ : ℝ} (hℒ : ℒ ≤ 0) :
    kgChargeEMinusPos e B₀ m₀ k 0 n_r ℒ = kgChargeEMinusPos e B₀ m₀ k 0 n_r 0 := by
  simp only [kgChargeEMinusPos_def, kgChargeNPlus_zero_of_nonpos e B₀ n_r hℒ,
    kgChargeNPlus_zero_of_nonpos e B₀ n_r le_rfl]

theorem kgChargeEPlusNeg_collapse_zero (e B₀ m₀ k : ℝ) (n_r : ℕ) {ℒ : ℝ} (hℒ : 0 ≤ ℒ) :
    kgChargeEPlusNeg e B₀ m₀ k 0 n_r ℒ = kgChargeEPlusNeg e B₀ m₀ k 0 n_r 0 := by
  simp only [kgChargeEPlusNeg_def, kgChargeNMinus_zero_of_nonneg e B₀ n_r hℒ,
    kgChargeNMinus_zero_of_nonneg e B₀ n_r le_rfl]

theorem kgChargeEMinusNeg_collapse_zero (e B₀ m₀ k : ℝ) (n_r : ℕ) {ℒ : ℝ} (hℒ : 0 ≤ ℒ) :
    kgChargeEMinusNeg e B₀ m₀ k 0 n_r ℒ = kgChargeEMinusNeg e B₀ m₀ k 0 n_r 0 := by
  simp only [kgChargeEMinusNeg_def, kgChargeNMinus_zero_of_nonneg e B₀ n_r hℒ,
    kgChargeNMinus_zero_of_nonneg e B₀ n_r le_rfl]

private lemma charge_factor_gt_one {e B₀ ξ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (hξ : 0 < ξ) :
    1 < Real.sqrt (1 + 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2)) := by
  have hpos : 0 < 4 * ξ ^ 2 / (e ^ 2 * B₀ ^ 2) :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hξ.ne'))
      (mul_pos (sq_pos_of_ne_zero he) (sq_pos_of_ne_zero hB₀.ne'))
  exact Real.lt_sqrt_of_sq_lt (by linarith)

theorem kgChargeNPlus_strictAntiOn_Iic {e B₀ ξ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (hξ : 0 < ξ)
    (n_r : ℕ) : StrictAntiOn (fun ℒ ↦ kgChargeNPlus e B₀ ξ n_r ℒ) (Set.Iic 0) :=
  fun _ h1 _ h2 hlt ↦ by
  have hc := charge_factor_gt_one he hB₀ hξ
  simp only [kgChargeNPlus_def, abs_of_nonpos (Set.mem_Iic.mp h1),
    abs_of_nonpos (Set.mem_Iic.mp h2)]; nlinarith

theorem kgChargeNPlus_strictMonoOn_Ici {e B₀ ξ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (hξ : 0 < ξ)
    (n_r : ℕ) : StrictMonoOn (fun ℒ ↦ kgChargeNPlus e B₀ ξ n_r ℒ) (Set.Ici 0) :=
  fun _ h1 _ h2 hlt ↦ by
  have hc := charge_factor_gt_one he hB₀ hξ
  simp only [kgChargeNPlus_def, abs_of_nonneg (Set.mem_Ici.mp h1),
    abs_of_nonneg (Set.mem_Ici.mp h2)]; nlinarith

theorem kgChargeNMinus_strictAntiOn_Iic {e B₀ ξ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (hξ : 0 < ξ)
    (n_r : ℕ) : StrictAntiOn (fun ℒ ↦ kgChargeNMinus e B₀ ξ n_r ℒ) (Set.Iic 0) :=
  fun _ h1 _ h2 hlt ↦ by
  have hc := charge_factor_gt_one he hB₀ hξ
  simp only [kgChargeNMinus_def, abs_of_nonpos (Set.mem_Iic.mp h1),
    abs_of_nonpos (Set.mem_Iic.mp h2)]; nlinarith

theorem kgChargeNMinus_strictMonoOn_Ici {e B₀ ξ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (hξ : 0 < ξ)
    (n_r : ℕ) : StrictMonoOn (fun ℒ ↦ kgChargeNMinus e B₀ ξ n_r ℒ) (Set.Ici 0) :=
  fun _ h1 _ h2 hlt ↦ by
  have hc := charge_factor_gt_one he hB₀ hξ
  simp only [kgChargeNMinus_def, abs_of_nonneg (Set.mem_Ici.mp h1),
    abs_of_nonneg (Set.mem_Ici.mp h2)]; nlinarith

theorem kgChargeN_zero_lt_of_ne_zero {e B₀ ξ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (hξ : 0 < ξ)
    (n_r : ℕ) {ℒ : ℝ} (hℒ : ℒ ≠ 0) :
    kgChargeNPlus e B₀ ξ n_r 0 < kgChargeNPlus e B₀ ξ n_r ℒ ∧
    kgChargeNMinus e B₀ ξ n_r 0 < kgChargeNMinus e B₀ ξ n_r ℒ := by
  rcases lt_or_gt_of_ne hℒ with h | h
  · exact ⟨kgChargeNPlus_strictAntiOn_Iic he hB₀ hξ n_r h.le le_rfl h,
      kgChargeNMinus_strictAntiOn_Iic he hB₀ hξ n_r h.le le_rfl h⟩
  · exact ⟨kgChargeNPlus_strictMonoOn_Ici he hB₀ hξ n_r le_rfl h.le h,
      kgChargeNMinus_strictMonoOn_Ici he hB₀ hξ n_r le_rfl h.le h⟩

private lemma charge_energy_strictMono {e B₀ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (m₀ k : ℝ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) {N₁ N₂ : ℝ} (hN₁ : 0 ≤ N₁) (hlt : N₁ < N₂) :
    Real.sqrt (m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * N₁) <
      Real.sqrt (m₀ ^ 2 + k ^ 2 + 2 * ξ + |e| * B₀ * N₂) := by
  have heB : 0 < |e| * B₀ := mul_pos (abs_pos.mpr he) hB₀
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith [mul_lt_mul_of_pos_left hlt heB])

/-- **STAD energy lifting (`E_{+,+ve}`)** when `0 < ξ`: strictly decreasing on `(-∞, 0]`,
strictly increasing on `[0, ∞)`, and no `ℒ ≠ 0` collapses onto `ℒ = 0`. -/
theorem kgChargeEPlusPos_lifting {e B₀ ξ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (hξ : 0 < ξ)
    (m₀ k : ℝ) (n_r : ℕ) :
    StrictAntiOn (fun ℒ ↦ kgChargeEPlusPos e B₀ m₀ k ξ n_r ℒ) (Set.Iic 0) ∧
    StrictMonoOn (fun ℒ ↦ kgChargeEPlusPos e B₀ m₀ k ξ n_r ℒ) (Set.Ici 0) ∧
    (∀ ℒ ≠ 0, kgChargeEPlusPos e B₀ m₀ k ξ n_r 0 < kgChargeEPlusPos e B₀ m₀ k ξ n_r ℒ) :=
  ⟨fun _ h1 ℒ₂ h2 hlt ↦ charge_energy_strictMono he hB₀ m₀ k hξ.le
    (kgChargeNPlus_pos e B₀ ξ n_r ℒ₂).le (kgChargeNPlus_strictAntiOn_Iic he hB₀ hξ n_r h1 h2 hlt),
   fun ℒ₁ h1 _ h2 hlt ↦ charge_energy_strictMono he hB₀ m₀ k hξ.le
    (kgChargeNPlus_pos e B₀ ξ n_r ℒ₁).le (kgChargeNPlus_strictMonoOn_Ici he hB₀ hξ n_r h1 h2 hlt),
   fun _ hne ↦ charge_energy_strictMono he hB₀ m₀ k hξ.le
    (kgChargeNPlus_pos e B₀ ξ n_r 0).le (kgChargeN_zero_lt_of_ne_zero he hB₀ hξ n_r hne).1⟩

/-- **STAD energy lifting (`E_{+,-ve}`)** when `0 < ξ`: strictly decreasing on `(-∞, 0]`,
strictly increasing on `[0, ∞)`, and no `ℒ ≠ 0` collapses onto `ℒ = 0`. -/
theorem kgChargeEPlusNeg_lifting {e B₀ ξ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (hξ : 0 < ξ)
    (m₀ k : ℝ) (n_r : ℕ) :
    StrictAntiOn (fun ℒ ↦ kgChargeEPlusNeg e B₀ m₀ k ξ n_r ℒ) (Set.Iic 0) ∧
    StrictMonoOn (fun ℒ ↦ kgChargeEPlusNeg e B₀ m₀ k ξ n_r ℒ) (Set.Ici 0) ∧
    (∀ ℒ ≠ 0, kgChargeEPlusNeg e B₀ m₀ k ξ n_r 0 < kgChargeEPlusNeg e B₀ m₀ k ξ n_r ℒ) :=
  ⟨fun _ h1 ℒ₂ h2 hlt ↦ charge_energy_strictMono he hB₀ m₀ k hξ.le
    (kgChargeNMinus_pos e B₀ ξ n_r ℒ₂).le
    (kgChargeNMinus_strictAntiOn_Iic he hB₀ hξ n_r h1 h2 hlt),
   fun ℒ₁ h1 _ h2 hlt ↦ charge_energy_strictMono he hB₀ m₀ k hξ.le
    (kgChargeNMinus_pos e B₀ ξ n_r ℒ₁).le
    (kgChargeNMinus_strictMonoOn_Ici he hB₀ hξ n_r h1 h2 hlt),
   fun _ hne ↦ charge_energy_strictMono he hB₀ m₀ k hξ.le
    (kgChargeNMinus_pos e B₀ ξ n_r 0).le (kgChargeN_zero_lt_of_ne_zero he hB₀ hξ n_r hne).2⟩

/-- **STAD energy lifting (`E_{-,+ve}`)** when `0 < ξ`: strictly increasing on `(-∞, 0]`,
strictly decreasing on `[0, ∞)`, and no `ℒ ≠ 0` collapses onto `ℒ = 0`. -/
theorem kgChargeEMinusPos_lifting {e B₀ ξ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (hξ : 0 < ξ)
    (m₀ k : ℝ) (n_r : ℕ) :
    StrictMonoOn (fun ℒ ↦ kgChargeEMinusPos e B₀ m₀ k ξ n_r ℒ) (Set.Iic 0) ∧
    StrictAntiOn (fun ℒ ↦ kgChargeEMinusPos e B₀ m₀ k ξ n_r ℒ) (Set.Ici 0) ∧
    (∀ ℒ ≠ 0, kgChargeEMinusPos e B₀ m₀ k ξ n_r ℒ < kgChargeEMinusPos e B₀ m₀ k ξ n_r 0) :=
  let h := kgChargeEPlusPos_lifting he hB₀ hξ m₀ k n_r
  ⟨fun _ h1 _ h2 hlt ↦ neg_lt_neg (h.1 h1 h2 hlt),
   fun _ h1 _ h2 hlt ↦ neg_lt_neg (h.2.1 h1 h2 hlt),
   fun _ hne ↦ neg_lt_neg (h.2.2 _ hne)⟩

/-- **STAD energy lifting (`E_{-,-ve}`)** when `0 < ξ`: strictly increasing on `(-∞, 0]`,
strictly decreasing on `[0, ∞)`, and no `ℒ ≠ 0` collapses onto `ℒ = 0`. -/
theorem kgChargeEMinusNeg_lifting {e B₀ ξ : ℝ} (he : e ≠ 0) (hB₀ : 0 < B₀) (hξ : 0 < ξ)
    (m₀ k : ℝ) (n_r : ℕ) :
    StrictMonoOn (fun ℒ ↦ kgChargeEMinusNeg e B₀ m₀ k ξ n_r ℒ) (Set.Iic 0) ∧
    StrictAntiOn (fun ℒ ↦ kgChargeEMinusNeg e B₀ m₀ k ξ n_r ℒ) (Set.Ici 0) ∧
    (∀ ℒ ≠ 0, kgChargeEMinusNeg e B₀ m₀ k ξ n_r ℒ < kgChargeEMinusNeg e B₀ m₀ k ξ n_r 0) :=
  let h := kgChargeEPlusNeg_lifting he hB₀ hξ m₀ k n_r
  ⟨fun _ h1 _ h2 hlt ↦ neg_lt_neg (h.1 h1 h2 hlt),
   fun _ h1 _ h2 hlt ↦ neg_lt_neg (h.2.1 h1 h2 hlt),
   fun _ hne ↦ neg_lt_neg (h.2.2 _ hne)⟩

end Papers.arxiv_2211_00932
