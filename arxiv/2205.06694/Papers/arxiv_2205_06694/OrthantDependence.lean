module
/- Source paper attribution (adapted work):
   Adapted from: Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard,
   "On the use of a local R-hat to improve MCMC convergence diagnostic",
   arXiv:2205.06694, https://arxiv.org/abs/2205.06694.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/
public import PaperLib.Probability.Copula.Wasserstein
public import Papers.arxiv_2205_06694.CopulaBounds

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Orthant Dependence Sensitivity and Directional Bivariate Diagnostics

This module formalizes positive and negative lower orthant dependence (PLOD and NLOD) bounds,
high-dimensional asymptotics, and directional bivariate diagnostics $R^+_\infty$ and $R^-_\infty$
for the localized Gelman--Rubin convergence diagnostic, anchored to Section 3.3 and Appendix B.2
of Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard, *"On the use of a local $\hat{R}$
to improve MCMC convergence diagnostic"* (`arXiv:2205.06694`).

## Main declarations

* `Papers.arxiv_2205_06694.IsPLODVec`, `Papers.arxiv_2205_06694.IsNLODVec`,
  `Papers.arxiv_2205_06694.IsPLODCopula`, `Papers.arxiv_2205_06694.IsNLODCopula`,
  `Papers.arxiv_2205_06694.isPLODVec_iff_isPLODCopula`,
  `Papers.arxiv_2205_06694.isNLODVec_iff_isNLODCopula`: positive and negative lower orthant
  dependence on random vectors and copulas with Sklar characterizations.
* `Papers.arxiv_2205_06694.copulaRInf2_le_of_isPLOD`,
  `Papers.arxiv_2205_06694.copulaRInf2_indep_frechetUpper_eq_sSup_diag`,
  `Papers.arxiv_2205_06694.copulaRInf2_indep_frechetUpper_two`,
  `Papers.arxiv_2205_06694.copulaRInf2_indep_frechetUpper_le`,
  `Papers.arxiv_2205_06694.tendsto_twoChainRVal_plod_div_sqrt`,
  `Papers.arxiv_2205_06694.exists_tendsto_zero_le_copulaRInf2_indep_frechetUpper`: PLOD
  two-chain bound, exact planar value $\sqrt{1 / 2 + 1 / \sqrt{3}}$, and
  $\sqrt{d / (2 \log d)}$ asymptotic lower bound as $d \to \infty$.
* `Papers.arxiv_2205_06694.copulaRInf2_le_of_isNLOD`,
  `Papers.arxiv_2205_06694.copulaRInf2_indep_frechetLower_eq_pow`,
  `Papers.arxiv_2205_06694.copulaRInf2_indep_frechetLower`,
  `Papers.arxiv_2205_06694.tendsto_copulaRInf2_indep_frechetLower`: NLOD two-chain bound, exact
  formula $R_\infty(\Pi_d, W_d) = \sqrt{1 + \frac{1}{2}((1 - 1 / d)^{-d} - 1)^{-1}}$, and finite
  limit $\sqrt{1 + \frac{1}{2(e - 1)}}$ as $d \to \infty$.
* `Papers.arxiv_2205_06694.copulaRPlus`, `Papers.arxiv_2205_06694.copulaRMinus`,
  `Papers.arxiv_2205_06694.copulaRPlus_eq_copulaRInf2`,
  `Papers.arxiv_2205_06694.copulaRMinus_eq_copulaRPlus_reflectSnd`,
  `Papers.arxiv_2205_06694.copulaRPlus_indep_frechetUpper_eq_copulaRMinus`,
  `Papers.arxiv_2205_06694.copulaRPlus_frechetLower_indep_eq_copulaRMinus`: directional bivariate
  diagnostics $R^+_\infty$ and $R^-_\infty$ on canonical bivariate copula measures and exchange of
  PLOD and NLOD extremal bounds.

## Source correspondence

Anchored to `arXiv:2205.06694`:

* PLOD and NLOD definitions and characterizations (`content/multivariate.tex`, lines 97--113):
  `Papers.arxiv_2205_06694.IsPLODVec`, `Papers.arxiv_2205_06694.IsNLODVec`,
  `Papers.arxiv_2205_06694.IsPLODCopula`, `Papers.arxiv_2205_06694.IsNLODCopula`,
  `Papers.arxiv_2205_06694.isPLODVec_iff_isPLODCopula`,
  `Papers.arxiv_2205_06694.isNLODVec_iff_isNLODCopula`.
* Corollary `cor:PLOD_bound` (`content/multivariate.tex`, lines 116--126; `content/appendix.tex`,
  lines 365--389): `Papers.arxiv_2205_06694.copulaRInf2_le_of_isPLOD`,
  `Papers.arxiv_2205_06694.copulaRInf2_indep_frechetUpper_eq_sSup_diag`,
  `Papers.arxiv_2205_06694.copulaRInf2_indep_frechetUpper_two`,
  `Papers.arxiv_2205_06694.copulaRInf2_indep_frechetUpper_le`,
  `Papers.arxiv_2205_06694.exists_tendsto_zero_le_copulaRInf2_indep_frechetUpper`.
* Corollary `cor:NLOD_bound` (`content/multivariate.tex`, lines 128--138; `content/appendix.tex`,
  lines 391--495): `Papers.arxiv_2205_06694.copulaRInf2_le_of_isNLOD`,
  `Papers.arxiv_2205_06694.copulaRInf2_indep_frechetLower_eq_pow`,
  `Papers.arxiv_2205_06694.copulaRInf2_indep_frechetLower`,
  `Papers.arxiv_2205_06694.tendsto_copulaRInf2_indep_frechetLower`.
* Corollary `cor:changement_bound` (`content/multivariate.tex`, lines 142--150;
  `content/appendix.tex`, lines 496--511): `Papers.arxiv_2205_06694.copulaRPlus`,
  `Papers.arxiv_2205_06694.copulaRMinus`,
  `Papers.arxiv_2205_06694.copulaRPlus_eq_copulaRInf2`,
  `Papers.arxiv_2205_06694.copulaRMinus_eq_copulaRPlus_reflectSnd`,
  `Papers.arxiv_2205_06694.copulaRPlus_indep_frechetUpper_eq_copulaRMinus`,
  `Papers.arxiv_2205_06694.copulaRPlus_frechetLower_indep_eq_copulaRMinus`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06694

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Orthant Dependence (PLOD & NLOD) and Corollaries 3.2 and 3.3 -/

section OrthantDependence

/-- A random vector `θ : Ω → Fin d → ℝ` under measure `P` is **positively lower orthant
dependent (PLOD)** if `∏ i, P(θ_i ≤ x_i) ≤ P(∀ i, θ_i ≤ x_i)` for all `x : Fin d → ℝ`. -/
def IsPLODVec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (θ : Ω → Fin d → ℝ) (P : Measure Ω) : Prop :=
  ∀ x : Fin d → ℝ,
    (∏ i : Fin d, P.real {ω | θ ω i ≤ x i}) ≤ P.real {ω | ∀ i : Fin d, θ ω i ≤ x i}

/-- A random vector `θ : Ω → Fin d → ℝ` under measure `P` is **negatively lower orthant
dependent (NLOD)** if `P(∀ i, θ_i ≤ x_i) ≤ ∏ i, P(θ_i ≤ x_i)` for all `x : Fin d → ℝ`. -/
def IsNLODVec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (θ : Ω → Fin d → ℝ) (P : Measure Ω) : Prop :=
  ∀ x : Fin d → ℝ,
    P.real {ω | ∀ i : Fin d, θ ω i ≤ x i} ≤ ∏ i : Fin d, P.real {ω | θ ω i ≤ x i}

/-- A `d`-copula `C` is **PLOD** if `Π_d ≤ C` pointwise on `[0, 1]^d`. -/
def IsPLODCopula {d : ℕ} (C : MultivariateCopula d) : Prop :=
  MultivariateCopula.indep d ≤ C

/-- A `d`-copula `C` is **NLOD** if `C ≤ Π_d` pointwise on `[0, 1]^d`. -/
def IsNLODCopula {d : ℕ} (C : MultivariateCopula d) : Prop :=
  C ≤ MultivariateCopula.indep d

@[simp, grind =]
theorem isPLODVec_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {θ : Ω → Fin d → ℝ} {P : Measure Ω} :
    IsPLODVec θ P ↔
      ∀ x : Fin d → ℝ,
        (∏ i : Fin d, P.real {ω | θ ω i ≤ x i}) ≤ P.real {ω | ∀ i : Fin d, θ ω i ≤ x i} :=
  Iff.rfl

@[simp, grind =]
theorem isNLODVec_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {θ : Ω → Fin d → ℝ} {P : Measure Ω} :
    IsNLODVec θ P ↔
      ∀ x : Fin d → ℝ,
        P.real {ω | ∀ i : Fin d, θ ω i ≤ x i} ≤ ∏ i : Fin d, P.real {ω | θ ω i ≤ x i} :=
  Iff.rfl

@[simp, grind =]
theorem isPLODCopula_iff {d : ℕ} {C : MultivariateCopula d} :
    IsPLODCopula C ↔ MultivariateCopula.indep d ≤ C := Iff.rfl

@[simp, grind =]
theorem isNLODCopula_iff {d : ℕ} {C : MultivariateCopula d} :
    IsNLODCopula C ↔ C ≤ MultivariateCopula.indep d := Iff.rfl

/-- Pointwise non-degeneracy of lower and upper envelopes when `C_lo 1 = 1` and
`C_hi ≤ frechetUpper d`: `(C_lo u, C_hi u)` never equals `(0, 1)`. -/
private lemma not_eq_zero_and_one_of_le_frechetUpper {d : ℕ} [NeZero d]
    {C_lo C_hi : (Fin d → unitInterval) → ℝ} (hlo1 : C_lo 1 = 1)
    (hhi_le : ∀ u, C_hi u ≤ MultivariateCopula.frechetUpper d u) (u : Fin d → unitInterval) :
    ¬(C_lo u = 0 ∧ C_hi u = 1) := by
  rintro ⟨h0, h1⟩
  have hu1 : u = 1 := by
    ext i
    have hM : MultivariateCopula.frechetUpper d u ≤ (u i : ℝ) := by
      rw [MultivariateCopula.frechetUpper_apply]
      exact Finset.inf'_le (fun j : Fin d ↦ (u j : ℝ)) (Finset.mem_univ i)
    have h1u : (1 : ℝ) ≤ (u i : ℝ) := by linarith [hhi_le u]
    exact le_antisymm (unitInterval.le_one (u i)) h1u
  rw [hu1, hlo1] at h0; exact one_ne_zero h0

private lemma copulaRInf2_eq_sSup_copulaR2 {d : ℕ} (C₁ C₂ : (Fin d → unitInterval) → ℝ) :
    copulaRInf2 C₁ C₂ = sSup (Set.range (copulaR2 C₁ C₂)) := by
  rw [copulaRInf2_def, copulaRInf_def, localRInf_def]
  congr 1; ext y; simp only [Set.mem_range]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, by rw [copulaR2_def, copulaR_def]; exact hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, by rw [← copulaR_def, ← copulaR2_def]; exact hu⟩⟩

/-- Interior approximation of any point `u : Fin d → unitInterval` by a sequence in `(0, 1)^d`. -/
private lemma exists_interior_seq_tendsto {d : ℕ} (u : Fin d → unitInterval) :
    ∃ seq : ℕ → Fin d → unitInterval,
      (∀ n i, 0 < (seq n i : ℝ) ∧ (seq n i : ℝ) < 1) ∧ Tendsto seq atTop (𝓝 u) := by
  let seq : ℕ → Fin d → unitInterval := fun n i ↦
    ⟨max (1 / ((n : ℝ) + 3)) (min (u i : ℝ) (1 - 1 / ((n : ℝ) + 3))),
      le_trans (by positivity) (le_max_left _ _),
      max_le ((div_le_one (by positivity)).mpr (by linarith))
        ((min_le_left _ _).trans (unitInterval.le_one (u i)))⟩
  refine ⟨seq, fun n i ↦ ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩, ?_⟩
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    exact max_lt ((div_lt_one (by positivity)).mpr (by linarith))
      ((min_le_right _ _).trans_lt (by linarith))
  · rw [tendsto_pi_nhds]; intro i; rw [tendsto_subtype_rng]
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 3)) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    simpa [seq, min_eq_left (unitInterval.le_one (u i)),
      max_eq_right (unitInterval.nonneg (u i))] using
      hinv.max ((tendsto_const_nhds (x := (u i : ℝ))).min h1)

private lemma copula_le_of_sklar {d : ℕ} {φ : Fin d → ℝ → ℝ}
    (hφ_cont : ∀ i, Continuous (φ i)) (hφ_mem : ∀ i x, φ i x ∈ Set.Icc (0 : ℝ) 1)
    (hφ_bot : ∀ i, Tendsto (φ i) atBot (𝓝 0)) (hφ_top : ∀ i, Tendsto (φ i) atTop (𝓝 1))
    {f g : (Fin d → unitInterval) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle_x : ∀ x : Fin d → ℝ,
      f (fun i ↦ ⟨φ i (x i), hφ_mem i (x i)⟩) ≤ g (fun i ↦ ⟨φ i (x i), hφ_mem i (x i)⟩))
    (u : Fin d → unitInterval) : f u ≤ g u := by
  obtain ⟨seq, hioo, hlim⟩ := exists_interior_seq_tendsto u
  have hle : ∀ n, f (seq n) ≤ g (seq n) := fun n ↦ by
    obtain ⟨x, hx⟩ := exists_preimage_of_continuous_margins hφ_cont hφ_bot hφ_top (hioo n)
    have hΦ : (fun i ↦ (⟨φ i (x i), hφ_mem i (x i)⟩ : unitInterval)) = seq n := by ext i; exact hx i
    simpa only [hΦ] using hle_x x
  exact le_of_tendsto_of_tendsto (hf.tendsto u |>.comp hlim) (hg.tendsto u |>.comp hlim)
    (Eventually.of_forall hle)

/-- Sklar characterization of PLOD random vectors with continuous margins: `θ` is PLOD if and only
if its Sklar copula `C` satisfies `Π_d ≤ C`. -/
theorem isPLODVec_iff_isPLODCopula {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {θ : Ω → Fin d → ℝ} {P : Measure Ω} {φ : Fin d → ℝ → ℝ} {C : MultivariateCopula d}
    (hφ_cont : ∀ i, Continuous (φ i)) (hφ_mem : ∀ i x, φ i x ∈ Set.Icc (0 : ℝ) 1)
    (hφ_bot : ∀ i, Tendsto (φ i) atBot (𝓝 0)) (hφ_top : ∀ i, Tendsto (φ i) atTop (𝓝 1))
    (hmarg : ∀ i x, P.real {ω | θ ω i ≤ x} = φ i x)
    (hsklar : ∀ (x : Fin d → ℝ),
      P.real {ω | ∀ i, θ ω i ≤ x i} = C (fun i ↦ ⟨φ i (x i), hφ_mem i (x i)⟩)) :
    IsPLODVec θ P ↔ IsPLODCopula C := by
  refine ⟨fun hplod u ↦ copula_le_of_sklar hφ_cont hφ_mem hφ_bot hφ_top
    (MultivariateCopula.indep d).continuous C.continuous (fun x ↦ ?_) u, fun hC x ↦ ?_⟩
  · simpa [MultivariateCopula.indep_apply, hmarg, hsklar] using hplod x
  · simp_rw [hmarg, hsklar]
    simpa [MultivariateCopula.indep_apply] using hC (fun i ↦ ⟨φ i (x i), hφ_mem i (x i)⟩)

/-- Sklar characterization of NLOD random vectors with continuous margins: `θ` is NLOD if and only
if its Sklar copula `C` satisfies `C ≤ Π_d`. -/
theorem isNLODVec_iff_isNLODCopula {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {θ : Ω → Fin d → ℝ} {P : Measure Ω} {φ : Fin d → ℝ → ℝ} {C : MultivariateCopula d}
    (hφ_cont : ∀ i, Continuous (φ i)) (hφ_mem : ∀ i x, φ i x ∈ Set.Icc (0 : ℝ) 1)
    (hφ_bot : ∀ i, Tendsto (φ i) atBot (𝓝 0)) (hφ_top : ∀ i, Tendsto (φ i) atTop (𝓝 1))
    (hmarg : ∀ i x, P.real {ω | θ ω i ≤ x} = φ i x)
    (hsklar : ∀ (x : Fin d → ℝ),
      P.real {ω | ∀ i, θ ω i ≤ x i} = C (fun i ↦ ⟨φ i (x i), hφ_mem i (x i)⟩)) :
    IsNLODVec θ P ↔ IsNLODCopula C := by
  refine ⟨fun hnlod u ↦ copula_le_of_sklar hφ_cont hφ_mem hφ_bot hφ_top
    C.continuous (MultivariateCopula.indep d).continuous (fun x ↦ ?_) u, fun hC x ↦ ?_⟩
  · simpa [MultivariateCopula.indep_apply, hmarg, hsklar] using hnlod x
  · simp_rw [hmarg, hsklar]
    simpa [MultivariateCopula.indep_apply] using hC (fun i ↦ ⟨φ i (x i), hφ_mem i (x i)⟩)

/-! #### Corollary 3.2: PLOD Upper Bound, Planar Closed Form, and High-Dimensional Asymptotics -/

/-- Two-chain PLOD upper bound: for any two PLOD `d`-copulas `C₁, C₂` (`d ≥ 1`),
`R_∞(C₁, C₂) ≤ R_∞(Π_d, M_d)`. -/
theorem copulaRInf2_le_of_isPLOD {d : ℕ} [NeZero d] {C₁ C₂ : MultivariateCopula d}
    (h1 : IsPLODCopula C₁) (h2 : IsPLODCopula C₂) :
    copulaRInf2 C₁ C₂ ≤
      copulaRInf2 (MultivariateCopula.indep d) (MultivariateCopula.frechetUpper d) :=
  copulaRInf2_le_of_le h1 C₁.le_frechetUpper h2 C₂.le_frechetUpper

private lemma bddAbove_range_diag_indep_frechetUpper (d : ℕ) [NeZero d] :
    BddAbove (Set.range fun t : unitInterval ↦ twoChainRVal ((t : ℝ) ^ d) t) := by
  refine ⟨√(((d : ℝ) + 1) / 2), fun _ ⟨t, ht⟩ ↦ ht ▸ ?_⟩
  dsimp only
  rw [show (t : ℝ) ^ d = MultivariateCopula.indep d (fun _ ↦ t) by
      simp [MultivariateCopula.indep_apply],
    show (t : ℝ) = MultivariateCopula.frechetUpper d (fun _ ↦ t) by
      simp [MultivariateCopula.frechetUpper_apply]]
  exact (twoChainRVal_le_of_bounds (frechetLowerFun_nonneg d _)
    ((MultivariateCopula.indep d).frechetLowerFun_le _)
    ((MultivariateCopula.indep d).le_frechetUpper _)
    ((MultivariateCopula.frechetUpper d).frechetLowerFun_le _) le_rfl
    ((MultivariateCopula.frechetUpper d).le_one _)
    (not_eq_zero_and_one_of_le_frechetUpper frechetLowerFun_one (fun _ ↦ le_rfl) _)).trans
      (twoChainRVal_frechetLower_frechetUpper_le _)

/-- Diagonal reduction of `R_∞(Π_d, M_d)` to the one-dimensional supremum over the main diagonal
`u₁ = ... = u_d = t ∈ [0, 1]`. -/
theorem copulaRInf2_indep_frechetUpper_eq_sSup_diag (d : ℕ) [NeZero d] :
    copulaRInf2 (MultivariateCopula.indep d) (MultivariateCopula.frechetUpper d) =
      sSup (Set.range fun t : unitInterval ↦ twoChainRVal ((t : ℝ) ^ d) t) := by
  have hbdd_diag := bddAbove_range_diag_indep_frechetUpper d
  have hbdd_full := bddAbove_range_copulaR2_of_frechet_bounds
    (C₁ := MultivariateCopula.indep d) (C₂ := MultivariateCopula.frechetUpper d)
    (fun u ↦ ⟨(MultivariateCopula.indep d).frechetLowerFun_le u,
      (MultivariateCopula.indep d).le_frechetUpper u⟩)
    (fun u ↦ ⟨(MultivariateCopula.frechetUpper d).frechetLowerFun_le u, le_rfl⟩)
  rw [copulaRInf2_eq_sSup_copulaR2]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (csSup_le (Set.range_nonempty _) ?_)
  · rintro _ ⟨u, rfl⟩
    let t : unitInterval :=
      ⟨MultivariateCopula.frechetUpper d u,
        (MultivariateCopula.frechetUpper d).nonneg u,
        (MultivariateCopula.frechetUpper d).le_one u⟩
    have hpow_le : (t : ℝ) ^ d ≤ MultivariateCopula.indep d u := by
      have hle_u : (fun _ : Fin d ↦ t) ≤ u := fun i ↦ by
        change (MultivariateCopula.frechetUpper d u : ℝ) ≤ (u i : ℝ)
        rw [MultivariateCopula.frechetUpper_apply]
        exact Finset.inf'_le (fun j : Fin d ↦ (u j : ℝ)) (Finset.mem_univ i)
      simpa [MultivariateCopula.indep_apply] using (MultivariateCopula.indep d).mono hle_u
    have hne : ¬((t : ℝ) ^ d = 0 ∧ (t : ℝ) = 1) := by
      rintro ⟨h0, h1⟩; rw [h1, one_pow] at h0; exact one_ne_zero h0
    have hle : copulaR2 (MultivariateCopula.indep d) (MultivariateCopula.frechetUpper d) u ≤
        twoChainRVal ((t : ℝ) ^ d) t := by
      rw [copulaR2_eq_twoChainRVal]
      exact twoChainRVal_le_of_bounds (pow_nonneg (unitInterval.nonneg t) d)
        hpow_le ((MultivariateCopula.indep d).le_frechetUpper u)
        (hpow_le.trans ((MultivariateCopula.indep d).le_frechetUpper u))
        le_rfl (unitInterval.le_one t) hne
    exact hle.trans (le_csSup hbdd_diag ⟨t, rfl⟩)
  · rintro _ ⟨t, rfl⟩
    dsimp only
    have hdiag : twoChainRVal ((t : ℝ) ^ d) t =
        copulaR2 (MultivariateCopula.indep d) (MultivariateCopula.frechetUpper d) (fun _ ↦ t) := by
      simp [copulaR2_eq_twoChainRVal, MultivariateCopula.indep_apply,
        MultivariateCopula.frechetUpper_apply]
    rw [hdiag]; exact le_csSup hbdd_full ⟨fun _ ↦ t, rfl⟩

private lemma twoChainRVal_sq_diag_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    twoChainRVal (t ^ 2) t = √(1 + t * (1 - t) / (2 * (t ^ 2 + t + 1))) := by
  rw [twoChainRVal_eq]; congr 2
  have hne : t * (1 - t) ≠ 0 := (mul_pos ht0 (sub_pos.mpr ht1)).ne'
  have hq : t ^ 2 + t + 1 ≠ 0 := by nlinarith
  rw [show (t ^ 2 - t) ^ 2 = (t * (1 - t)) ^ 2 by ring,
    show 2 * (t ^ 2 * (1 - t ^ 2) + t * (1 - t)) = 2 * (t * (1 - t)) * (t ^ 2 + t + 1) by ring]
  field_simp [hne, hq]

/-- Exact planar PLOD upper bound: `R_∞(Π₂, M₂) = √(1 / 2 + 1 / √3)`. -/
theorem copulaRInf2_indep_frechetUpper_two :
    copulaRInf2 (MultivariateCopula.indep 2) (MultivariateCopula.frechetUpper 2) =
      √(1 / 2 + 1 / √3) := by
  have hsqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt1 : (1 : ℝ) < √3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt3_lt2 : √3 < 2 := by
    have h2 : (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hkey : ∀ t : ℝ,
      (1 / √3 - 1 / 2) * (2 * (t ^ 2 + t + 1)) - t * (1 - t) =
        (2 / √3) * (t - (√3 - 1) / 2) ^ 2 := fun t ↦ by
    field_simp [hsqrt3_pos.ne']; nlinarith [hsqrt3_sq]
  have hrhs_ge1 : 1 ≤ √(1 / 2 + 1 / √3) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (1 / 2 : ℝ) < 1 / √3 := (one_div_lt_one_div (by norm_num) hsqrt3_pos).mpr hsqrt3_lt2
    linarith
  have hpoint : ∀ t : unitInterval, twoChainRVal ((t : ℝ) ^ 2) t ≤ √(1 / 2 + 1 / √3) := fun t ↦ by
    rcases eq_or_lt_of_le (unitInterval.nonneg t) with ht_eq0 | ht_pos
    · rw [← ht_eq0]; simpa using hrhs_ge1
    · rcases eq_or_lt_of_le (unitInterval.le_one t) with ht_eq1 | ht_lt1
      · rw [ht_eq1]; simpa using hrhs_ge1
      · rw [twoChainRVal_sq_diag_eq ht_pos ht_lt1]
        refine Real.sqrt_le_sqrt ?_
        have hq_pos : 0 < (t : ℝ) ^ 2 + (t : ℝ) + 1 := by nlinarith
        have hineq : (t : ℝ) * (1 - (t : ℝ)) / (2 * ((t : ℝ) ^ 2 + (t : ℝ) + 1)) ≤
            1 / √3 - 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hsq : 0 ≤ (2 / √3) * ((t : ℝ) - (√3 - 1) / 2) ^ 2 := by positivity
          linarith [hkey (t : ℝ)]
        linarith
  rw [copulaRInf2_indep_frechetUpper_eq_sSup_diag 2]
  refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦ ht ▸ hpoint t) ?_
  have hbdd : BddAbove (Set.range fun t : unitInterval ↦ twoChainRVal ((t : ℝ) ^ 2) t) :=
    ⟨√(1 / 2 + 1 / √3), fun _ ⟨t, ht⟩ ↦ ht ▸ hpoint t⟩
  let tStar : unitInterval := ⟨(√3 - 1) / 2, by linarith, by linarith⟩
  have ht0 : 0 < (tStar : ℝ) := by dsimp [tStar]; linarith
  have ht1 : (tStar : ℝ) < 1 := by dsimp [tStar]; linarith
  have hq_pos : 0 < (tStar : ℝ) ^ 2 + (tStar : ℝ) + 1 := by nlinarith
  have heval : twoChainRVal ((tStar : ℝ) ^ 2) tStar = √(1 / 2 + 1 / √3) := by
    rw [twoChainRVal_sq_diag_eq ht0 ht1]
    congr 1
    have h0 : (1 / √3 - 1 / 2) * (2 * ((tStar : ℝ) ^ 2 + (tStar : ℝ) + 1)) -
        (tStar : ℝ) * (1 - (tStar : ℝ)) = 0 := by
      rw [hkey (tStar : ℝ)]; dsimp [tStar]; ring
    have hdiv : (tStar : ℝ) * (1 - (tStar : ℝ)) / (2 * ((tStar : ℝ) ^ 2 + (tStar : ℝ) + 1)) =
        1 / √3 - 1 / 2 := by
      rw [div_eq_iff (by positivity)]; linarith
    linarith
  rw [← heval]; exact le_csSup hbdd ⟨tStar, rfl⟩

/-- Upper bound `R_∞(Π_d, M_d) ≤ √((d + 1) / 2)` for every dimension `d ≥ 1` (`[NeZero d]`). -/
theorem copulaRInf2_indep_frechetUpper_le (d : ℕ) [NeZero d] :
    copulaRInf2 (MultivariateCopula.indep d) (MultivariateCopula.frechetUpper d) ≤
      √(((d : ℝ) + 1) / 2) :=
  copulaRInf2_le_global_bound (MultivariateCopula.indep d) (MultivariateCopula.frechetUpper d)

private lemma log_div_mem_Ioo {d : ℕ} (hd : 2 ≤ d) :
    0 < Real.log (d : ℝ) ∧ 0 < Real.log (d : ℝ) / (d : ℝ) ∧ Real.log (d : ℝ) / (d : ℝ) < 1 := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  have hlog_lt : Real.log (d : ℝ) < (d : ℝ) :=
    (Real.log_le_sub_one_of_pos hd_pos).trans_lt (by linarith)
  exact ⟨hlog_pos, div_pos hlog_pos hd_pos, (div_lt_one hd_pos).mpr hlog_lt⟩

private lemma one_sub_log_div_pow_le {d : ℕ} (hd : 2 ≤ d) :
    (1 - Real.log (d : ℝ) / (d : ℝ)) ^ d ≤ 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpos : 0 < 1 - Real.log (d : ℝ) / (d : ℝ) := sub_pos.mpr (log_div_mem_Ioo hd).2.2
  have hlog : Real.log (1 - Real.log (d : ℝ) / (d : ℝ)) ≤ -(Real.log (d : ℝ) / (d : ℝ)) := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  calc (1 - Real.log (d : ℝ) / (d : ℝ)) ^ d
      = Real.exp ((d : ℝ) * Real.log (1 - Real.log (d : ℝ) / (d : ℝ))) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hpos d)]
    _ ≤ Real.exp (-Real.log (d : ℝ)) := Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left hlog hd_pos.le).trans_eq (by field_simp [hd_pos.ne']))
    _ = 1 / (d : ℝ) := by rw [Real.exp_neg, Real.exp_log hd_pos, one_div]

/-- Exact asymptotic ratio at the diagonal test point `u_d = 1 - log d / d`:
`twoChainRVal (u_d ^ d) u_d / √(d / (2 * log d)) → 1` as `d → ∞`. -/
theorem tendsto_twoChainRVal_plod_div_sqrt :
    Tendsto
      (fun d : ℕ ↦
        twoChainRVal ((1 - Real.log d / d) ^ d) (1 - Real.log d / d) /
          √((d : ℝ) / (2 * Real.log d)))
      atTop (𝓝 1) := by
  have hlog_div : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun d : ℕ ↦ (1 : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hu_lim : Tendsto (fun d : ℕ ↦ 1 - Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hlog_div
  have hpow_lim : Tendsto (fun d : ℕ ↦ (1 - Real.log (d : ℝ) / (d : ℝ)) ^ d) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 2] with d hd
      exact pow_nonneg (sub_nonneg.mpr (log_div_mem_Ioo hd).2.2.le) d
    · filter_upwards [eventually_ge_atTop 2] with d hd
      exact one_sub_log_div_pow_le hd
  have hterm1 :
      Tendsto
        (fun d : ℕ ↦
          ((1 - Real.log (d : ℝ) / (d : ℝ)) ^ d * (1 - (1 - Real.log (d : ℝ) / (d : ℝ)) ^ d)) /
            (Real.log (d : ℝ) / (d : ℝ)))
        atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hinv_log
    · filter_upwards [eventually_ge_atTop 2] with d hd
      obtain ⟨_, hld0, hld1⟩ := log_div_mem_Ioo hd
      have hu0 : 0 ≤ 1 - Real.log (d : ℝ) / (d : ℝ) := sub_nonneg.mpr hld1.le
      exact div_nonneg (mul_nonneg (pow_nonneg hu0 d)
        (sub_nonneg.mpr (pow_le_one₀ hu0 (by linarith)))) hld0.le
    · filter_upwards [eventually_ge_atTop 2] with d hd
      obtain ⟨hlog0, hld0, hld1⟩ := log_div_mem_Ioo hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hpow0 : 0 ≤ (1 - Real.log (d : ℝ) / (d : ℝ)) ^ d := pow_nonneg (sub_nonneg.mpr hld1.le) d
      have h1_sub : 1 - (1 - Real.log (d : ℝ) / (d : ℝ)) ^ d ≤ 1 := by linarith
      have hprod_le :
          (1 - Real.log (d : ℝ) / (d : ℝ)) ^ d * (1 - (1 - Real.log (d : ℝ) / (d : ℝ)) ^ d) ≤
            1 / (d : ℝ) :=
        (mul_le_mul_of_nonneg_left h1_sub hpow0).trans
          (by simpa only [mul_one] using one_sub_log_div_pow_le hd)
      calc ((1 - Real.log (d : ℝ) / (d : ℝ)) ^ d * (1 - (1 - Real.log (d : ℝ) / (d : ℝ)) ^ d)) /
              (Real.log (d : ℝ) / (d : ℝ))
          ≤ (1 / (d : ℝ)) / (Real.log (d : ℝ) / (d : ℝ)) :=
            div_le_div_of_nonneg_right hprod_le hld0.le
        _ = 1 / Real.log (d : ℝ) := by field_simp [hd_pos.ne', hlog0.ne']
  have hden_lim := show Tendsto (fun d : ℕ ↦
      ((1 - Real.log (d : ℝ) / (d : ℝ)) ^ d * (1 - (1 - Real.log (d : ℝ) / (d : ℝ)) ^ d)) /
          (Real.log (d : ℝ) / (d : ℝ)) +
        (1 - Real.log (d : ℝ) / (d : ℝ))) atTop (𝓝 1) by simpa using hterm1.add hu_lim
  have hnum_lim := show Tendsto (fun d : ℕ ↦ ((1 - Real.log (d : ℝ) / (d : ℝ)) ^ d -
      (1 - Real.log (d : ℝ) / (d : ℝ))) ^ 2) atTop (𝓝 1) by simpa using (hpow_lim.sub hu_lim).pow 2
  have hrad_lim :
      Tendsto
        (fun d : ℕ ↦
          2 * (Real.log (d : ℝ) / (d : ℝ)) +
            ((1 - Real.log (d : ℝ) / (d : ℝ)) ^ d - (1 - Real.log (d : ℝ) / (d : ℝ))) ^ 2 /
              (((1 - Real.log (d : ℝ) / (d : ℝ)) ^ d *
                  (1 - (1 - Real.log (d : ℝ) / (d : ℝ)) ^ d)) /
                  (Real.log (d : ℝ) / (d : ℝ)) +
                (1 - Real.log (d : ℝ) / (d : ℝ))))
        atTop (𝓝 1) := by
    simpa using (show Tendsto (fun d : ℕ ↦ 2 * (Real.log (d : ℝ) / (d : ℝ))) atTop (𝓝 0) by
      simpa using hlog_div.const_mul 2).add (hnum_lim.div hden_lim one_ne_zero)
  have hsqrt_lim :
      Tendsto
        (fun d : ℕ ↦
          √(2 * (Real.log (d : ℝ) / (d : ℝ)) +
            ((1 - Real.log (d : ℝ) / (d : ℝ)) ^ d - (1 - Real.log (d : ℝ) / (d : ℝ))) ^ 2 /
              (((1 - Real.log (d : ℝ) / (d : ℝ)) ^ d *
                  (1 - (1 - Real.log (d : ℝ) / (d : ℝ)) ^ d)) /
                  (Real.log (d : ℝ) / (d : ℝ)) +
                (1 - Real.log (d : ℝ) / (d : ℝ)))))
        atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hrad_lim
  refine hsqrt_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  obtain ⟨hlog_pos, hld_pos, hld_lt1⟩ := log_div_mem_Ioo hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  set u : ℝ := 1 - Real.log (d : ℝ) / (d : ℝ)
  have hu_pos : 0 < u := sub_pos.mpr hld_lt1
  have hu_lt1 : u < 1 := by dsimp [u]; linarith
  have hD_pos : 0 < u ^ d * (1 - u ^ d) + u * (1 - u) :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (pow_nonneg hu_pos.le d) (sub_nonneg.mpr (pow_le_one₀ hu_pos.le hu_lt1.le)))
      (mul_pos hu_pos (sub_pos.mpr hu_lt1))
  rw [twoChainRVal_eq, ← Real.sqrt_div (by positivity)]
  congr 1
  have hD_eq : (u ^ d * (1 - u ^ d)) / (Real.log (d : ℝ) / (d : ℝ)) + u =
      (u ^ d * (1 - u ^ d) + u * (1 - u)) / (Real.log (d : ℝ) / (d : ℝ)) := by
    rw [show 1 - u = Real.log (d : ℝ) / (d : ℝ) by dsimp [u]; ring, add_div,
      mul_div_cancel_right₀ u hld_pos.ne']
  rw [hD_eq]
  field_simp [hd_pos.ne', hlog_pos.ne', hD_pos.ne']

/-- Asymptotic PLOD lower bound: there exists `o : ℕ → ℝ` with `o(d) → 0` such that
`√(d / (2 * log d)) * (1 + o d) ≤ R_∞(Π_d, M_d)` for every `d ≥ 2`. -/
theorem exists_tendsto_zero_le_copulaRInf2_indep_frechetUpper :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ d : ℕ, 2 ≤ d → ∀ [NeZero d],
        √((d : ℝ) / (2 * Real.log d)) * (1 + o d) ≤
          copulaRInf2 (MultivariateCopula.indep d) (MultivariateCopula.frechetUpper d) := by
  let o : ℕ → ℝ := fun d ↦
    twoChainRVal ((1 - Real.log d / d) ^ d) (1 - Real.log d / d) /
      √((d : ℝ) / (2 * Real.log d)) - 1
  refine ⟨o, ?_, fun d hd _ ↦ ?_⟩
  · simpa [o] using tendsto_twoChainRVal_plod_div_sqrt.sub (tendsto_const_nhds (x := (1 : ℝ)))
  · obtain ⟨hlog_pos, hld_pos, hld_lt1⟩ := log_div_mem_Ioo hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hsqrt_pos : 0 < √((d : ℝ) / (2 * Real.log d)) := Real.sqrt_pos.mpr (by positivity)
    have hlhs : √((d : ℝ) / (2 * Real.log d)) * (1 + o d) =
        twoChainRVal ((1 - Real.log d / d) ^ d) (1 - Real.log d / d) := by
      dsimp [o]; field_simp [hsqrt_pos.ne']; ring
    rw [hlhs, copulaRInf2_indep_frechetUpper_eq_sSup_diag d]
    let t : unitInterval := ⟨1 - Real.log d / d, sub_nonneg.mpr hld_lt1.le, by linarith⟩
    exact le_csSup (bddAbove_range_diag_indep_frechetUpper d) ⟨t, rfl⟩

/-! #### Corollary 3.3: NLOD Upper Bound, Exact Formula, and Limit as `d → ∞` -/

/-- Two-chain NLOD upper bound: for any two NLOD `d`-copulas `C₁, C₂` (`d ≥ 1`),
`R_∞(C₁, C₂) ≤ R_∞(Π_d, W_d)`. -/
theorem copulaRInf2_le_of_isNLOD {d : ℕ} [NeZero d] {C₁ C₂ : MultivariateCopula d}
    (h1 : IsNLODCopula C₁) (h2 : IsNLODCopula C₂) :
    copulaRInf2 C₁ C₂ ≤ copulaRInf2 (MultivariateCopula.indep d) (frechetLowerFun d) := by
  rw [copulaRInf2_comm (MultivariateCopula.indep d) (frechetLowerFun d)]
  exact copulaRInf2_le_of_bounds
    (frechetLowerFun_nonneg d) (MultivariateCopula.indep d).le_one
    (fun u ↦ ⟨C₁.frechetLowerFun_le u, h1 u⟩)
    (fun u ↦ ⟨C₂.frechetLowerFun_le u, h2 u⟩)
    (not_eq_zero_and_one_of_le_frechetUpper frechetLowerFun_one
      (MultivariateCopula.indep d).le_frechetUpper)
    (bddAbove_range_copulaR2_of_frechet_bounds
      (fun u ↦ ⟨le_rfl, (MultivariateCopula.frechetUpper d).frechetLowerFun_le u⟩)
      (fun u ↦ ⟨(MultivariateCopula.indep d).frechetLowerFun_le u,
        (MultivariateCopula.indep d).le_frechetUpper u⟩))

private lemma one_sub_inv_mem_Ioo {d : ℕ} (hd : 2 ≤ d) :
    0 < 1 - 1 / (d : ℝ) ∧ 1 - 1 / (d : ℝ) < 1 := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have h1 : (1 : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by linarith)
  have h0 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- AM--GM upper bound on `∏ i, u i` in terms of the coordinate average `(1 / d) * ∑ i, u i`. -/
private lemma prod_le_mean_pow {d : ℕ} [NeZero d] (u : Fin d → unitInterval) :
    ∏ i : Fin d, (u i : ℝ) ≤ ((1 / (d : ℝ)) * ∑ i : Fin d, (u i : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin d)), (1 / (d : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hd_pos.ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / (d : ℝ))
    (fun i ↦ (u i : ℝ)) (fun _ _ ↦ by positivity) hw_sum (fun i _ ↦ unitInterval.nonneg (u i))
  have hgm_nonneg : 0 ≤ ∏ i : Fin d, (u i : ℝ) ^ (1 / (d : ℝ)) :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (unitInterval.nonneg (u i)) _
  have hpow := pow_le_pow_left₀ hgm_nonneg hgm d
  have hlhs : (∏ i : Fin d, (u i : ℝ) ^ (1 / (d : ℝ))) ^ d = ∏ i : Fin d, (u i : ℝ) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (unitInterval.nonneg (u i)),
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  rwa [hlhs, ← Finset.mul_sum] at hpow

/-- Exact NLOD extremal value in natural-power form for every dimension `d ≥ 2`:
`R_∞(Π_d, W_d) = √(1 + (1 - 1 / d)^d / (2 * (1 - (1 - 1 / d)^d)))`. -/
theorem copulaRInf2_indep_frechetLower_eq_pow {d : ℕ} (hd : 2 ≤ d) :
    copulaRInf2 (MultivariateCopula.indep d) (frechetLowerFun d) =
      √(1 + (1 - 1 / (d : ℝ)) ^ d / (2 * (1 - (1 - 1 / (d : ℝ)) ^ d))) := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  obtain ⟨hbase_pos, hbase_lt1⟩ := one_sub_inv_mem_Ioo hd
  set a : ℝ := (1 - 1 / (d : ℝ)) ^ d
  have ha_pos : 0 < a := pow_pos hbase_pos d
  have ha_lt1 : a < 1 := pow_lt_one₀ hbase_pos.le hbase_lt1 (NeZero.ne d)
  have hval0a : twoChainRVal 0 a = √(1 + a / (2 * (1 - a))) := by
    rw [twoChainRVal_eq]; congr 1
    have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha_lt1).ne'
    field_simp [ha_pos.ne', h1a]; ring
  have hpoint : ∀ u : Fin d → unitInterval,
      copulaR2 (MultivariateCopula.indep d) (frechetLowerFun d) u ≤ twoChainRVal 0 a := by
    intro u
    rw [copulaR2_eq_twoChainRVal, twoChainRVal_comm]
    set s : ℝ := (1 / (d : ℝ)) * ∑ i : Fin d, (u i : ℝ)
    have hs0 : 0 ≤ s := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ unitInterval.nonneg _)
    have hs1 : s ≤ 1 := by
      have hsum_le : ∑ i : Fin d, (u i : ℝ) ≤ (d : ℝ) :=
        (Finset.sum_le_sum fun i _ ↦ unitInterval.le_one (u i)).trans_eq (by simp)
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
        (one_div_mul_cancel hd_pos.ne')
    have hW_eq : frechetLowerFun d u = max (1 - (d : ℝ) + (d : ℝ) * s) 0 := by
      rw [frechetLowerFun_def]; congr 1
      have hds : (d : ℝ) * s = ∑ i : Fin d, (u i : ℝ) := by dsimp [s]; field_simp [hd_pos.ne']
      linarith
    have hindep_le : MultivariateCopula.indep d u ≤ s ^ d := by
      rw [MultivariateCopula.indep_apply]; exact prod_le_mean_pow u
    have hW_le := (MultivariateCopula.indep d).frechetLowerFun_le u
    have hne_s : ¬(max (1 - (d : ℝ) + (d : ℝ) * s) 0 = 0 ∧ s ^ d = 1) := by
      rintro ⟨h0, h1⟩
      have hs_eq1 : s = 1 := by_contra fun hne1 ↦
        (pow_lt_one₀ hs0 (lt_of_le_of_ne hs1 hne1) (NeZero.ne d)).ne h1
      rw [hs_eq1, show max (1 - (d : ℝ) + (d : ℝ) * 1) 0 = 1 by norm_num] at h0
      exact one_ne_zero h0
    have hstep1 :
        twoChainRVal (frechetLowerFun d u) (MultivariateCopula.indep d u) ≤
          twoChainRVal (max (1 - (d : ℝ) + (d : ℝ) * s) 0) (s ^ d) := by
      rw [hW_eq]
      exact twoChainRVal_le_of_bounds (le_max_right _ _) le_rfl (hW_eq ▸ hW_le.trans hindep_le)
        (hW_eq ▸ hW_le) hindep_le (pow_le_one₀ hs0 hs1) hne_s
    refine hstep1.trans ?_
    have hd_mul : (d : ℝ) * (1 - 1 / (d : ℝ)) = (d : ℝ) - 1 := by field_simp [hd_pos.ne']
    rcases le_or_gt s (1 - 1 / (d : ℝ)) with hs_le | hs_gt
    · have hmax0 : max (1 - (d : ℝ) + (d : ℝ) * s) 0 = 0 := by
        rw [max_eq_right_iff]; linarith [mul_le_mul_of_nonneg_left hs_le hd_pos.le]
      rw [hmax0]
      exact twoChainRVal_le_of_bounds le_rfl le_rfl ha_pos.le (pow_nonneg hs0 d)
        (pow_le_pow_left₀ hs0 hs_le d) ha_lt1.le (fun h ↦ ha_lt1.ne h.2)
    · rcases eq_or_lt_of_le hs1 with hs_eq1 | hs_lt1
      · rw [hs_eq1, show max (1 - (d : ℝ) + (d : ℝ) * 1) 0 = 1 by norm_num, one_pow,
          twoChainRVal_self]
        exact one_le_twoChainRVal ⟨le_rfl, zero_le_one⟩ ⟨ha_pos.le, ha_lt1.le⟩
      · set x : ℝ := 1 - (d : ℝ) + (d : ℝ) * s
        have hx_pos : 0 < x := by
          dsimp [x]; linarith [mul_lt_mul_of_pos_left hs_gt hd_pos]
        have hx_lt1 : x < 1 := by dsimp [x]; nlinarith
        rw [max_eq_left hx_pos.le]
        set y₀ : ℝ := a + (1 - a) * x
        have hy₀_pos : 0 < y₀ := by dsimp [y₀]; nlinarith
        have hy₀_lt1 : y₀ < 1 := by dsimp [y₀]; nlinarith
        have hx_le_sd : x ≤ s ^ d := by
          have hconst := (MultivariateCopula.indep d).frechetLowerFun_le (fun _ ↦ ⟨s, hs0, hs1⟩)
          simp only [frechetLowerFun_def, MultivariateCopula.indep_apply, Finset.sum_const,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hconst
          exact (le_max_left _ _).trans (by convert hconst using 2; dsimp [x]; ring)
        have hsd_le_y₀ : s ^ d ≤ y₀ := by
          have hs_comb : s = (1 - x) * (1 - 1 / (d : ℝ)) + x := by
            dsimp [x]; field_simp [hd_pos.ne']; ring
          have hconv := (convexOn_pow d).2 (Set.mem_Ici.mpr hbase_pos.le)
            (Set.mem_Ici.mpr zero_le_one) (sub_nonneg.mpr hx_lt1.le) hx_pos.le (by ring)
          simp only [smul_eq_mul, one_pow, mul_one] at hconv
          rw [← hs_comb] at hconv
          exact hconv.trans_eq (by dsimp [y₀, a]; ring)
        refine (twoChainRVal_le_of_bounds hx_pos.le le_rfl (hx_le_sd.trans hsd_le_y₀)
          hx_le_sd hsd_le_y₀ hy₀_lt1.le (fun h ↦ hx_pos.ne' h.1)).trans ?_
        rw [twoChainRVal_eq, hval0a]
        refine Real.sqrt_le_sqrt (add_le_add_right ?_ 1)
        have hD_pos : 0 < x * (1 - x) + y₀ * (1 - y₀) :=
          add_pos (mul_pos hx_pos (sub_pos.mpr hx_lt1)) (mul_pos hy₀_pos (sub_pos.mpr hy₀_lt1))
        have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hid : a * (2 * (x * (1 - x) + y₀ * (1 - y₀))) - (x - y₀) ^ 2 * (2 * (1 - a)) =
            2 * a * (1 - x) * x * (2 - a) := by dsimp [y₀]; ring
        have hnonneg :
            0 ≤ a * (2 * (x * (1 - x) + y₀ * (1 - y₀))) - (x - y₀) ^ 2 * (2 * (1 - a)) := by
          rw [hid]
          have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx_lt1.le
          have h2a : 0 ≤ 2 - a := by linarith
          positivity
        linarith
  rw [copulaRInf2_eq_sSup_copulaR2, ← hval0a]
  refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ hu ▸ hpoint u) ?_
  have hbdd : BddAbove (Set.range (copulaR2 (MultivariateCopula.indep d) (frechetLowerFun d))) :=
    ⟨twoChainRVal 0 a, fun _ ⟨u, hu⟩ ↦ hu ▸ hpoint u⟩
  let uStar : Fin d → unitInterval := fun _ ↦ ⟨1 - 1 / (d : ℝ), hbase_pos.le, hbase_lt1.le⟩
  have heval :
      copulaR2 (MultivariateCopula.indep d) (frechetLowerFun d) uStar = twoChainRVal 0 a := by
    rw [copulaR2_eq_twoChainRVal, twoChainRVal_comm]
    have hW : frechetLowerFun d uStar = 0 := by
      rw [frechetLowerFun_def]
      have hsum : (∑ _i : Fin d, (1 - 1 / (d : ℝ))) = (d : ℝ) - 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hd_pos.ne']
      simp only [uStar, hsum, sub_self, max_self]
    rw [hW, show MultivariateCopula.indep d uStar = a by
      simp [MultivariateCopula.indep_apply, uStar, a]]
  rw [← heval]; exact le_csSup hbdd ⟨uStar, rfl⟩

/-- Exact NLOD extremal formula: for every dimension `d ≥ 2`,
`R_∞(Π_d, W_d) = √(1 + (1 / 2) * (1 / ((1 - 1 / d)^(-d) - 1)))`. -/
theorem copulaRInf2_indep_frechetLower {d : ℕ} (hd : 2 ≤ d) :
    copulaRInf2 (MultivariateCopula.indep d) (frechetLowerFun d) =
      √(1 + (1 / 2) * (1 / ((1 - 1 / (d : ℝ)) ^ (-(d : ℝ)) - 1))) := by
  rw [copulaRInf2_indep_frechetLower_eq_pow hd]
  obtain ⟨hbase_pos, hbase_lt1⟩ := one_sub_inv_mem_Ioo hd
  set a : ℝ := (1 - 1 / (d : ℝ)) ^ d
  have ha_pos : 0 < a := pow_pos hbase_pos d
  have ha_lt1 : a < 1 := pow_lt_one₀ hbase_pos.le hbase_lt1 (by omega)
  rw [show (1 - 1 / (d : ℝ)) ^ (-(d : ℝ)) = a⁻¹ by
    rw [Real.rpow_neg hbase_pos.le, Real.rpow_natCast]]; congr 1
  have hne1 : 1 - a ≠ 0 := (sub_pos.mpr ha_lt1).ne'
  have hne2 : a⁻¹ - 1 ≠ 0 := by linarith [(one_lt_inv₀ ha_pos).mpr ha_lt1]
  field_simp [ha_pos.ne', hne1, hne2]

/-- High-dimensional limit of the NLOD bound: as `d → ∞`,
`R_∞(Π_d, W_d) → √(1 + 1 / (2 * (e - 1)))`. -/
theorem tendsto_copulaRInf2_indep_frechetLower :
    Tendsto (fun d : ℕ ↦ copulaRInf2 (MultivariateCopula.indep d) (frechetLowerFun d))
      atTop (𝓝 (√(1 + 1 / (2 * (Real.exp 1 - 1))))) := by
  have hlog_lim : Tendsto (fun d : ℕ ↦ (d : ℝ) * Real.log (1 - 1 / (d : ℝ))) atTop (𝓝 (-1)) := by
    have hlo : Tendsto (fun d : ℕ ↦ -(d : ℝ) / ((d : ℝ) - 1)) atTop (𝓝 (-1)) := by
      have hinv : Tendsto (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      have hdiv : Tendsto (fun d : ℕ ↦ -(1 : ℝ) / (1 - 1 / (d : ℝ))) atTop (𝓝 (-1)) := by
        simpa [Pi.div_def] using (tendsto_const_nhds (x := -(1 : ℝ))).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv) (by norm_num)
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hdm1 : (d : ℝ) - 1 ≠ 0 := by
        have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      field_simp [hd_pos.ne', hdm1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with d hd
      obtain ⟨hbase_pos, _⟩ := one_sub_inv_mem_Ioo hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hdm1 : (d : ℝ) - 1 ≠ 0 := by
        have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hbase_pos)
      rw [Real.log_inv] at hlog_inv
      have hmul : -((d : ℝ) * ((1 - 1 / (d : ℝ))⁻¹ - 1)) ≤
          (d : ℝ) * Real.log (1 - 1 / (d : ℝ)) := by nlinarith
      have heq : -((d : ℝ) * ((1 - 1 / (d : ℝ))⁻¹ - 1)) = -(d : ℝ) / ((d : ℝ) - 1) := by
        field_simp [hd_pos.ne', hdm1, hbase_pos.ne']; ring
      rwa [heq] at hmul
    · filter_upwards [eventually_ge_atTop 2] with d hd
      obtain ⟨hbase_pos, _⟩ := one_sub_inv_mem_Ioo hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hlog_le : Real.log (1 - 1 / (d : ℝ)) ≤ -(1 / (d : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos hbase_pos]
      exact (mul_le_mul_of_nonneg_left hlog_le hd_pos.le).trans_eq (by field_simp [hd_pos.ne'])
  have ha_lim : Tendsto (fun d : ℕ ↦ (1 - 1 / (d : ℝ)) ^ d) atTop (𝓝 (Real.exp (-1))) := by
    refine ((Real.continuous_exp.tendsto (-1)).comp hlog_lim).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with d hd
    simp only [Function.comp_def]
    rw [← Real.log_pow, Real.exp_log (pow_pos (one_sub_inv_mem_Ioo hd).1 d)]
  have hexp_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hexp_neg_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlim_val : Real.exp (-1) / (2 * (1 - Real.exp (-1))) = 1 / (2 * (Real.exp 1 - 1)) := by
    rw [Real.exp_neg]
    have he0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have he1 : Real.exp 1 - 1 ≠ 0 := (sub_pos.mpr hexp_gt1).ne'
    have hinv : 1 - (Real.exp 1)⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ hexp_gt1]
    field_simp [he0, he1, hinv]
  have hmain :
      Tendsto (fun d : ℕ ↦ √(1 + (1 - 1 / (d : ℝ)) ^ d / (2 * (1 - (1 - 1 / (d : ℝ)) ^ d))))
        atTop (𝓝 (√(1 + 1 / (2 * (Real.exp 1 - 1))))) := by
    rw [← hlim_val]
    exact (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add
      (ha_lim.div (tendsto_const_nhds.mul (tendsto_const_nhds.sub ha_lim)) (by linarith)))
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  exact (copulaRInf2_indep_frechetLower_eq_pow hd).symm

end OrthantDependence

/-! ### 2. Directional Bivariate Diagnostics `R^+_∞` and `R^-_∞` (Corollary 3.4) -/

section DirectionalBivariate

/-- Standard lower-orthant bivariate supremum diagnostic $R^+_\infty(C_1, C_2)$ computed from the
indicator events $\{\theta_1 \le x_1, \theta_2 \le x_2\}$ under the canonical bivariate copula
measures `C₁.measure` and `C₂.measure`. -/
def copulaRPlus (C₁ C₂ : Copula) : ℝ :=
  sSup (Set.range fun p : ℝ × ℝ ↦
    twoChainRVal (C₁.measure.real {ω : ℝ × ℝ | ω.1 ≤ p.1 ∧ ω.2 ≤ p.2})
      (C₂.measure.real {ω : ℝ × ℝ | ω.1 ≤ p.1 ∧ ω.2 ≤ p.2}))

/-- Mixed-orthant bivariate supremum diagnostic $R^-_\infty(C_1, C_2)$ computed from the indicator
events $\{\theta_1 \le x_1, \theta_2 \ge x_2\}$ under the canonical bivariate copula measures
`C₁.measure` and `C₂.measure`. -/
def copulaRMinus (C₁ C₂ : Copula) : ℝ :=
  sSup (Set.range fun p : ℝ × ℝ ↦
    twoChainRVal (C₁.measure.real {ω : ℝ × ℝ | ω.1 ≤ p.1 ∧ p.2 ≤ ω.2})
      (C₂.measure.real {ω : ℝ × ℝ | ω.1 ≤ p.1 ∧ p.2 ≤ ω.2}))

/-- Explicit unfolding of `copulaRPlus`. -/
theorem copulaRPlus_def (C₁ C₂ : Copula) :
    copulaRPlus C₁ C₂ =
      sSup (Set.range fun p : ℝ × ℝ ↦
        twoChainRVal (C₁.measure.real {ω : ℝ × ℝ | ω.1 ≤ p.1 ∧ ω.2 ≤ p.2})
          (C₂.measure.real {ω : ℝ × ℝ | ω.1 ≤ p.1 ∧ ω.2 ≤ p.2})) := (rfl)

/-- Explicit unfolding of `copulaRMinus`. -/
theorem copulaRMinus_def (C₁ C₂ : Copula) :
    copulaRMinus C₁ C₂ =
      sSup (Set.range fun p : ℝ × ℝ ↦
        twoChainRVal (C₁.measure.real {ω : ℝ × ℝ | ω.1 ≤ p.1 ∧ p.2 ≤ ω.2})
          (C₂.measure.real {ω : ℝ × ℝ | ω.1 ≤ p.1 ∧ p.2 ≤ ω.2})) := (rfl)

/-- Symmetry of `copulaRPlus` in its two bivariate copulas. -/
theorem copulaRPlus_comm (C₁ C₂ : Copula) : copulaRPlus C₁ C₂ = copulaRPlus C₂ C₁ := by
  rw [copulaRPlus_def, copulaRPlus_def]; congr 1; ext y; simp only [Set.mem_range]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, (twoChainRVal_comm _ _).symm.trans hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p, (twoChainRVal_comm _ _).trans hp⟩⟩

/-- Symmetry of `copulaRMinus` in its two bivariate copulas. -/
theorem copulaRMinus_comm (C₁ C₂ : Copula) : copulaRMinus C₁ C₂ = copulaRMinus C₂ C₁ := by
  rw [copulaRMinus_def, copulaRMinus_def]; congr 1; ext y; simp only [Set.mem_range]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, (twoChainRVal_comm _ _).symm.trans hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p, (twoChainRVal_comm _ _).trans hp⟩⟩

/-- Mixed-orthant probability identity for a canonical bivariate copula measure:
`C.measure.real {ω | ω.1 ≤ x ∧ y ≤ ω.2} = C.reflectSnd.measure.real {ω | ω.1 ≤ x ∧ ω.2 ≤ 1 - y}`. -/
theorem measureReal_le_ge_eq_reflectSnd (C : Copula) (x y : ℝ) :
    C.measure.real {ω : ℝ × ℝ | ω.1 ≤ x ∧ y ≤ ω.2} =
      C.reflectSnd.measure.real {ω : ℝ × ℝ | ω.1 ≤ x ∧ ω.2 ≤ 1 - y} := by
  let T : ℝ × ℝ → ℝ × ℝ := fun ω ↦ (ω.1, 1 - ω.2)
  have hT_meas : Measurable T := measurable_fst.prodMk (measurable_const.sub measurable_snd)
  have hset_eq : {ω : ℝ × ℝ | ω.1 ≤ x ∧ ω.2 ≤ 1 - y} = Set.Iic x ×ˢ Set.Iic (1 - y) := by
    ext ⟨u, v⟩; simp
  have hpre : T ⁻¹' (Set.Iic x ×ˢ Set.Iic (1 - y)) = {ω : ℝ × ℝ | ω.1 ≤ x ∧ y ≤ ω.2} := by
    ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_ofPred_eq, T]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  rw [C.measure_reflectSnd, hset_eq,
    map_measureReal_apply hT_meas (measurableSet_Iic.prod measurableSet_Iic), hpre]

/-- Evaluation of the mixed-orthant probability on unit-interval coordinates `(u, v)`:
`C.measure.real {ω | ω.1 ≤ u ∧ v ≤ ω.2} = u - C u v`. -/
theorem measureReal_le_ge_coe (C : Copula) (u v : unitInterval) :
    C.measure.real {ω : ℝ × ℝ | ω.1 ≤ (u : ℝ) ∧ (v : ℝ) ≤ ω.2} = (u : ℝ) - C u v := by
  rw [measureReal_le_ge_eq_reflectSnd]
  have hset : {ω : ℝ × ℝ | ω.1 ≤ (u : ℝ) ∧ ω.2 ≤ 1 - (v : ℝ)} =
      Set.Iic (u : ℝ) ×ˢ Set.Iic (unitInterval.symm v : ℝ) := by
    ext ⟨a, b⟩; simp [unitInterval.coe_symm_eq]
  rw [hset, ← jointCdf_def, C.reflectSnd.jointCdf_measure, C.reflectSnd.cdf_coe,
    Copula.reflectSnd_apply, unitInterval.symm_symm]

/-- Identification of `copulaRPlus C₁ C₂` with the multivariate copula diagnostic `copulaRInf2`
on `MultivariateCopula 2`. -/
theorem copulaRPlus_eq_copulaRInf2 (C₁ C₂ : Copula) :
    copulaRPlus C₁ C₂ =
      copulaRInf2 (MultivariateCopula.equivBivariate.symm C₁)
        (MultivariateCopula.equivBivariate.symm C₂) := by
  rw [copulaRPlus_def, copulaRInf2_def, copulaRInf_def, localRInf_def]
  congr 1; ext r; simp only [Set.mem_range]
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    let u : Fin 2 → unitInterval :=
      ![Set.projIcc (0 : ℝ) 1 zero_le_one x, Set.projIcc (0 : ℝ) 1 zero_le_one y]
    refine ⟨u, ?_⟩
    have heq (C : Copula) : C.measure.real {ω : ℝ × ℝ | ω.1 ≤ x ∧ ω.2 ≤ y} =
        MultivariateCopula.equivBivariate.symm C u := by
      rw [show {ω : ℝ × ℝ | ω.1 ≤ x ∧ ω.2 ≤ y} = Set.Iic x ×ˢ Set.Iic y by ext ⟨a, b⟩; simp,
        ← jointCdf_def, C.jointCdf_measure, C.cdf_def,
        MultivariateCopula.equivBivariate_symm_apply]; rfl
    rw [← copulaR_def, ← copulaR2_def, copulaR2_eq_twoChainRVal, heq C₁, heq C₂]
  · rintro ⟨u, rfl⟩
    refine ⟨((u 0 : ℝ), (u 1 : ℝ)), ?_⟩
    have heq (C : Copula) : C.measure.real {ω : ℝ × ℝ | ω.1 ≤ (u 0 : ℝ) ∧ ω.2 ≤ (u 1 : ℝ)} =
        MultivariateCopula.equivBivariate.symm C u := by
      rw [show {ω : ℝ × ℝ | ω.1 ≤ (u 0 : ℝ) ∧ ω.2 ≤ (u 1 : ℝ)} =
          Set.Iic (u 0 : ℝ) ×ˢ Set.Iic (u 1 : ℝ) by ext ⟨a, b⟩; simp,
        ← jointCdf_def, C.jointCdf_measure, C.cdf_coe,
        MultivariateCopula.equivBivariate_symm_apply]
    rw [← copulaR_def, ← copulaR2_def, copulaR2_eq_twoChainRVal, heq C₁, heq C₂]

/-- Reflection identity relating the mixed-orthant diagnostic `copulaRMinus` to `copulaRPlus` on
vertically reflected copulas: `R^-_∞(C₁, C₂) = R^+_∞(C₁.reflectSnd, C₂.reflectSnd)`. -/
theorem copulaRMinus_eq_copulaRPlus_reflectSnd (C₁ C₂ : Copula) :
    copulaRMinus C₁ C₂ = copulaRPlus C₁.reflectSnd C₂.reflectSnd := by
  rw [copulaRMinus_def, copulaRPlus_def]; congr 1; ext r; simp only [Set.mem_range]
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨(x, 1 - y), by
      rw [measureReal_le_ge_eq_reflectSnd C₁, measureReal_le_ge_eq_reflectSnd C₂]⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨(x, 1 - y), by
      rw [measureReal_le_ge_eq_reflectSnd C₁ x (1 - y),
        measureReal_le_ge_eq_reflectSnd C₂ x (1 - y), sub_sub_cancel]⟩

/-- Switching from lower-orthant `R^+_∞` to mixed-orthant `R^-_∞` maps the planar PLOD bound
`R^+_∞(Π₂, M₂)` to the mixed-orthant NLOD bound `R^-_∞(W₂, Π₂)`. -/
theorem copulaRPlus_indep_frechetUpper_eq_copulaRMinus :
    copulaRPlus Copula.indep Copula.frechetUpper =
      copulaRMinus Copula.frechetLower Copula.indep := by
  rw [copulaRMinus_eq_copulaRPlus_reflectSnd, Copula.reflectSnd_frechetLower,
    Copula.reflectSnd_indep, copulaRPlus_comm]

/-- Switching from lower-orthant `R^+_∞` to mixed-orthant `R^-_∞` maps the planar NLOD bound
`R^+_∞(W₂, Π₂)` to the mixed-orthant PLOD bound `R^-_∞(Π₂, M₂)`. -/
theorem copulaRPlus_frechetLower_indep_eq_copulaRMinus :
    copulaRPlus Copula.frechetLower Copula.indep =
      copulaRMinus Copula.indep Copula.frechetUpper := by
  rw [copulaRMinus_eq_copulaRPlus_reflectSnd, Copula.reflectSnd_indep,
    Copula.reflectSnd_frechetUpper, copulaRPlus_comm]

end DirectionalBivariate

end Papers.arxiv_2205_06694
