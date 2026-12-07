module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai Ming Chau, Shingyu Leung, "Within-Cluster
   Variability Exponent for Identifying Coherent Structures in Dynamical Systems", arXiv:2212.12647
   (v1), https://arxiv.org/abs/2212.12647. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import Papers.arxiv_2212_12647.AdaptiveRefinement
public import Papers.arxiv_2212_12647.DuffingVdPFlow
public import Papers.arxiv_2212_12647.FlowAndFTLE
public import Papers.arxiv_2212_12647.OnTheFly
public import Papers.arxiv_2212_12647.WCVE

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Forced-Damped Duffing–van der Pol Benchmark (`arXiv:2212.12647`, Section 4.2)

Formalization of the Section 4.2 forced-damped Duffing–van der Pol benchmark equilibria, forced
non-equilibrium theorem, space-time discretization, Finite-Time Lyapunov Exponent (FTLE) bounds,
WCVE / Lloyd / adaptive-refinement / *on-the-fly* clustering pipeline, and standard non-degeneracy
properties from Chau and Leung, *Within-Cluster Variability Exponent for Identifying Coherent
Structures in Dynamical Systems* (`arXiv:2212.12647v1`, `chaleu22_NonFormat.tex`).

The underlying vector field `duffingVdPField`, explicit rectangular Lipschitz constants, quartic
Lyapunov energy trapping `duffingVdPEnergy` / `duffingVdPTrapRadius`, and canonical unclamped
forward flow `duffingVdPFlow` are defined and proved in `DuffingVdPFlow.lean` and re-exported here.
This module also provides the auxiliary box-clamping projection `duffingVdPBoxClamp` and
globally Lipschitz box-clamped extension `duffingVdPBoxField` on `[-2, 2] × [-1.5, 1.5]` together
with compatibility theorems relating `duffingVdPFlow` to `duffingVdPBoxField` on box-contained
orbit segments.

## Main declarations

- **Auxiliary box-clamping and box-contained flow compatibility**:
  `duffingVdPBoxClamp`, `duffingVdPBoxClamp_mem`, `duffingVdPBoxClamp_eq_self`,
  `lipschitzWith_duffingVdPBoxClamp`, `continuous_duffingVdPBoxClamp`, `duffingVdPBoxField`,
  `duffingVdPBoxField_eq_of_mem`, `continuous_duffingVdPBoxField`,
  `lipschitzWith_duffingVdPBoxField`, `norm_duffingVdPBoxField_sub_le`,
  `duffingVdPFlow_eq_flowMap`, `hasDerivAt_duffingVdPFlow_boxed`,
  `hasDerivAt_duffingVdPFlow_of_mem_box`, `hasDerivAt_duffingVdPFlow_of_mem_Icc`,
  `eq_duffingVdPFlow_of_mem_box`, `eq_duffingVdPFlow_global_of_mem_box`, `duffingVdPFlow_inv`.
- **Equilibria and forced non-equilibrium**:
  `duffingVdPField_eq_zero_iff_unforced`, `duffingVdPFlow_eq_self_of_equilibrium`,
  `duffingVdPFlow_zero_eq`, `duffingVdPFlow_one_zero_eq`, `duffingVdPFlow_neg_one_zero_eq`,
  `not_exists_equilibrium_forced`.
- **Benchmark discretization and trajectories**:
  `duffingVdPGridPoint`, `duffingVdPGridPoint_mem_box`, `duffingVdP_benchmark_specs`,
  `duffingVdPTraj`, `duffingVdPTraj_col_eq`, `duffingVdPTraj_col_zero`, `duffingVdPTraj_step_eq`.
- **Deformation, Cauchy–Green, and unclamped FTLE bounds**:
  `duffingVdPDeformationMatrix`, `duffingVdPCauchyGreen`, `duffingVdPFTLE`,
  `isUnit_duffingVdPDeformationMatrix`, `posDef_duffingVdPCauchyGreen`, `duffingVdP_ftle_le`,
  `duffingVdP_ftle_le_of_mem_box`.
- **End-to-end WCVE and standard benchmark verification**:
  `duffingVdP_unforced_wcve_nondegenerate_and_bounds`, `duffingVdPStd_nondegeneracy`.

## Source correspondence

- `chaleu22_NonFormat.tex` (Section 4.2, lines 554–654):
  - Vector field, Jacobian, divergence, and unclamped forward flow (lines 339, 641–645): see
    `DuffingVdPFlow.lean`.
  - Computational initial domain `[-2, 2] × [-1.5, 1.5]`, `401 × 301` mesh (`Δx = Δy = 1/100`),
    time step `Δt = 0.1`, horizon `T = 10` (lines 570, 645): `duffingVdPGridPoint`,
    `duffingVdPGridPoint_mem_box`, `duffingVdP_benchmark_specs`.
  - Unforced equilibria and forced non-equilibrium: `duffingVdPField_eq_zero_iff_unforced`,
    `not_exists_equilibrium_forced`.
  - FTLE, `k`-means WCVE, adaptive refinement (`N = 3`), and *on-the-fly* evaluation
    (lines 557–653): `duffingVdPTraj`, `duffingVdPTraj_step_eq`, `duffingVdPDeformationMatrix`,
    `duffingVdPCauchyGreen`, `duffingVdPFTLE`, `duffingVdP_ftle_le`,
    `duffingVdP_ftle_le_of_mem_box`, `duffingVdP_unforced_wcve_nondegenerate_and_bounds`,
    `duffingVdPStd_nondegeneracy`.

## Formalization Notes

- **Forward completeness of the unbounded Duffing–van der Pol ODE**: because `[-2, 2] × [-1.5, 1.5]`
  is the initial sampling domain rather than a forward-invariant set (Section 4, line 339 notes the
  field is unbounded), all trajectory, deformation, and FTLE theorems use the canonical unclamped
  forward flow `duffingVdPFlow` constructed in `DuffingVdPFlow.lean`. The auxiliary box-clamping
  extension `duffingVdPBoxField` is retained solely to bridge box-contained orbit segments with
  `flowMap (duffingVdPBoxField params)`.
- **Minor spelling in subsection heading**: line 554 writes "Duffing van del Pol" instead of
  "Duffing van der Pol".
- **Adaptive refinement divisibility for `n = 100`**: Figure 20 uses `N = 3` dyadic refinement
  levels with `n = 100` (`Δt = 0.1`, `T = 10`), where `2^3 = 8 ∤ 100`; under the
  endpoint-preserving subsampling count `subsampleLen 100 3 = 100 / 8 + 1 = 13`, the general
  coarse-to-fine WCSS machinery applies without requiring `2^N ∣ n`.
-/

public section

namespace Papers.arxiv_2212_12647

open Filter Function Metric Real Set Topology
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

section BoxExtensionAndCompatibility

/-- Componentwise $1$-Lipschitz box projection onto `duffingVdPBox`
(`[-2, 2] × [-1.5, 1.5]`). -/
@[expose] def duffingVdPBoxClamp (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![max (-2 : ℝ) (min 2 (p 0)), max (-1.5 : ℝ) (min 1.5 (p 1))]

lemma duffingVdPBoxClamp_def (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPBoxClamp p =
      WithLp.toLp 2 ![max (-2 : ℝ) (min 2 (p 0)), max (-1.5 : ℝ) (min 1.5 (p 1))] := rfl

@[simp, grind =]
lemma duffingVdPBoxClamp_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPBoxClamp p 0 = max (-2 : ℝ) (min 2 (p 0)) := rfl

@[simp, grind =]
lemma duffingVdPBoxClamp_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPBoxClamp p 1 = max (-1.5 : ℝ) (min 1.5 (p 1)) := rfl

/-- `duffingVdPBoxClamp p` always belongs to `duffingVdPBox`. -/
theorem duffingVdPBoxClamp_mem (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPBoxClamp p ∈ duffingVdPBox := by
  rw [mem_duffingVdPBox_iff, duffingVdPBoxClamp_apply_zero, duffingVdPBoxClamp_apply_one]
  exact ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

/-- `duffingVdPBoxClamp` acts as the identity on `duffingVdPBox`. -/
theorem duffingVdPBoxClamp_eq_self {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ duffingVdPBox) :
    duffingVdPBoxClamp p = p := by
  rw [mem_duffingVdPBox_iff] at hp
  ext i
  fin_cases i
  · simp [min_eq_right hp.1.2, max_eq_right hp.1.1]
  · simp [min_eq_right hp.2.2, max_eq_right hp.2.1]

private lemma abs_clamp_sub_le (a b x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total x b with hxb | hbx <;> rcases le_total y b with hyb | hby
    · rw [min_eq_right hxb, min_eq_right hyb]
    · rw [min_eq_right hxb, min_eq_left hby, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · rw [min_eq_left hbx, min_eq_right hyb, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · rw [min_eq_left hbx, min_eq_left hby, sub_self, abs_zero]
      exact abs_nonneg _
  have hmax : |max a (min b x) - max a (min b y)| ≤ |min b x - min b y| := by
    rcases le_total a (min b x) with hax | hxa <;>
      rcases le_total a (min b y) with hay | hya
    · rw [max_eq_right hax, max_eq_right hay]
    · rw [max_eq_right hax, max_eq_left hya, abs_le]
      constructor <;> linarith [le_abs_self (min b x - min b y), neg_le_abs (min b x - min b y)]
    · rw [max_eq_left hxa, max_eq_right hay, abs_le]
      constructor <;> linarith [le_abs_self (min b x - min b y), neg_le_abs (min b x - min b y)]
    · rw [max_eq_left hxa, max_eq_left hya, sub_self, abs_zero]
      exact abs_nonneg _
  exact hmax.trans hmin

/-- `duffingVdPBoxClamp` is globally $1$-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_duffingVdPBoxClamp : LipschitzWith 1 duffingVdPBoxClamp := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖duffingVdPBoxClamp p - duffingVdPBoxClamp q‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, duffingVdPBoxClamp_apply_zero,
      duffingVdPBoxClamp_apply_one]
    have h0 : |max (-2 : ℝ) (min 2 (p 0)) - max (-2 : ℝ) (min 2 (q 0))| ^ 2 ≤
        |p 0 - q 0| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_sub_le (-2) 2 (p 0) (q 0)) 2
    have h1 : |max (-1.5 : ℝ) (min 1.5 (p 1)) - max (-1.5 : ℝ) (min 1.5 (q 1))| ^ 2 ≤
        |p 1 - q 1| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_sub_le (-1.5) 1.5 (p 1) (q 1)) 2
    exact add_le_add h0 h1
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Global continuity of `duffingVdPBoxClamp`. -/
theorem continuous_duffingVdPBoxClamp : Continuous duffingVdPBoxClamp :=
  lipschitzWith_duffingVdPBoxClamp.continuous

/-- Globally Lipschitz extension of `duffingVdPField` obtained by clamping spatial inputs to
`duffingVdPBox`. -/
@[expose] noncomputable def duffingVdPBoxField (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  duffingVdPField params t (duffingVdPBoxClamp p)

lemma duffingVdPBoxField_def (params : DuffingVdPParams) (t : ℝ) :
    duffingVdPBoxField params t = fun p ↦ duffingVdPField params t (duffingVdPBoxClamp p) := rfl

@[simp, grind =]
lemma duffingVdPBoxField_apply (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPBoxField params t p = duffingVdPField params t (duffingVdPBoxClamp p) := rfl

/-- On `duffingVdPBox`, `duffingVdPBoxField` agrees identically with the unclamped field
`duffingVdPField`. -/
theorem duffingVdPBoxField_eq_of_mem (params : DuffingVdPParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ duffingVdPBox) :
    duffingVdPBoxField params t p = duffingVdPField params t p := by
  rw [duffingVdPBoxField_apply, duffingVdPBoxClamp_eq_self hp]

/-- Joint continuity of `(t, p) ↦ duffingVdPBoxField params t p` on `ℝ × ℝ²`. -/
theorem continuous_duffingVdPBoxField (params : DuffingVdPParams) :
    Continuous (Function.uncurry (duffingVdPBoxField params)) :=
  (contDiff_duffingVdPField params).continuous.comp
    (continuous_fst.prodMk (continuous_duffingVdPBoxClamp.comp continuous_snd))

/-- Global spatial `LipschitzWith` bound for `duffingVdPBoxField` with constant
`duffingVdPBoxLipConst params`. -/
theorem lipschitzWith_duffingVdPBoxField (params : DuffingVdPParams) (t : ℝ) :
    LipschitzWith (duffingVdPBoxLipConst params).toNNReal (duffingVdPBoxField params t) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  have h1 := lipschitzOnWith_iff_dist_le_mul.mp (lipschitzOnWith_duffingVdPField_box params t)
    _ (duffingVdPBoxClamp_mem p) _ (duffingVdPBoxClamp_mem q)
  have h2 := lipschitzWith_duffingVdPBoxClamp.dist_le_mul p q
  rw [NNReal.coe_one, one_mul] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _))

/-- Norm inequality form of the global spatial Lipschitz bound for `duffingVdPBoxField`. -/
theorem norm_duffingVdPBoxField_sub_le (params : DuffingVdPParams) (t : ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖duffingVdPBoxField params t p - duffingVdPBoxField params t q‖ ≤
      duffingVdPBoxLipConst params * ‖p - q‖ := by
  have h := (lipschitzWith_duffingVdPBoxField params t).dist_le_mul p q
  rwa [Real.coe_toNNReal _ (duffingVdPBoxLipConst_nonneg params), dist_eq_norm, dist_eq_norm] at h

private lemma norm_le_three_of_mem_duffingVdPBox {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ duffingVdPBox) : ‖p‖ ≤ 3 := by
  rw [mem_duffingVdPBox_iff] at hp
  have h0 : |p 0| ≤ 2 := abs_le.mpr hp.1
  have h1 : |p 1| ≤ 1.5 := abs_le.mpr hp.2
  have hsq : ‖p‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (p 0), sq_abs (p 1), abs_nonneg (p 0), abs_nonneg (p 1)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq

/-- **Exact unclamped ODE correspondence on box-contained orbits**: for `0 < params.beta` and
`0 ≤ params.mu`, if `duffingVdPFlow params s p₀` remains inside `duffingVdPBox` on `uIcc s t`, then
it solves the exact unclamped Duffing–van der Pol ODE at `t`. -/
theorem hasDerivAt_duffingVdPFlow_of_mem_box {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu) {s t : ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hbox : ∀ τ ∈ uIcc s t, duffingVdPFlow params s p₀ τ ∈ duffingVdPBox) :
    HasDerivAt (duffingVdPFlow params s p₀)
      (duffingVdPField params t (duffingVdPFlow params s p₀ t)) t :=
  hasDerivAt_duffingVdPFlow_of_norm_le hbeta hmu s p₀
    (norm_le_three_of_mem_duffingVdPBox (hbox t right_mem_uIcc))

/-- **Unclamped ODE correspondence on `[a, b]`**: for `0 < params.beta` and `0 ≤ params.mu`, if
`duffingVdPFlow params s p₀` stays in `duffingVdPBox` on `[a, b]`, it solves the exact unclamped
ODE at every `t ∈ [a, b]`. -/
theorem hasDerivAt_duffingVdPFlow_of_mem_Icc {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu) {a b s : ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hbox : ∀ τ ∈ Icc a b, duffingVdPFlow params s p₀ τ ∈ duffingVdPBox)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (duffingVdPFlow params s p₀)
      (duffingVdPField params t (duffingVdPFlow params s p₀ t)) t :=
  hasDerivAt_duffingVdPFlow_of_norm_le hbeta hmu s p₀
    (norm_le_three_of_mem_duffingVdPBox (hbox t ht))

/-- **Box-clamped ODE derivative on box-contained orbits**: for `0 < params.beta` and
`0 ≤ params.mu`, if `duffingVdPFlow params s p₀` stays inside `duffingVdPBox` on `uIcc s t`, then
at `t` its derivative agrees with `duffingVdPBoxField`. -/
theorem hasDerivAt_duffingVdPFlow_boxed {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu) {s t : ℝ}
    (p₀ : EuclideanSpace ℝ (Fin 2))
    (hbox : ∀ τ ∈ uIcc s t, duffingVdPFlow params s p₀ τ ∈ duffingVdPBox) :
    HasDerivAt (duffingVdPFlow params s p₀)
      (duffingVdPBoxField params t (duffingVdPFlow params s p₀ t)) t := by
  rw [duffingVdPBoxField_eq_of_mem params t (hbox t right_mem_uIcc)]
  exact hasDerivAt_duffingVdPFlow_of_mem_box hbeta hmu hbox

/-- **Agreement with `flowMap (duffingVdPBoxField params)` on box-contained orbits**: for
`0 < params.beta`, `0 ≤ params.mu`, and `s, t ∈ [a, b]`, if `duffingVdPFlow params s p₀` remains
inside `duffingVdPBox` on `uIcc s t`, then it coincides with
`flowMap (duffingVdPBoxField params) a b s p₀ t`. -/
theorem duffingVdPFlow_eq_flowMap {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hbox : ∀ τ ∈ uIcc s t, duffingVdPFlow params s p₀ τ ∈ duffingVdPBox) :
    duffingVdPFlow params s p₀ t = flowMap (duffingVdPBoxField params) a b s p₀ t := by
  have hs_u : s ∈ Icc (min s t) (max s t) := left_mem_uIcc
  have ht_u : t ∈ Icc (min s t) (max s t) := right_mem_uIcc
  have heq := eq_flowMap_of_hasDerivAt hs_u (continuous_duffingVdPBoxField params).continuousOn
    (fun τ _ y z ↦ norm_duffingVdPBoxField_sub_le params τ y z)
    (continuous_duffingVdPFlow hbeta hmu s p₀).continuousOn
    (duffingVdPFlow_init params s p₀)
    (fun τ hτ ↦ by
      have hτ_u : τ ∈ uIcc s t := Ioo_subset_Icc_self hτ
      rw [duffingVdPBoxField_eq_of_mem params τ (hbox τ hτ_u)]
      exact hasDerivAt_duffingVdPFlow_of_norm_le hbeta hmu s p₀
        (norm_le_three_of_mem_duffingVdPBox (hbox τ hτ_u))) ht_u
  have hglob1 : flowMap (duffingVdPBoxField params) (min s t) (max s t) s p₀ t =
      flowMapGlobal (duffingVdPBoxField params) s p₀ t :=
    (flowMapGlobal_eq_flowMap hs_u ht_u (continuous_duffingVdPBoxField params).continuousOn
      (fun τ _ y z ↦ norm_duffingVdPBoxField_sub_le params τ y z) p₀).symm
  have hglob2 : flowMapGlobal (duffingVdPBoxField params) s p₀ t =
      flowMap (duffingVdPBoxField params) a b s p₀ t :=
    flowMapGlobal_eq_flowMap hs ht (continuous_duffingVdPBoxField params).continuousOn
      (fun τ _ y z ↦ norm_duffingVdPBoxField_sub_le params τ y z) p₀
  exact heq.trans (hglob1.trans hglob2)

/-- **Uniqueness of box-contained unclamped solutions on `[a, b]`**: for `0 < params.beta` and
`0 ≤ params.mu`, any continuous solution `γ` to the unclamped Duffing–van der Pol ODE on `[a, b]`
with `γ s = p₀` (`s ∈ [a, b]`) that remains inside `duffingVdPBox` agrees identically with
`duffingVdPFlow params s p₀` on `[a, b]`. -/
theorem eq_duffingVdPFlow_of_mem_box {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu) {a b s : ℝ}
    (hs : s ∈ Icc a b) {p₀ : EuclideanSpace ℝ (Fin 2)} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_init : γ s = p₀)
    (hγ_box : ∀ τ ∈ Icc a b, γ τ ∈ duffingVdPBox)
    (hγ_deriv : ∀ τ ∈ Ioo a b, HasDerivAt γ (duffingVdPField params τ (γ τ)) τ) :
    EqOn γ (duffingVdPFlow params s p₀) (Icc a b) :=
  eq_duffingVdPFlow_of_norm_le_Icc hbeta hmu hs hγ_cont hγ_init
    (fun τ hτ ↦ norm_le_three_of_mem_duffingVdPBox (hγ_box τ hτ)) hγ_deriv

/-- **Global uniqueness of box-contained unclamped solutions**: for `0 < params.beta` and
`0 ≤ params.mu`, any solution `γ` defined on `ℝ` with `γ s = p₀` remaining inside
`duffingVdPBox` for all `t : ℝ` coincides globally with `duffingVdPFlow params s p₀`. -/
theorem eq_duffingVdPFlow_global_of_mem_box {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu) {s : ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ_init : γ s = p₀)
    (hγ_box : ∀ τ : ℝ, γ τ ∈ duffingVdPBox)
    (hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (duffingVdPField params τ (γ τ)) τ) (t : ℝ) :
    γ t = duffingVdPFlow params s p₀ t := by
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun τ ↦ (hγ_deriv τ).continuousAt
  exact eq_duffingVdPFlow_of_mem_box hbeta hmu (left_mem_uIcc : s ∈ uIcc s t)
    hcont.continuousOn hγ_init (fun τ _ ↦ hγ_box τ) (fun τ _ ↦ hγ_deriv τ) right_mem_uIcc

/-- **Inverse flow law on box-contained orbits**: for `0 < params.beta` and `0 ≤ params.mu`, if
`duffingVdPFlow params t₀ p₀` remains inside `duffingVdPBox` on `uIcc t₀ s`, then flowing from `s`
back to `t₀` recovers `p₀`. -/
theorem duffingVdPFlow_inv {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu) (t₀ s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2))
    (hbox : ∀ τ ∈ uIcc t₀ s, duffingVdPFlow params t₀ p₀ τ ∈ duffingVdPBox) :
    duffingVdPFlow params s (duffingVdPFlow params t₀ p₀ s) t₀ = p₀ := by
  have heq := eq_duffingVdPFlow_of_mem_box hbeta hmu (s := s) (right_mem_uIcc : s ∈ uIcc t₀ s)
    (continuous_duffingVdPFlow hbeta hmu t₀ p₀).continuousOn rfl hbox
    (fun τ hτ ↦ hasDerivAt_duffingVdPFlow_of_mem_Icc hbeta hmu hbox (Ioo_subset_Icc_self hτ))
  have ht₀ := heq (left_mem_uIcc : t₀ ∈ uIcc t₀ s)
  rw [← ht₀, duffingVdPFlow_init]

end BoxExtensionAndCompatibility

section DynamicsAndWCVE

/-- **Unforced equilibria classification**: when `params.alpha = 1`, `params.beta = 1`, and
`params.amp = 0`, `duffingVdPField params t p = 0` holds if and only if `p 1 = 0` and
`p 0 ∈ {0, 1, -1}`. -/
theorem duffingVdPField_eq_zero_iff_unforced {params : DuffingVdPParams}
    (halpha : params.alpha = 1) (hbeta : params.beta = 1) (hamp : params.amp = 0)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPField params t p = 0 ↔ p 1 = 0 ∧ (p 0 = 0 ∨ p 0 = 1 ∨ p 0 = -1) := by
  constructor
  · intro hp
    have h0 : duffingVdPField params t p 0 = 0 := by rw [hp]; rfl
    have h1 : duffingVdPField params t p 1 = 0 := by rw [hp]; rfl
    rw [duffingVdPField_apply_zero] at h0
    rw [duffingVdPField_apply_one, halpha, hbeta, hamp, h0] at h1
    have hfac : p 0 * (1 - p 0) * (1 + p 0) = 0 := by linarith
    refine ⟨h0, ?_⟩
    rcases mul_eq_zero.mp hfac with h01 | h2
    · rcases mul_eq_zero.mp h01 with hx | h1x
      · exact Or.inl hx
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro ⟨hy, hx⟩
    ext i
    fin_cases i
    · change duffingVdPField params t p 0 = 0
      simp [hy]
    · change duffingVdPField params t p 1 = 0
      rw [duffingVdPField_apply_one, halpha, hbeta, hamp, hy]
      rcases hx with hx | hx | hx <;> rw [hx] <;> norm_num

/-- Every equilibrium point `p₀` satisfying `∀ τ, duffingVdPField params τ p₀ = 0` is a fixed
point of the unclamped forward flow `duffingVdPFlow params s p₀ t` for all `s ≤ t`. -/
theorem duffingVdPFlow_eq_self_of_equilibrium {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hzero : ∀ τ : ℝ, duffingVdPField params τ p₀ = 0) {s t : ℝ} (hst : s ≤ t) :
    duffingVdPFlow params s p₀ t = p₀ := by
  have heq := eq_duffingVdPFlow_of_hasDerivAt hbeta hmu (s := s) (T := t)
    (γ := fun _ ↦ p₀) continuousOn_const rfl
    (fun τ _ ↦ by rw [hzero τ]; exact hasDerivAt_const τ p₀)
  exact (heq ⟨hst, le_rfl⟩).symm

/-- In the unforced regime (`α = β = 1, μ ≥ 0, amp = 0`), the origin `(0, 0)` is fixed for all
`s ≤ t` by `duffingVdPFlow`. -/
theorem duffingVdPFlow_zero_eq {params : DuffingVdPParams}
    (halpha : params.alpha = 1) (hbeta : params.beta = 1) (hmu : 0 ≤ params.mu)
    (hamp : params.amp = 0) {s t : ℝ} (hst : s ≤ t) :
    duffingVdPFlow params s 0 t = 0 :=
  duffingVdPFlow_eq_self_of_equilibrium (by rw [hbeta]; norm_num) hmu
    (fun τ ↦ (duffingVdPField_eq_zero_iff_unforced halpha hbeta hamp τ 0).mpr
      ⟨rfl, Or.inl rfl⟩) hst

/-- In the unforced regime (`α = β = 1, μ ≥ 0, amp = 0`), the equilibrium `(1, 0)` is fixed for
all `s ≤ t` by `duffingVdPFlow`. -/
theorem duffingVdPFlow_one_zero_eq {params : DuffingVdPParams}
    (halpha : params.alpha = 1) (hbeta : params.beta = 1) (hmu : 0 ≤ params.mu)
    (hamp : params.amp = 0) {s t : ℝ} (hst : s ≤ t) :
    duffingVdPFlow params s (WithLp.toLp 2 ![1, 0]) t = WithLp.toLp 2 ![1, 0] :=
  duffingVdPFlow_eq_self_of_equilibrium (by rw [hbeta]; norm_num) hmu
    (fun τ ↦ (duffingVdPField_eq_zero_iff_unforced halpha hbeta hamp τ _).mpr
      ⟨rfl, Or.inr (Or.inl rfl)⟩) hst

/-- In the unforced regime (`α = β = 1, μ ≥ 0, amp = 0`), the equilibrium `(-1, 0)` is fixed for
all `s ≤ t` by `duffingVdPFlow`. -/
theorem duffingVdPFlow_neg_one_zero_eq {params : DuffingVdPParams}
    (halpha : params.alpha = 1) (hbeta : params.beta = 1) (hmu : 0 ≤ params.mu)
    (hamp : params.amp = 0) {s t : ℝ} (hst : s ≤ t) :
    duffingVdPFlow params s (WithLp.toLp 2 ![-1, 0]) t = WithLp.toLp 2 ![-1, 0] :=
  duffingVdPFlow_eq_self_of_equilibrium (by rw [hbeta]; norm_num) hmu
    (fun τ ↦ (duffingVdPField_eq_zero_iff_unforced halpha hbeta hamp τ _).mpr
      ⟨rfl, Or.inr (Or.inr rfl)⟩) hst

/-- **Forced non-equilibrium theorem**: whenever `0 < params.beta`, `0 ≤ params.mu`,
`params.amp ≠ 0`, and `params.omega ≠ 0`, there is no point `p` with `∀ t, duffingVdPField params t
p = 0`, no constant forward orbit of `duffingVdPFlow`, and no constant global solution to the
unclamped Duffing–van der Pol ODE. -/
theorem not_exists_equilibrium_forced {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu)
    (hamp : params.amp ≠ 0) (homega : params.omega ≠ 0) :
    (¬ ∃ p : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, duffingVdPField params t p = 0) ∧
    (¬ ∃ (s : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)),
      ∀ τ ≥ s, duffingVdPFlow params s p₀ τ = p₀) ∧
    (¬ ∃ (p₀ : EuclideanSpace ℝ (Fin 2)) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ t : ℝ, HasDerivAt γ (duffingVdPField params t (γ t)) t) ∧ ∀ t : ℝ, γ t = p₀) := by
  have hamp_of_Ioi : ∀ (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)),
      (∀ t > a, duffingVdPField params t q = 0) → False := by
    intro a q hq
    obtain ⟨n : ℤ, hn⟩ : ∃ n : ℤ,
        a < (2 * (n : ℝ) * Real.pi) / params.omega ∧
          a < (2 * (n : ℝ) * Real.pi + Real.pi / 2) / params.omega := by
      rcases lt_or_gt_of_ne homega with hw | hw
      · obtain ⟨n, hn⟩ := exists_int_lt ((a * params.omega - Real.pi / 2) / (2 * Real.pi))
        refine ⟨n, ?_, ?_⟩
        · rw [lt_div_iff_of_neg hw]
          have h1 : (n : ℝ) * (2 * Real.pi) < a * params.omega - Real.pi / 2 :=
            (lt_div_iff₀ (by positivity)).mp hn
          linarith [Real.pi_pos]
        · rw [lt_div_iff_of_neg hw]
          have h1 : (n : ℝ) * (2 * Real.pi) < a * params.omega - Real.pi / 2 :=
            (lt_div_iff₀ (by positivity)).mp hn
          linarith
      · obtain ⟨n, hn⟩ := exists_int_gt ((a * params.omega) / (2 * Real.pi))
        refine ⟨n, ?_, ?_⟩
        · rw [lt_div_iff₀ hw]
          have h1 : a * params.omega < (n : ℝ) * (2 * Real.pi) :=
            (div_lt_iff₀ (by positivity)).mp hn
          linarith
        · rw [lt_div_iff₀ hw]
          have h1 : a * params.omega < (n : ℝ) * (2 * Real.pi) :=
            (div_lt_iff₀ (by positivity)).mp hn
          linarith [Real.pi_pos]
    let t₁ : ℝ := (2 * (n : ℝ) * Real.pi) / params.omega
    let t₂ : ℝ := (2 * (n : ℝ) * Real.pi + Real.pi / 2) / params.omega
    have hq1 : duffingVdPField params t₁ q 1 = 0 := by rw [hq t₁ hn.1]; rfl
    have hq2 : duffingVdPField params t₂ q 1 = 0 := by rw [hq t₂ hn.2]; rfl
    have hw1 : params.omega * t₁ = 0 + (n : ℝ) * (2 * Real.pi) := by
      dsimp [t₁]; field_simp [homega]; ring
    have hw2 : params.omega * t₂ = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
      dsimp [t₂]; field_simp [homega]; ring
    rw [duffingVdPField_apply_one, hw1, Real.sin_add_int_mul_two_pi, Real.sin_zero,
      mul_zero, add_zero] at hq1
    rw [duffingVdPField_apply_one, hw2, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two,
      mul_one, hq1, zero_add] at hq2
    exact hamp hq2
  have hno_field : ¬ ∃ p : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, duffingVdPField params t p = 0 :=
    fun ⟨p, hp⟩ ↦ hamp_of_Ioi 0 p (fun t _ ↦ hp t)
  refine ⟨hno_field, ?_, ?_⟩
  · rintro ⟨s, p₀, hconst⟩
    refine hamp_of_Ioi s p₀ (fun t ht ↦ ?_)
    have hev : (fun _ : ℝ ↦ p₀) =ᶠ[𝓝 t] duffingVdPFlow params s p₀ :=
      Filter.Eventually.mono (Ioi_mem_nhds ht) (fun τ hτ ↦ (hconst τ hτ.le).symm)
    have hd := (hasDerivAt_duffingVdPFlow hbeta hmu s p₀ ht).congr_of_eventuallyEq hev
    rw [hconst t ht.le] at hd
    exact hd.unique (hasDerivAt_const t p₀)
  · rintro ⟨p₀, γ, hderiv, hconst⟩
    apply hno_field
    refine ⟨p₀, fun t ↦ ?_⟩
    have hd := (hderiv t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ (hconst τ).symm)
    rw [hconst t] at hd
    exact hd.unique (hasDerivAt_const t p₀)

/-- Benchmark spatial sampling grid point `(-2 + i / 100, -1.5 + j / 100)` on
`[-2, 2] × [-1.5, 1.5]` with mesh size `Δx = Δy = 1 / 100`. -/
@[expose] noncomputable def duffingVdPGridPoint (i : Fin 401) (j : Fin 301) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2 + (i : ℝ) / 100, -1.5 + (j : ℝ) / 100]

lemma duffingVdPGridPoint_def (i : Fin 401) (j : Fin 301) :
    duffingVdPGridPoint i j = WithLp.toLp 2 ![-2 + (i : ℝ) / 100, -1.5 + (j : ℝ) / 100] := rfl

@[simp, grind =]
lemma duffingVdPGridPoint_apply_zero (i : Fin 401) (j : Fin 301) :
    duffingVdPGridPoint i j 0 = -2 + (i : ℝ) / 100 := rfl

@[simp, grind =]
lemma duffingVdPGridPoint_apply_one (i : Fin 401) (j : Fin 301) :
    duffingVdPGridPoint i j 1 = -1.5 + (j : ℝ) / 100 := rfl

/-- Every benchmark grid point `duffingVdPGridPoint i j` lies inside `duffingVdPBox`. -/
theorem duffingVdPGridPoint_mem_box (i : Fin 401) (j : Fin 301) :
    duffingVdPGridPoint i j ∈ duffingVdPBox := by
  rw [mem_duffingVdPBox_iff, duffingVdPGridPoint_apply_zero, duffingVdPGridPoint_apply_one]
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hi400 : (i : ℝ) ≤ 400 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj300 : (j : ℝ) ≤ 300 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Quantitative verification of the Section 4.2 benchmark discretization specifications:
`401 * 301 = 120701` spatial grid points with corner endpoints `(-2, -1.5)` and `(2, 1.5)`,
time step `Δt = 10 / 100 = 0.1`, initial/terminal grid times `0` and `10`, and
`timeGrid 0 10 100 i ∈ [0, 10]`. -/
theorem duffingVdP_benchmark_specs :
    401 * 301 = 120701 ∧
      duffingVdPGridPoint 0 0 = WithLp.toLp 2 ![-2, -1.5] ∧
      duffingVdPGridPoint (Fin.last 400) (Fin.last 300) = WithLp.toLp 2 ![2, 1.5] ∧
      timeStep 10 100 = 0.1 ∧
      timeGrid 0 10 100 0 = 0 ∧
      timeGrid 0 10 100 (Fin.last 100) = 10 ∧
      ∀ i : Fin 101, timeGrid 0 10 100 i ∈ Icc (0 : ℝ) 10 := by
  refine ⟨by norm_num, ?_, ?_, ?_, timeGrid_zero 0 10 100, ?_, ?_⟩
  · ext r; fin_cases r <;> simp
  · ext r; fin_cases r <;> simp <;> norm_num
  · rw [timeStep_apply]; norm_num
  · simpa only [zero_add] using timeGrid_last 0 10 (by decide : (100 : ℕ) ≠ 0)
  · intro i
    simpa only [zero_add] using timeGrid_mem_Icc (t₀ := 0) (T := 10) (by norm_num)
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ 100 i

/-- Discrete trajectory matrix `Matrix (Fin 2) (Fin (n + 1)) ℝ` generated by the unclamped
forward flow `duffingVdPFlow` along `timeGrid t₀ T n`. -/
@[expose] noncomputable def duffingVdPTraj (params : DuffingVdPParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin (n + 1)) ℝ :=
  Matrix.of fun r i ↦ duffingVdPFlow params t₀ x₀ (timeGrid t₀ T n i) r

lemma duffingVdPTraj_def (params : DuffingVdPParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPTraj params t₀ T n x₀ =
      Matrix.of fun r i ↦ duffingVdPFlow params t₀ x₀ (timeGrid t₀ T n i) r := rfl

@[simp, grind =]
lemma duffingVdPTraj_apply (params : DuffingVdPParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) (i : Fin (n + 1)) :
    duffingVdPTraj params t₀ T n x₀ r i =
      duffingVdPFlow params t₀ x₀ (timeGrid t₀ T n i) r := rfl

/-- Column `i` of `duffingVdPTraj` equals `duffingVdPFlow params t₀ x₀ (timeGrid t₀ T n i)`. -/
theorem duffingVdPTraj_col_eq (params : DuffingVdPParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin (n + 1)) :
    trajectoryCol (duffingVdPTraj params t₀ T n x₀) i =
      duffingVdPFlow params t₀ x₀ (timeGrid t₀ T n i) := by
  ext r
  rw [trajectoryCol_apply, duffingVdPTraj_apply params]

/-- Initial column `0` of `duffingVdPTraj` equals `x₀`. -/
theorem duffingVdPTraj_col_zero (params : DuffingVdPParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    trajectoryCol (duffingVdPTraj params t₀ T n x₀) 0 = x₀ := by
  rw [duffingVdPTraj_col_eq params, timeGrid_zero, duffingVdPFlow_init params]

/-- **Stepwise flow composition on `duffingVdPTraj`**: for `0 < params.beta`, `0 ≤ params.mu`,
and `0 ≤ T`, advancing column `i.castSucc` along `duffingVdPFlow` from
`timeGrid t₀ T n i.castSucc` to `timeGrid t₀ T n i.succ` reproduces column `i.succ`. -/
theorem duffingVdPTraj_step_eq {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) (t₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    duffingVdPFlow params (timeGrid t₀ T n i.castSucc)
        (trajectoryCol (duffingVdPTraj params t₀ T n x₀) i.castSucc)
        (timeGrid t₀ T n i.succ) =
      trajectoryCol (duffingVdPTraj params t₀ T n x₀) i.succ := by
  rw [duffingVdPTraj_col_eq, duffingVdPTraj_col_eq]
  have ht₀s : t₀ ≤ timeGrid t₀ T n i.castSucc := by
    rw [timeGrid_apply]
    have hnn : 0 ≤ (i.castSucc : ℝ) * (T / (n : ℝ)) := by positivity
    linarith
  have hst : timeGrid t₀ T n i.castSucc ≤ timeGrid t₀ T n i.succ := by
    rw [timeGrid_apply, timeGrid_apply]
    have hn_le : (i.castSucc : ℝ) ≤ (i.succ : ℝ) := by exact_mod_cast Nat.le_succ i.1
    have hstep_nn : 0 ≤ T / (n : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_right hn_le hstep_nn]
  exact duffingVdPFlow_comp hbeta hmu ht₀s hst x₀

/-- Spatial deformation matrix `\nabla \Phi_{t_0}^t(x)` of the unclamped Duffing–van der Pol
forward flow `duffingVdPFlow`. -/
@[expose] noncomputable def duffingVdPDeformationMatrix (params : DuffingVdPParams)
    (t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.deformationMatrix (fun y ↦ duffingVdPFlow params t₀ y t) x

/-- Right Cauchy–Green deformation tensor `\Delta_{t_0}^t(x)` of the unclamped
Duffing–van der Pol forward flow `duffingVdPFlow`. -/
@[expose] noncomputable def duffingVdPCauchyGreen (params : DuffingVdPParams)
    (t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.rightCauchyGreen (duffingVdPDeformationMatrix params t₀ t x)

/-- Finite-Time Lyapunov Exponent `\sigma_{t_0}^t(x)` of the unclamped Duffing–van der Pol
forward flow `duffingVdPFlow`. -/
@[expose] noncomputable def duffingVdPFTLE (params : DuffingVdPParams)
    (t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Matrix.ftle
    (Real.sqrt ((Matrix.posSemidef_rightCauchyGreen
      (duffingVdPDeformationMatrix params t₀ t x)).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩))
    |t - t₀|

/-- Automatic invertibility of the deformation matrix `duffingVdPDeformationMatrix` of the
unclamped Duffing–van der Pol flow for `0 < params.beta`, `0 ≤ params.mu`, and `t₀ ≤ t`. -/
theorem isUnit_duffingVdPDeformationMatrix {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {t₀ t : ℝ} (ht : t₀ ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    IsUnit (duffingVdPDeformationMatrix params t₀ t x) :=
  isUnit_deformationMatrix_duffingVdPFlow hbeta hmu ht x

/-- Positive definiteness of `duffingVdPCauchyGreen` for the unclamped Duffing–van der Pol flow
when `0 < params.beta`, `0 ≤ params.mu`, and `t₀ ≤ t`. -/
theorem posDef_duffingVdPCauchyGreen {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {t₀ t : ℝ} (ht : t₀ ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    (duffingVdPCauchyGreen params t₀ t x).PosDef :=
  Matrix.posDef_rightCauchyGreen_of_isUnit (isUnit_duffingVdPDeformationMatrix hbeta hmu ht x)

private lemma duffingVdPFTLE_le_of_fderiv_le {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu) {t₀ t K : ℝ} (ht : t₀ < t)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hfd : ‖fderiv ℝ (fun y ↦ duffingVdPFlow params t₀ y t) x‖ ≤ Real.exp (K * (t - t₀))) :
    duffingVdPFTLE params t₀ t x ≤ K := by
  have hT : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht.ne')
  have hpd := posDef_duffingVdPCauchyGreen hbeta hmu ht.le x
  set lamMax := hpd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hlam_pos : 0 < lamMax := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    change 0 < hpd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    rw [← hpd.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩]
    exact hpd.eigenvalues_pos (e ⟨0, Fintype.card_pos⟩)
  have hsqrt_pos : 0 < Real.sqrt lamMax := Real.sqrt_pos.mpr hlam_pos
  have hT_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hpd.isHermitian
  set eigBasis := hT_sym.eigenvectorBasis finrank_euclideanSpace
  set e₀ := eigBasis ⟨0, Fintype.card_pos⟩
  have he₀_norm : ‖e₀‖ = 1 := eigBasis.orthonormal.1 ⟨0, Fintype.card_pos⟩
  have heig : (duffingVdPCauchyGreen params t₀ t x).toEuclideanLin e₀ = lamMax • e₀ :=
    hT_sym.apply_eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
  have he₀_stretch :
      ‖(duffingVdPDeformationMatrix params t₀ t x).toEuclideanLin e₀‖ = Real.sqrt lamMax := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Matrix.inner_rightCauchyGreen_toEuclideanLin,
      ← duffingVdPCauchyGreen, heig, real_inner_smul_right, real_inner_self_eq_norm_sq,
      he₀_norm, one_pow, mul_one]
  have hsqrt_le : Real.sqrt lamMax ≤ Real.exp (K * |t - t₀|) := by
    calc Real.sqrt lamMax
        = ‖(duffingVdPDeformationMatrix params t₀ t x).toEuclideanLin e₀‖ := he₀_stretch.symm
      _ = ‖fderiv ℝ (fun y ↦ duffingVdPFlow params t₀ y t) x e₀‖ := by
          rw [duffingVdPDeformationMatrix, Matrix.deformationMatrix_mulVec]
      _ ≤ ‖fderiv ℝ (fun y ↦ duffingVdPFlow params t₀ y t) x‖ * ‖e₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.exp (K * (t - t₀)) * 1 := by
          rw [he₀_norm]
          exact mul_le_mul_of_nonneg_right hfd zero_le_one
      _ = Real.exp (K * |t - t₀|) := by
          rw [mul_one, abs_of_pos (sub_pos.mpr ht)]
  have hlog : Real.log (Real.sqrt lamMax) ≤ K * |t - t₀| :=
    (Real.log_le_log hsqrt_pos hsqrt_le).trans_eq (Real.log_exp _)
  rw [duffingVdPFTLE, Matrix.ftle_def]
  exact (div_le_iff₀ hT).mpr hlog

/-- **Grönwall FTLE upper bound for the unclamped Duffing–van der Pol flow**: for
`0 < params.beta`, `0 ≤ params.mu`, and `t₀ < t`, the FTLE `duffingVdPFTLE params t₀ t x` is
bounded above by the unclamped spatial Lipschitz constant `duffingVdPRectLipConst params R R` on
the energy-sublevel trapping box `R = duffingVdPTrapRadius params (duffingVdPEnergy params x + 1)
t₀ t`. -/
theorem duffingVdP_ftle_le {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {t₀ t : ℝ} (ht : t₀ < t) (x : EuclideanSpace ℝ (Fin 2)) :
    let R := duffingVdPTrapRadius params (duffingVdPEnergy params x + 1) t₀ t
    duffingVdPFTLE params t₀ t x ≤ duffingVdPRectLipConst params R R :=
  duffingVdPFTLE_le_of_fderiv_le hbeta hmu ht
    (norm_fderiv_duffingVdPFlow_le hbeta hmu ht.le (lt_add_one (duffingVdPEnergy params x)))

/-- **Uniform box FTLE upper bound for the unclamped Duffing–van der Pol flow**: for any initial
condition `x ∈ duffingVdPBox` (`[-2, 2] × [-1.5, 1.5]`) and `t₀ < t`, `duffingVdPFTLE params t₀ t x`
is bounded above by `duffingVdPRectLipConst params R_box R_box`, where
`R_box = duffingVdPBoxTrapRadius params t₀ t`. -/
theorem duffingVdP_ftle_le_of_mem_box {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {t₀ t : ℝ} (ht : t₀ < t) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ duffingVdPBox) :
    let R_box := duffingVdPBoxTrapRadius params t₀ t
    duffingVdPFTLE params t₀ t x ≤ duffingVdPRectLipConst params R_box R_box := by
  have hEx : duffingVdPEnergy params x < duffingVdPBoxEnergyBound params + 1 :=
    lt_of_le_of_lt (duffingVdPEnergy_le_of_mem_box hbeta hx) (lt_add_one _)
  exact duffingVdPFTLE_le_of_fderiv_le hbeta hmu ht
    (norm_fderiv_duffingVdPFlow_le hbeta hmu ht.le hEx)

/-- **End-to-end unforced Duffing–van der Pol WCVE, Lloyd, adaptive refinement, and on-the-fly
consistency theorem**: on the pair of unforced equilibrium trajectories starting at `(0, 0)` and
`(1, 0)` inside `duffingVdPBox` (with `α = β = 1, μ ≥ 0, amp = 0`):
1. Placing both trajectories in one cluster yields strictly positive `clusterMAD` and `clusterSD`,
   strict hierarchy `wcveMAD < wcveSD`, and exact clusterwise constancy of `pointWCVEMAD` and
   `pointWCVESD`.
2. For every cluster count `k` (`[NeZero k]`) and assignment `assign : Fin 2 → Fin k`,
   one-step Lloyd energy descent (`lloydEnergy_step_le`), dyadic adaptive upsampling WCSS
   monotonicity (`adaptiveWCSS_le_pred` for `1 ≤ r`), *on-the-fly* prefix centroid restriction
   consistency (`prefixInitMeans_restrict_eq` for `z₁ ≤ z₂ ≤ n`), and *on-the-fly* within-stage
   energy descent (`onTheFlySchedule_stage_energy_le`) hold simultaneously on the unclamped
   trajectory family `duffingVdPTraj`. -/
theorem duffingVdP_unforced_wcve_nondegenerate_and_bounds {params : DuffingVdPParams}
    (halpha : params.alpha = 1) (hbeta : params.beta = 1) (hmu : 0 ≤ params.mu)
    (hamp : params.amp = 0) (t₀ T : ℝ) (n : ℕ) :
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1, 0]]
    let X : Fin 2 → Matrix (Fin 2) (Fin (n + 1)) ℝ :=
      fun j ↦ duffingVdPTraj params t₀ T n (x₀ j)
    let assign₁ : Fin 2 → Fin 1 := fun _ ↦ 0
    let C : Finset (Fin 2) := clusterSet assign₁ (assign₁ 0)
    0 < clusterMAD C X ∧
      0 < clusterSD C X ∧
      wcveMAD n C X < wcveSD n C X ∧
      pointWCVEMAD n X assign₁ 0 = pointWCVEMAD n X assign₁ 1 ∧
      pointWCVESD n X assign₁ 0 = pointWCVESD n X assign₁ 1 ∧
      (∀ {k : ℕ} [NeZero k] (assign : Fin 2 → Fin k),
        lloydEnergy X (lloydStep X assign) ≤ lloydEnergy X assign) ∧
      (∀ {k r : ℕ}, 1 ≤ r → ∀ (assign : Fin 2 → Fin k),
        adaptiveWCSS r assign X ≤ adaptiveWCSS (r - 1) assign X) ∧
      (∀ {k z₁ z₂ : ℕ} (h₁ : z₁ ≤ n) (h₂ : z₂ ≤ n) (h₁₂ : z₁ ≤ z₂)
        (assign : Fin 2 → Fin k) (l : Fin k), (clusterSet assign l).Nonempty →
        prefixMatrix h₁₂ (prefixInitMeans h₂ assign X l) =
          lloydUpdateMeans (prefixFamily h₁ X) assign l) ∧
      (∀ {k : ℕ} [NeZero k] (α s iters : ℕ) (hs : (s + 1) * α ≤ n)
        (assign₀ : Fin 2 → Fin k),
        lloydEnergy (prefixFamily hs X) (onTheFlySchedule α (s + 1) iters hs X assign₀) ≤
          lloydEnergy (prefixFamily hs X)
            (onTheFlySchedule α s iters
              ((Nat.mul_le_mul_right α (Nat.le_succ s)).trans hs) X assign₀)) := by
  dsimp only
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1, 0]]
  let X : Fin 2 → Matrix (Fin 2) (Fin (n + 1)) ℝ :=
    fun j ↦ duffingVdPTraj params t₀ T n (x₀ j)
  let assign₁ : Fin 2 → Fin 1 := fun _ ↦ 0
  let C : Finset (Fin 2) := clusterSet assign₁ (assign₁ 0)
  have ht₀_le : t₀ ≤ timeGrid t₀ T n 0 := by
    rw [timeGrid_zero]
  have hX0 : X 0 0 0 = 0 := by
    change duffingVdPTraj params t₀ T n 0 0 0 = 0
    rw [duffingVdPTraj_apply, duffingVdPFlow_zero_eq halpha hbeta hmu hamp ht₀_le]
    rfl
  have hX1 : X 1 0 0 = 1 := by
    change duffingVdPTraj params t₀ T n (WithLp.toLp 2 ![1, 0]) 0 0 = 1
    rw [duffingVdPTraj_apply, duffingVdPFlow_one_zero_eq halpha hbeta hmu hamp ht₀_le]
    rfl
  have hne : X 0 ≠ X 1 := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [hX0, hX1] at h00
    norm_num at h00
  have hmem0 : 0 ∈ C := (mem_clusterSet_iff assign₁ (assign₁ 0) 0).mpr rfl
  have hmem1 : 1 ∈ C := (mem_clusterSet_iff assign₁ (assign₁ 0) 1).mpr rfl
  have hhex : ∃ j₁ ∈ C, ∃ j₂ ∈ C, X j₁ ≠ X j₂ := ⟨0, hmem0, 1, hmem1, hne⟩
  have hmad : 0 < clusterMAD C X := (clusterMAD_pos_iff C X).mpr hhex
  have hsd : 0 < clusterSD C X := (clusterSD_pos_iff C X).mpr hhex
  refine ⟨hmad, hsd, wcveMAD_lt_wcveSD n hmad,
    pointWCVEMAD_eq_of_assign_eq n X assign₁ rfl,
    pointWCVESD_eq_of_assign_eq n X assign₁ rfl,
    fun assign ↦ lloydEnergy_step_le X assign,
    fun hr assign ↦ adaptiveWCSS_le_pred hr assign X,
    fun h₁ h₂ h₁₂ assign _ hC ↦ prefixInitMeans_restrict_eq h₁ h₂ h₁₂ assign X hC,
    fun α s iters hs assign₀ ↦ onTheFlySchedule_stage_energy_le α s iters hs X assign₀⟩

/-- **Standard forced-damped Duffing–van der Pol non-degeneracy verification**: for
`duffingVdPStdParams` (`α = 1, β = 1, μ = 0.5, amp = 0.1, ω = 1`):
1. Phase-space divergence is strictly positive (`= 0.5 > 0`) at `(0, 0)`, zero along `x = 1`
   such as `(1, 0)`, and strictly negative (`= -1.5 < 0`) outside `|x| ≤ 1` such as `(2, 0)`,
   contrasting with divergence-free Hamiltonian systems;
2. No equilibrium point and no constant forward flow orbit of the unclamped flow `duffingVdPFlow`
   exist;
3. For every `p ∈ duffingVdPBox`, the unclamped flow over `[0, 10]` has invertible deformation
   matrix, positive definite Cauchy–Green tensor, and FTLE bounded above by the unclamped trapping
   Lipschitz constant `duffingVdPRectLipConst duffingVdPStdParams R_box R_box` where
   `R_box = duffingVdPBoxTrapRadius duffingVdPStdParams 0 10`. -/
theorem duffingVdPStd_nondegeneracy (t : ℝ) :
    0 < Matrix.trace (Matrix.deformationMatrix (duffingVdPField duffingVdPStdParams t) 0) ∧
      Matrix.trace (Matrix.deformationMatrix (duffingVdPField duffingVdPStdParams t)
        (WithLp.toLp 2 ![1, 0])) = 0 ∧
      Matrix.trace (Matrix.deformationMatrix (duffingVdPField duffingVdPStdParams t)
        (WithLp.toLp 2 ![2, 0])) < 0 ∧
      (¬ ∃ p : EuclideanSpace ℝ (Fin 2),
        ∀ τ : ℝ, duffingVdPField duffingVdPStdParams τ p = 0) ∧
      (¬ ∃ (s : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)),
        ∀ τ ≥ s, duffingVdPFlow duffingVdPStdParams s p₀ τ = p₀) ∧
      ∀ p ∈ duffingVdPBox,
        IsUnit (duffingVdPDeformationMatrix duffingVdPStdParams 0 10 p) ∧
          (duffingVdPCauchyGreen duffingVdPStdParams 0 10 p).PosDef ∧
          duffingVdPFTLE duffingVdPStdParams 0 10 p ≤
            duffingVdPRectLipConst duffingVdPStdParams
              (duffingVdPBoxTrapRadius duffingVdPStdParams 0 10)
              (duffingVdPBoxTrapRadius duffingVdPStdParams 0 10) := by
  have hbeta : (0 : ℝ) < duffingVdPStdParams.beta := by rw [duffingVdPStdParams_beta]; norm_num
  have hmu : (0 : ℝ) ≤ duffingVdPStdParams.mu := by rw [duffingVdPStdParams_mu]; norm_num
  have hnoneq := not_exists_equilibrium_forced hbeta hmu
    (by rw [duffingVdPStdParams_amp]; norm_num : duffingVdPStdParams.amp ≠ 0)
    (by rw [duffingVdPStdParams_omega]; norm_num : duffingVdPStdParams.omega ≠ 0)
  refine ⟨?_, ?_, ?_, hnoneq.1, hnoneq.2.1, fun p hp ↦ ?_⟩
  · exact divergence_duffingVdPField_pos_of_abs_lt_one (by norm_num) t (by simp)
  · exact divergence_duffingVdPField_eq_zero_of_abs_eq_one duffingVdPStdParams t (by simp)
  · exact divergence_duffingVdPField_neg_of_one_lt_abs (by norm_num) t (by simp)
  · exact ⟨isUnit_duffingVdPDeformationMatrix hbeta hmu (by norm_num) p,
      posDef_duffingVdPCauchyGreen hbeta hmu (by norm_num) p,
      duffingVdP_ftle_le_of_mem_box hbeta hmu (by norm_num) hp⟩

end DynamicsAndWCVE

end Papers.arxiv_2212_12647
