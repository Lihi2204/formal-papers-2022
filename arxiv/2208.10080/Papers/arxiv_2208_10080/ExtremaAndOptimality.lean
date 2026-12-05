module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Musavvir Ali, Ehtesham Akhter,
   "w-Invexity and Optimality Problem", arXiv:2208.10080 (2022-08-22),
   https://arxiv.org/abs/2208.10080. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2208_10080.Defs

import Papers.arxiv_2208_10080.Properties

/-!
# Local-to-Global Extrema and Optimality for w-Invex Problems

Local-to-global minimum theorems, fixed-point and non-vanishing counterexamples, inequality-
constrained optimality analysis, and concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity witnesses
for $w$-invex optimization:

1. **Local-to-global extrema ($w$-preinvex, $w$-pre-pseudoinvex, $w$-prequasi-invex)**:
   - Local-to-global and strict local-to-global optimality over `[TopologicalSpace E]` with
     `[ContinuousAdd E]` and `[ContinuousSMul ℝ E]` under the fixed-point condition `w z₂ = z₂`
     (together with `∀ z₁ ∈ X, z₁ ≠ w z₂ → η z₁ (w z₂) ≠ 0` for strict global minimality of
     $w$-preinvex and $w$-prequasi-invex objectives).
   - Counterexamples on `ℝ` and `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) showing that local
     (and even strict local) minimizers need not be global minimizers without `w z₂ = z₂`, that
     even for `w = id` strict local minimality need not yield strict global minimality when `η`
     vanishes, and that the literal basepoint form `IsWPrePseudoinvexLiteralOn` fails on
     `Set.Ici (0 : ℝ)`.
2. **Inequality-constrained feasibility and optimal solution sets**:
   - $w$-invexity of `ineqFeasibleSet g` and `S ∩ ineqFeasibleSet g` obtained directly by chaining
     sublevel-set $w$-invexity (`IsWPreinvexOn.isWInvex_sublevelSet`) with intersection closure
     (`isWInvex_iInter`).
   - Uniqueness of global minimizers under $w$-strict preinvexity and $w$-invexity, subsingleton,
     and singleton structure of optimal level sets `{z ∈ X | h z = γ}` under $w$-prequasi-invexity
     and $w$-strict prequasi-invexity, together with constrained `ineqFeasibleSet g`
     specializations.
3. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**:
   - Non-identity `w z = (1 / 2 : ℝ) • z` witnesses for constrained optimization on
     `ineqFeasibleSet g` and for the local-to-global hypotheses simultaneously across $w$-preinvex,
     $w$-prequasi-invex, and $w$-pre-pseudoinvex objectives.

## Main declarations

* `Papers.arxiv_2208_10080.exists_isWPreinvexOn_isLocalMinOn_not_isMinOn`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_isLocalMinOn_not_isMinOn_euclidean`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn.isMinOn_of_isLocalMinOn_of_fixed`,
  `Papers.arxiv_2208_10080.isMinOn_of_isPreinvexOn_isLocalMinOn`.
* `Papers.arxiv_2208_10080.exists_isWPreinvexOn_isStrictLocalMinOn_not_isMinOn`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_isStrictLocalMinOn_not_isMinOn_euclidean`,
  `Papers.arxiv_2208_10080.exists_isPreinvexOn_isStrictLocalMinOn_not_strictGlobalMin`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn.isMinOn_of_isStrictLocalMinOn_of_fixed`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn.isStrictGlobalMin_of_isStrictLocalMinOn_of_fixed`.
* `Papers.arxiv_2208_10080.exists_isWPrePseudoinvexOn_isLocalMinOn_not_isMinOn`,
  `Papers.arxiv_2208_10080.exists_isWPrePseudoinvexOn_isLocalMinOn_not_isMinOn_euclidean`,
  `Papers.arxiv_2208_10080.exists_isWPrePseudoinvexLiteralOn_isLocalMinOn_not_isMinOn`,
  `Papers.arxiv_2208_10080.IsWPrePseudoinvexOn.isMinOn_of_isLocalMinOn_of_fixed`.
* `Papers.arxiv_2208_10080.exists_isWPrequasiInvexOn_eta_ne_zero_isStrictLocalMinOn_not_isMinOn`
  (and its Euclidean counterpart `_euclidean`),
  `Papers.arxiv_2208_10080.IsWPrequasiInvexOn.isStrictGlobalMin_of_isStrictLocalMinOn_of_fixed`.
* `Papers.arxiv_2208_10080.isWInvex_ineqFeasibleSet_of_isWPreinvexOn`,
  `Papers.arxiv_2208_10080.isWInvex_inter_ineqFeasibleSet_of_isWPreinvexOn`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.unique_globalMin`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.subsingleton_globalMinSet`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.existsUnique_globalMin_ineqFeasibleSet`.
* `Papers.arxiv_2208_10080.IsWPrequasiInvexOn.isWInvex_optimalSet`,
  `Papers.arxiv_2208_10080.IsWStrictPrequasiInvexOn.subsingleton_optimalSet`,
  `Papers.arxiv_2208_10080.IsWStrictPrequasiInvexOn.exists_singleton_optimalSet`,
  `Papers.arxiv_2208_10080.isWInvex_optimalSet_ineqFeasibleSet`,
  `Papers.arxiv_2208_10080.exists_singleton_optimalSet_ineqFeasibleSet`.
* `Papers.arxiv_2208_10080.problem41_strict_fin2_witness`,
  `Papers.arxiv_2208_10080.repaired_localToGlobal_nonId_fin2_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2208.10080`):

* Section 3, Theorem 3.13 (lines 216–227):
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_isLocalMinOn_not_isMinOn`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_isLocalMinOn_not_isMinOn_euclidean`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn.isMinOn_of_isLocalMinOn_of_fixed`,
  `Papers.arxiv_2208_10080.isMinOn_of_isPreinvexOn_isLocalMinOn`.
* Section 3, Theorem 3.14 (lines 228–233):
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_isStrictLocalMinOn_not_isMinOn`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_isStrictLocalMinOn_not_isMinOn_euclidean`,
  `Papers.arxiv_2208_10080.exists_isPreinvexOn_isStrictLocalMinOn_not_strictGlobalMin`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn.isMinOn_of_isStrictLocalMinOn_of_fixed`,
  `Papers.arxiv_2208_10080.IsWPreinvexOn.isStrictGlobalMin_of_isStrictLocalMinOn_of_fixed`.
* Section 3, Theorem 3.21 (lines 281–286):
  `Papers.arxiv_2208_10080.exists_isWPrePseudoinvexOn_isLocalMinOn_not_isMinOn`,
  `Papers.arxiv_2208_10080.exists_isWPrePseudoinvexOn_isLocalMinOn_not_isMinOn_euclidean`,
  `Papers.arxiv_2208_10080.exists_isWPrePseudoinvexLiteralOn_isLocalMinOn_not_isMinOn`,
  `Papers.arxiv_2208_10080.IsWPrePseudoinvexOn.isMinOn_of_isLocalMinOn_of_fixed`.
* Section 3, Theorem 3.22 (lines 287–291):
  `Papers.arxiv_2208_10080.exists_isWPrequasiInvexOn_eta_ne_zero_isStrictLocalMinOn_not_isMinOn`
  (and `_euclidean`),
  `Papers.arxiv_2208_10080.IsWPrequasiInvexOn.isStrictGlobalMin_of_isStrictLocalMinOn_of_fixed`.
* Section 4, Problem (4.1) (lines 304–314):
  `Papers.arxiv_2208_10080.isWInvex_ineqFeasibleSet_of_isWPreinvexOn`,
  `Papers.arxiv_2208_10080.isWInvex_inter_ineqFeasibleSet_of_isWPreinvexOn`.
* Section 4, Theorem 4.1 (lines 315–325):
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.unique_globalMin`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.subsingleton_globalMinSet`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.existsUnique_globalMin_ineqFeasibleSet`.
* Section 4, Theorems 4.2–4.3 (lines 326–341):
  `Papers.arxiv_2208_10080.IsWPrequasiInvexOn.isWInvex_optimalSet`,
  `Papers.arxiv_2208_10080.IsWStrictPrequasiInvexOn.subsingleton_optimalSet`,
  `Papers.arxiv_2208_10080.IsWStrictPrequasiInvexOn.exists_singleton_optimalSet`,
  `Papers.arxiv_2208_10080.isWInvex_optimalSet_ineqFeasibleSet`,
  `Papers.arxiv_2208_10080.exists_singleton_optimalSet_ineqFeasibleSet`.

## Formalization Notes

* **Theorems 3.13, 3.14, 3.21, and 3.22 (missing fixed-point condition `w z₂ = z₂`)**: the proofs
  claim that `w z₂ + δ • η z₁ (w z₂)` enters a neighborhood of `z₂` as `δ → 0⁺`, which holds
  when `w z₂ = z₂` but fails in general because the curve tends to `w z₂`. Concrete counterexamples
  on `ℝ` and `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) show that local (and even strict local)
  minimizers need not be global minimizers without `w z₂ = z₂`, even when `η ≠ 0` everywhere.
* **Theorem 3.14 (missing non-vanishing condition on `η`)**: even when `w = id` (so `w z₂ = z₂`
  holds automatically), a strict local minimizer is a weak global minimizer but need not be a
  strict global minimizer unless `η z₁ (w z₂) ≠ 0` for `z₁ ∈ X` with `z₁ ≠ w z₂`.
* **Theorem 3.21 (literal vs. repaired basepoint)**: the proof opens with the literal inequality at
  `z₂ + δ • η z₁ (w z₂)` from Definition 3.19 and then substitutes `w z₂ + δ • η z₁ (w z₂)`. On a
  proper `w`-invex subset such as `Set.Ici (0 : ℝ)`, `z₂ + δ • η z₁ (w z₂)` can exit the feasible
  set, so local minimality on `X` fails to imply global minimality under
  `IsWPrePseudoinvexLiteralOn`.
* **Theorem 3.22 (proof basepoint and strict inequality)**: the proof writes `z₂ + δ • η z (w z₂)`
  and assumes only `h z < h z₂` rather than `z ≠ z₂`; adding `w z₂ = z₂` to the stated hypothesis
  `∀ z₁ ∈ X, z₁ ≠ w z₂ → η z₁ (w z₂) ≠ 0` repairs the theorem.
* **Section 4 (attainment and duplicated statements)**: Theorem 4.1 states uniqueness without
  explicitly assuming existence of a global minimizer
  (`IsWStrictPreinvexOn.subsingleton_globalMinSet` gives at-most-one uniqueness unconditionally,
  and `existsUnique_globalMin_ineqFeasibleSet` assumes attainment). Theorems 4.2 and 4.3 repeat
  the same optimal-set result with minor notation slips (`X = {z ∈ X : h(z) = γ}` and
  `η(z₂, w(z₁))`), tacitly assuming the minimum `γ` is attained for the singleton conclusion.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2208_10080

open Optimization

/-! ### 1. Private Helpers for Local-to-Global Curves and Quadratic Counterexamples -/

section Helpers

private lemma add_eq_left_of_module {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {a b : E} (h : a + b = a) : b = 0 := by
  have hadd : (-1 : ℝ) • a + (a + b) = (-1 : ℝ) • a + a := congrArg ((-1 : ℝ) • a + ·) h
  have hcancel : (-1 : ℝ) • a + a = 0 := by
    calc
      (-1 : ℝ) • a + a = (-1 : ℝ) • a + (1 : ℝ) • a := by rw [one_smul]
      _ = (-1 + 1 : ℝ) • a := by rw [← add_smul]
      _ = (0 : ℝ) • a := by norm_num
      _ = 0 := zero_smul ℝ a
  calc
    b = 0 + b := (zero_add b).symm
    _ = ((-1 : ℝ) • a + a) + b := by rw [hcancel]
    _ = (-1 : ℝ) • a + (a + b) := add_assoc _ _ _
    _ = (-1 : ℝ) • a + a := hadd
    _ = 0 := hcancel

private lemma add_smul_ne_of_ne_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {w : E → E} {η : E → E → E} {z₁ z₂ : E} {δ : ℝ}
    (hw : w z₂ = z₂) (hδ : 0 < δ) (hη : η z₁ (w z₂) ≠ 0) :
    w z₂ + δ • η z₁ (w z₂) ≠ z₂ := by
  intro heq
  have heq' : w z₂ + δ • η z₁ (w z₂) = w z₂ := heq.trans hw.symm
  have hsmul : δ • η z₁ (w z₂) = 0 := add_eq_left_of_module heq'
  have hzero : η z₁ (w z₂) = 0 := by
    calc
      η z₁ (w z₂) = (1 : ℝ) • η z₁ (w z₂) := (one_smul ℝ _).symm
      _ = (δ⁻¹ * δ) • η z₁ (w z₂) := by rw [inv_mul_cancel₀ hδ.ne']
      _ = δ⁻¹ • (δ • η z₁ (w z₂)) := mul_smul _ _ _
      _ = δ⁻¹ • (0 : E) := by rw [hsmul]
      _ = 0 := smul_zero _
  exact hη hzero

private lemma exists_Ioo_mem_nhdsGT_eventually {E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {w : E → E} {η : E → E → E} {X : Set E} {z₁ z₂ : E}
    (hX : IsWInvex w η X) (hz₁ : z₁ ∈ X) (hz₂ : z₂ ∈ X) (hw : w z₂ = z₂)
    {P : E → Prop} (hP : ∀ᶠ y in 𝓝 z₂, P y) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ w z₂ + δ • η z₁ (w z₂) ∈ X ∧ P (w z₂ + δ • η z₁ (w z₂)) := by
  let γ : ℝ → E := fun δ ↦ w z₂ + δ • η z₁ (w z₂)
  have hcont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = z₂ := by simp [γ, hw]
  have htend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 z₂) := hγ0 ▸ hcont.continuousAt
  have hev_P : ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (γ δ) := nhdsWithin_le_nhds (htend.eventually hP)
  have hev_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hev_lt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ0, hδ1, hPδ⟩ := (hev_pos.and (hev_lt.and hev_P)).exists
  have hmem : γ δ ∈ X :=
    (isWInvexAt_iff w η z₂ X).mp ((isWInvex_iff w η X).mp hX hz₂) hz₁ hδ0.le hδ1.le
  exact ⟨δ, hδ0, hδ1, hmem, hPδ⟩

private lemma two_bump_counterexample {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (he : ‖e‖ = 1) :
    ∃ (w : E → E) (η : E → E → E) (h : E → ℝ) (z₂ : E),
      IsWPreinvexOn w η Set.univ h ∧ IsStrictLocalMinOn h Set.univ z₂ ∧
        ¬ IsMinOn h Set.univ z₂ := by
  let w : E → E := fun _ ↦ 0
  let η : E → E → E := fun _ _ ↦ 0
  let z₂ : E := (2 : ℝ) • e
  let h : E → ℝ := fun z ↦ min (‖z‖ ^ 2) (‖z - z₂‖ ^ 2 + 1)
  have hz₂_norm : ‖z₂‖ = 2 := by
    dsimp only [z₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), he, mul_one]
  have hh0 : h 0 = 0 := by
    have hnonneg : 0 ≤ ‖(0 : E) - z₂‖ ^ 2 + 1 := by positivity
    simpa [h, norm_zero] using min_eq_left hnonneg
  have hhz₂ : h z₂ = 1 := by
    have hle : ‖z₂ - z₂‖ ^ 2 + 1 ≤ ‖z₂‖ ^ 2 := by
      rw [sub_self, norm_zero, hz₂_norm]
      norm_num
    simpa [h, sub_self, norm_zero] using min_eq_right hle
  refine ⟨w, η, h, z₂, ?_, ?_, ?_⟩
  · refine (isWPreinvexOn_iff w η Set.univ h).mpr ⟨isWInvex_univ w η, ?_⟩
    intro z₁ _ z₃ _ δ h0 h1
    simp only [w, η, smul_zero, add_zero, hh0]
    have hz1 : 0 ≤ h z₁ := le_min (sq_nonneg _) (by positivity)
    have hz3 : 0 ≤ h z₃ := le_min (sq_nonneg _) (by positivity)
    nlinarith
  · refine (isStrictLocalMinOn_iff h Set.univ z₂).mpr ⟨mem_univ z₂, ?_⟩
    refine Metric.eventually_nhds_iff.mpr ⟨1 / 2, by norm_num, fun y hy _ hyne ↦ ?_⟩
    rw [dist_eq_norm] at hy
    have htri : ‖z₂‖ ≤ ‖y‖ + ‖y - z₂‖ := by
      calc
        ‖z₂‖ = ‖y - (y - z₂)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖y‖ + ‖y - z₂‖ := norm_sub_le y (y - z₂)
    have hy_gt : (3 / 2 : ℝ) < ‖y‖ := by linarith
    have hy_sq : (9 / 4 : ℝ) < ‖y‖ ^ 2 := by nlinarith
    have hdiff_lt : ‖y - z₂‖ ^ 2 + 1 < (5 / 4 : ℝ) := by nlinarith [norm_nonneg (y - z₂)]
    have hy_eq : h y = ‖y - z₂‖ ^ 2 + 1 :=
      min_eq_right (by linarith)
    have hdiff_pos : 0 < ‖y - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyne)
    rw [hhz₂, hy_eq]
    nlinarith
  · intro hmin
    have h0 := isMinOn_iff.mp hmin (0 : E) (mem_univ (0 : E))
    linarith [hh0, hhz₂]

private lemma plateau_counterexample {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (he : ‖e‖ = 1) :
    ∃ (w : E → E) (η : E → E → E) (h : E → ℝ) (z₂ : E),
      IsWPrequasiInvexOn w η Set.univ h ∧
        (∀ z₁ ∈ Set.univ, z₁ ≠ w z₂ → η z₁ (w z₂) ≠ 0) ∧
        IsStrictLocalMinOn h Set.univ z₂ ∧ ¬ IsMinOn h Set.univ z₂ := by
  let w : E → E := fun _ ↦ (10 : ℝ) • e
  let η : E → E → E := fun _ _ ↦ (10 : ℝ) • e
  let h : E → ℝ := fun z ↦ max (-1) (min (‖z‖ ^ 2) (5 - ‖z‖))
  have hval_ge6 : ∀ {y : E}, 6 ≤ ‖y‖ → h y = -1 := fun {y} hy ↦ by
    have hle1 : 5 - ‖y‖ ≤ ‖y‖ ^ 2 := by nlinarith
    have hle2 : 5 - ‖y‖ ≤ -1 := by linarith
    have hmin : min (‖y‖ ^ 2) (5 - ‖y‖) = 5 - ‖y‖ := min_eq_right hle1
    dsimp only [h]
    rw [hmin, max_eq_left hle2]
  have hh0 : h 0 = 0 := by
    simp [h]
  refine ⟨w, η, h, 0, ?_, ?_, ?_, ?_⟩
  · refine (isWPrequasiInvexOn_iff w η Set.univ h).mpr ⟨isWInvex_univ w η, ?_⟩
    intro z₁ _ z₂ _ δ h0 _
    have hsum : w z₂ + δ • η z₁ (w z₂) = (10 + 10 * δ : ℝ) • e := by
      dsimp only [w, η]
      rw [smul_smul, ← add_smul, mul_comm δ 10]
    have hnorm : ‖w z₂ + δ • η z₁ (w z₂)‖ = 10 + 10 * δ := by
      rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), he, mul_one]
    have hval : h (w z₂ + δ • η z₁ (w z₂)) = -1 := hval_ge6 (by linarith)
    rw [hval]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  · intro z₁ _ _ hzero
    have hnorm : ‖(10 : ℝ) • e‖ = 10 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), he, mul_one]
    have h10 : ‖η z₁ (w 0)‖ = 0 := by rw [hzero, norm_zero]
    dsimp only [η] at h10
    linarith
  · refine (isStrictLocalMinOn_iff h Set.univ 0).mpr ⟨mem_univ 0, ?_⟩
    refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun y hy _ hyne ↦ ?_⟩
    rw [dist_zero_right] at hy
    have hle1 : ‖y‖ ^ 2 ≤ 5 - ‖y‖ := by nlinarith [norm_nonneg y]
    have hle2 : (-1 : ℝ) ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have hy_eq : h y = ‖y‖ ^ 2 := by
      dsimp only [h]
      rw [min_eq_left hle1, max_eq_right hle2]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyne
    rw [hh0, hy_eq]
    exact sq_pos_of_pos hy_pos
  · intro hmin
    have hnorm : ‖(10 : ℝ) • e‖ = 10 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), he, mul_one]
    have h10 : h ((10 : ℝ) • e) = -1 := hval_ge6 (by linarith)
    have hle := isMinOn_iff.mp hmin ((10 : ℝ) • e) (mem_univ ((10 : ℝ) • e))
    linarith [hh0, h10]

private lemma euclidean_single_zero_norm (n : ℕ) [NeZero n] :
    ‖(EuclideanSpace.single (0 : Fin n) (1 : ℝ))‖ = 1 := by
  simp

end Helpers

/-! ### 2. Local Minima of w-Preinvex Functions -/

section WPreinvexLocalMin

/-- Counterexample on `ℝ` showing that without the fixed-point condition `w z₂ = z₂`, a
`w`-preinvex function on `Set.univ` can have a local minimum at `z₂` that is not a global
minimum. -/
theorem exists_isWPreinvexOn_isLocalMinOn_not_isMinOn :
    ∃ (w : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (z₂ : ℝ),
      IsWPreinvexOn w η Set.univ h ∧ IsLocalMinOn h Set.univ z₂ ∧ ¬ IsMinOn h Set.univ z₂ := by
  obtain ⟨w, η, h, z₂, hw, hstrict, hnot⟩ := two_bump_counterexample (1 : ℝ) (by simp)
  exact ⟨w, η, h, z₂, hw, hstrict.isLocalMinOn, hnot⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) showing that without the
fixed-point condition `w z₂ = z₂`, a `w`-preinvex function on `Set.univ` can have a local
minimizer that is not a global minimizer. -/
theorem exists_isWPreinvexOn_isLocalMinOn_not_isMinOn_euclidean (n : ℕ) [NeZero n] :
    ∃ (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (h : EuclideanSpace ℝ (Fin n) → ℝ) (z₂ : EuclideanSpace ℝ (Fin n)),
      IsWPreinvexOn w η Set.univ h ∧ IsLocalMinOn h Set.univ z₂ ∧ ¬ IsMinOn h Set.univ z₂ := by
  obtain ⟨w, η, h, z₂, hw, hstrict, hnot⟩ :=
    two_bump_counterexample (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
      (euclidean_single_zero_norm n)
  exact ⟨w, η, h, z₂, hw, hstrict.isLocalMinOn, hnot⟩

/-- If `h` is `w`-preinvex on `X` in a real topological module with continuous addition and
scalar multiplication, `z₂ ∈ X` is a local minimizer of `h` on `X`, and `w z₂ = z₂`, then `z₂`
is a global minimizer of `h` on `X`. -/
theorem IsWPreinvexOn.isMinOn_of_isLocalMinOn_of_fixed
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {w : E → E} {η : E → E → E} {X : Set E} {h : E → ℝ} {z₂ : E}
    (hh : IsWPreinvexOn w η X h) (hz₂ : z₂ ∈ X) (hloc : IsLocalMinOn h X z₂)
    (hw : w z₂ = z₂) : IsMinOn h X z₂ := by
  intro z₁ hz₁
  by_contra hnot
  have hlt : h z₁ < h z₂ := lt_of_not_ge hnot
  obtain ⟨hX, hle⟩ := (isWPreinvexOn_iff w η X h).mp hh
  have hloc_ev : ∀ᶠ y in 𝓝 z₂, y ∈ X → h z₂ ≤ h y := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc
    exact hloc
  obtain ⟨δ, hδ0, hδ1, hmem, hstep⟩ :=
    exists_Ioo_mem_nhdsGT_eventually hX hz₁ hz₂ hw hloc_ev
  have hmin_le : h z₂ ≤ h (w z₂ + δ • η z₁ (w z₂)) := hstep hmem
  have hpre := hle hz₁ hz₂ hδ0.le hδ1.le
  nlinarith

/-- Classical preinvex specialization (`w = id`): every local minimizer `z₂ ∈ X` of an
`η`-preinvex function on `X` is a global minimizer on `X`. -/
theorem isMinOn_of_isPreinvexOn_isLocalMinOn
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {η : E → E → E} {X : Set E} {h : E → ℝ} {z₂ : E}
    (hh : IsPreinvexOn ℝ η X h) (hz₂ : z₂ ∈ X) (hloc : IsLocalMinOn h X z₂) :
    IsMinOn h X z₂ :=
  (isWPreinvexOn_id_of_isPreinvexOn hh).isMinOn_of_isLocalMinOn_of_fixed hz₂ hloc rfl

end WPreinvexLocalMin

/-! ### 3. Strict Local Minima of w-Preinvex Functions -/

section WPreinvexStrictLocalMin

/-- Counterexample on `ℝ` showing that without `w z₂ = z₂`, a strict local minimizer of a
`w`-preinvex function on `Set.univ` need not even be a weak global minimizer. -/
theorem exists_isWPreinvexOn_isStrictLocalMinOn_not_isMinOn :
    ∃ (w : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (z₂ : ℝ),
      IsWPreinvexOn w η Set.univ h ∧ IsStrictLocalMinOn h Set.univ z₂ ∧
        ¬ IsMinOn h Set.univ z₂ :=
  two_bump_counterexample (1 : ℝ) (by simp)

/-- Counterexample on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) showing that without `w z₂ = z₂`,
a strict local minimizer of a `w`-preinvex function on `Set.univ` need not be a global minimizer.
-/
theorem exists_isWPreinvexOn_isStrictLocalMinOn_not_isMinOn_euclidean (n : ℕ) [NeZero n] :
    ∃ (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (h : EuclideanSpace ℝ (Fin n) → ℝ) (z₂ : EuclideanSpace ℝ (Fin n)),
      IsWPreinvexOn w η Set.univ h ∧ IsStrictLocalMinOn h Set.univ z₂ ∧
        ¬ IsMinOn h Set.univ z₂ :=
  two_bump_counterexample (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
    (euclidean_single_zero_norm n)

private lemma real_sq_convex (a b t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * a + t * b) ^ 2 ≤ (1 - t) * a ^ 2 + t * b ^ 2 := by
  have hdiff : (1 - t) * a ^ 2 + t * b ^ 2 - ((1 - t) * a + t * b) ^ 2 =
      t * (1 - t) * (a - b) ^ 2 := by ring
  have hnn : 0 ≤ t * (1 - t) * (a - b) ^ 2 :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
  linarith

/-- Counterexample with `w = id` on `ℝ` showing that a strict local minimizer of a preinvex
function is a global minimizer yet need not be a strict global minimizer when `η` can vanish at
distinct points. -/
theorem exists_isPreinvexOn_isStrictLocalMinOn_not_strictGlobalMin :
    ∃ (η : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (z₂ : ℝ),
      IsPreinvexOn ℝ η Set.univ h ∧ IsStrictLocalMinOn h Set.univ z₂ ∧
        IsMinOn h Set.univ z₂ ∧ ¬ ∀ z₁ ∈ Set.univ, z₁ ≠ z₂ → h z₂ < h z₁ := by
  let h : ℝ → ℝ := fun x ↦ min (x ^ 2) ((x - 2) ^ 2)
  let η : ℝ → ℝ → ℝ := fun y x ↦
    if (x ≤ 1 ∧ y ≤ 1) ∨ (1 ≤ x ∧ 1 ≤ y) then y - x else (2 - y) - x
  have h_le : ∀ {x : ℝ}, x ≤ 1 → h x = x ^ 2 := fun hx ↦
    min_eq_left (by nlinarith)
  have h_ge : ∀ {x : ℝ}, 1 ≤ x → h x = (x - 2) ^ 2 := fun hx ↦
    min_eq_right (by nlinarith)
  refine ⟨η, h, 0, isPreinvexOn_iff_Icc.mpr ⟨isInvex_univ, ?_⟩, ?_, ?_, ?_⟩
  · intro x _ y _ t ⟨ht0, ht1⟩
    simp only [smul_eq_mul]
    by_cases hcond : (x ≤ 1 ∧ y ≤ 1) ∨ (1 ≤ x ∧ 1 ≤ y)
    · have hη : η y x = y - x := by simp only [η, hcond, ↓reduceIte]
      rw [hη]
      rcases hcond with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hcomb : x + t * (y - x) ≤ 1 := by nlinarith
        rw [h_le hx, h_le hy, h_le hcomb,
          show x + t * (y - x) = (1 - t) * x + t * y by ring]
        exact real_sq_convex x y t ht0 ht1
      · have hcomb : 1 ≤ x + t * (y - x) := by nlinarith
        rw [h_ge hx, h_ge hy, h_ge hcomb,
          show x + t * (y - x) - 2 = (1 - t) * (x - 2) + t * (y - 2) by ring]
        exact real_sq_convex (x - 2) (y - 2) t ht0 ht1
    · have hη : η y x = (2 - y) - x := by simp only [η, hcond, ↓reduceIte]
      rw [hη]
      rcases le_total x 1 with hx | hx
      · have hy : 1 ≤ y := by
          by_contra hy_lt
          exact hcond (Or.inl ⟨hx, le_of_not_ge hy_lt⟩)
        have hcomb : x + t * ((2 - y) - x) ≤ 1 := by nlinarith
        rw [h_le hx, h_ge hy, h_le hcomb,
          show x + t * ((2 - y) - x) = (1 - t) * x + t * (2 - y) by ring,
          show (y - 2) ^ 2 = (2 - y) ^ 2 by ring]
        exact real_sq_convex x (2 - y) t ht0 ht1
      · have hy : y ≤ 1 := by
          by_contra hy_gt
          exact hcond (Or.inr ⟨hx, le_of_not_ge hy_gt⟩)
        have hcomb : 1 ≤ x + t * ((2 - y) - x) := by nlinarith
        rw [h_ge hx, h_le hy, h_ge hcomb,
          show x + t * ((2 - y) - x) - 2 = (1 - t) * (x - 2) + t * (-y) by ring,
          show y ^ 2 = (-y) ^ 2 by ring]
        exact real_sq_convex (x - 2) (-y) t ht0 ht1
  · refine (isStrictLocalMinOn_iff h Set.univ 0).mpr ⟨mem_univ 0, ?_⟩
    refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun y hy _ hyne ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt] at hy
    rw [h_le zero_le_one, h_le hy.2.le]
    nlinarith [sq_pos_of_ne_zero hyne]
  · intro x _
    have hh0 : h 0 = 0 := by simp [h]
    rw [hh0]
    exact le_min (sq_nonneg x) (sq_nonneg (x - 2))
  · intro hstrict
    have hh0 : h 0 = 0 := by simp [h]
    have hh2 : h 2 = 0 := by simp [h]
    have hlt := hstrict 2 (mem_univ 2) (by norm_num)
    linarith

/-- If `h` is `w`-preinvex on `X`, `z₂` is a strict local minimizer of `h` on `X`, and
`w z₂ = z₂`, then `z₂` is a global minimizer of `h` on `X`. -/
theorem IsWPreinvexOn.isMinOn_of_isStrictLocalMinOn_of_fixed
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {w : E → E} {η : E → E → E} {X : Set E} {h : E → ℝ} {z₂ : E}
    (hh : IsWPreinvexOn w η X h) (hloc : IsStrictLocalMinOn h X z₂) (hw : w z₂ = z₂) :
    IsMinOn h X z₂ :=
  hh.isMinOn_of_isLocalMinOn_of_fixed hloc.mem hloc.isLocalMinOn hw

/-- If `h` is `w`-preinvex on `X`, `z₂` is a strict local minimizer of `h` on `X`, `w z₂ = z₂`,
and `η z₁ (w z₂) ≠ 0` for all `z₁ ∈ X` with `z₁ ≠ w z₂`, then `z₂` is a strict global minimizer
of `h` on `X`. -/
theorem IsWPreinvexOn.isStrictGlobalMin_of_isStrictLocalMinOn_of_fixed
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {w : E → E} {η : E → E → E} {X : Set E} {h : E → ℝ} {z₂ : E}
    (hh : IsWPreinvexOn w η X h) (hloc : IsStrictLocalMinOn h X z₂)
    (hw : w z₂ = z₂) (hη : ∀ z₁ ∈ X, z₁ ≠ w z₂ → η z₁ (w z₂) ≠ 0) :
    ∀ z₁ ∈ X, z₁ ≠ z₂ → h z₂ < h z₁ := by
  intro z₁ hz₁ hzne
  obtain ⟨hX, hle⟩ := (isWPreinvexOn_iff w η X h).mp hh
  obtain ⟨hz₂, hloc_ev⟩ := (isStrictLocalMinOn_iff h X z₂).mp hloc
  have hηne : η z₁ (w z₂) ≠ 0 := hη z₁ hz₁ (by rwa [hw])
  obtain ⟨δ, hδ0, hδ1, hmem, hstep⟩ :=
    exists_Ioo_mem_nhdsGT_eventually hX hz₁ hz₂ hw hloc_ev
  have hne : w z₂ + δ • η z₁ (w z₂) ≠ z₂ := add_smul_ne_of_ne_zero hw hδ0 hηne
  have hlt : h z₂ < h (w z₂ + δ • η z₁ (w z₂)) := hstep hmem hne
  have hpre := hle hz₁ hz₂ hδ0.le hδ1.le
  nlinarith

end WPreinvexStrictLocalMin

/-! ### 4. Local Minima of w-Pre-Pseudoinvex Functions -/

section WPrePseudoinvexLocalMin

/-- Counterexample on `ℝ` showing that without `w z₂ = z₂`, a local minimizer of a
`w`-pre-pseudoinvex function on `Set.univ` (in the repaired basepoint sense) need not be a global
minimizer. -/
theorem exists_isWPrePseudoinvexOn_isLocalMinOn_not_isMinOn :
    ∃ (w : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (z₂ : ℝ),
      IsWPrePseudoinvexOn w η Set.univ h ∧ IsLocalMinOn h Set.univ z₂ ∧
        ¬ IsMinOn h Set.univ z₂ := by
  obtain ⟨w, η, h, z₂, hw, hloc, hnot⟩ := exists_isWPreinvexOn_isLocalMinOn_not_isMinOn
  exact ⟨w, η, h, z₂, hw.isWPrePseudoinvexOn, hloc, hnot⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) showing that without `w z₂ = z₂`,
a local minimizer of a `w`-pre-pseudoinvex function on `Set.univ` need not be a global minimizer.
-/
theorem exists_isWPrePseudoinvexOn_isLocalMinOn_not_isMinOn_euclidean (n : ℕ) [NeZero n] :
    ∃ (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (h : EuclideanSpace ℝ (Fin n) → ℝ) (z₂ : EuclideanSpace ℝ (Fin n)),
      IsWPrePseudoinvexOn w η Set.univ h ∧ IsLocalMinOn h Set.univ z₂ ∧
        ¬ IsMinOn h Set.univ z₂ := by
  obtain ⟨w, η, h, z₂, hw, hloc, hnot⟩ :=
    exists_isWPreinvexOn_isLocalMinOn_not_isMinOn_euclidean n
  exact ⟨w, η, h, z₂, hw.isWPrePseudoinvexOn, hloc, hnot⟩

/-- Counterexample on `Set.Ici (0 : ℝ)` showing that under the literal basepoint predicate
`IsWPrePseudoinvexLiteralOn`, a local minimizer on a `w`-invex domain need not be a global
minimizer because `z₂ + δ • η z₁ (w z₂)` can exit `Set.Ici 0`. -/
theorem exists_isWPrePseudoinvexLiteralOn_isLocalMinOn_not_isMinOn :
    ∃ (w : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (z₂ : ℝ),
      z₂ ∈ Set.Ici (0 : ℝ) ∧ IsWPrePseudoinvexLiteralOn w η (Set.Ici 0) h ∧
        IsLocalMinOn h (Set.Ici 0) z₂ ∧ ¬ IsMinOn h (Set.Ici 0) z₂ := by
  let w : ℝ → ℝ := fun z ↦ z + 10
  let η : ℝ → ℝ → ℝ := fun _ _ ↦ -10
  let h : ℝ → ℝ := fun x ↦ if x < 0 then -2 else if x < 2 then x else -1
  refine ⟨w, η, h, 0, self_mem_Ici, ?_, ?_, ?_⟩
  · refine (isWPrePseudoinvexLiteralOn_iff w η (Set.Ici 0) h).mpr ⟨?_, fun _ _ ↦ 1, ?_, ?_⟩
    · intro z₂ hz₂ z₁ _ δ _ h1
      change 0 ≤ (z₂ + 10) + δ * (-10)
      have hz2 : 0 ≤ z₂ := hz₂
      nlinarith
    · intro _ _ _ _
      exact zero_lt_one
    · intro z₁ hz₁ z₂ hz₂ hlt δ h0 h1
      simp only [smul_eq_mul, η, mul_neg]
      have hz₁' : 0 ≤ z₁ := hz₁
      have hz₂' : 0 ≤ z₂ := hz₂
      have hz2_lt2 : z₂ < 2 := by
        by_contra h2
        have h2' : 2 ≤ z₂ := le_of_not_gt h2
        have hhz2 : h z₂ = -1 := by
          dsimp only [h]
          split_ifs <;> linarith
        have hhz1 : -1 ≤ h z₁ := by
          dsimp only [h]
          split_ifs <;> linarith
        linarith
      have hhz2 : h z₂ = z₂ := by
        dsimp only [h]
        split_ifs <;> linarith
      rw [hhz2]
      by_cases hneg : z₂ + -(δ * 10) < 0
      · have hh_eval : h (z₂ + -(δ * 10)) = -2 := by
          dsimp only [h]
          split_ifs
          rfl
        rw [hh_eval]
        nlinarith [sq_nonneg δ]
      · have hge0 : 0 ≤ z₂ + -(δ * 10) := le_of_not_gt hneg
        have hlt2 : z₂ + -(δ * 10) < 2 := by linarith
        have hh_eval : h (z₂ + -(δ * 10)) = z₂ + -(δ * 10) := by
          dsimp only [h]
          split_ifs
          rfl
        rw [hh_eval]
        nlinarith [sq_nonneg δ]
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)) fun y hy hyIci ↦ ?_
    have hy0 : 0 ≤ y := hyIci
    have hh0 : h 0 = 0 := by simp [h]
    have hhy : h y = y := by
      dsimp only [h]
      split_ifs <;> linarith
    linarith
  · intro hmin
    have hle := isMinOn_iff.mp hmin (2 : ℝ) (show (2 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    have hh0 : h 0 = 0 := by simp [h]
    have hh2 : h 2 = -1 := by simp [h]
    linarith

/-- If `h` is `w`-pre-pseudoinvex on `X` (evaluating at the `w`-invex basepoint
`w z₂ + δ • η z₁ (w z₂)`), `z₂ ∈ X` is a local minimizer of `h` on `X`, and `w z₂ = z₂`, then
`z₂` is a global minimizer of `h` on `X`. -/
theorem IsWPrePseudoinvexOn.isMinOn_of_isLocalMinOn_of_fixed
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {w : E → E} {η : E → E → E} {X : Set E} {h : E → ℝ} {z₂ : E}
    (hh : IsWPrePseudoinvexOn w η X h) (hz₂ : z₂ ∈ X) (hloc : IsLocalMinOn h X z₂)
    (hw : w z₂ = z₂) : IsMinOn h X z₂ := by
  intro z₁ hz₁
  by_contra hnot
  have hlt : h z₁ < h z₂ := lt_of_not_ge hnot
  obtain ⟨hX, b, hbpos, hb⟩ := (isWPrePseudoinvexOn_iff w η X h).mp hh
  have hloc_ev : ∀ᶠ y in 𝓝 z₂, y ∈ X → h z₂ ≤ h y := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc
    exact hloc
  obtain ⟨δ, hδ0, hδ1, hmem, hstep⟩ :=
    exists_Ioo_mem_nhdsGT_eventually hX hz₁ hz₂ hw hloc_ev
  have hmin_le : h z₂ ≤ h (w z₂ + δ • η z₁ (w z₂)) := hstep hmem
  have hbound := hb hz₁ hz₂ hlt hδ0 hδ1
  have hb_pos : 0 < b z₁ z₂ := hbpos z₁ hz₁ z₂ hz₂
  have hneg : δ * (δ - 1) * b z₁ z₂ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ0 (sub_neg.mpr hδ1)) hb_pos
  linarith

end WPrePseudoinvexLocalMin

/-! ### 5. Strict Local Minima of w-Prequasi-Invex Functions -/

section WPrequasiInvexStrictLocalMin

/-- Counterexample on `ℝ` showing that without `w z₂ = z₂`, a strict local minimizer of a
`w`-prequasi-invex function on `Set.univ` need not be a global minimizer, even when
`η z₁ (w z₂) ≠ 0` holds for all `z₁ ≠ w z₂`. -/
theorem exists_isWPrequasiInvexOn_eta_ne_zero_isStrictLocalMinOn_not_isMinOn :
    ∃ (w : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (z₂ : ℝ),
      IsWPrequasiInvexOn w η Set.univ h ∧
        (∀ z₁ ∈ Set.univ, z₁ ≠ w z₂ → η z₁ (w z₂) ≠ 0) ∧
        IsStrictLocalMinOn h Set.univ z₂ ∧ ¬ IsMinOn h Set.univ z₂ :=
  plateau_counterexample (1 : ℝ) (by simp)

/-- Counterexample on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) showing that without `w z₂ = z₂`,
a strict local minimizer of a `w`-prequasi-invex function on `Set.univ` need not be a global
minimizer, even when `η z₁ (w z₂) ≠ 0` holds for all `z₁ ≠ w z₂`. -/
theorem exists_isWPrequasiInvexOn_eta_ne_zero_isStrictLocalMinOn_not_isMinOn_euclidean
    (n : ℕ) [NeZero n] :
    ∃ (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (h : EuclideanSpace ℝ (Fin n) → ℝ) (z₂ : EuclideanSpace ℝ (Fin n)),
      IsWPrequasiInvexOn w η Set.univ h ∧
        (∀ z₁ ∈ Set.univ, z₁ ≠ w z₂ → η z₁ (w z₂) ≠ 0) ∧
        IsStrictLocalMinOn h Set.univ z₂ ∧ ¬ IsMinOn h Set.univ z₂ :=
  plateau_counterexample (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
    (euclidean_single_zero_norm n)

/-- If `h` is `w`-prequasi-invex on `X`, `z₂` is a strict local minimizer of `h` on `X`,
`w z₂ = z₂`, and `η z₁ (w z₂) ≠ 0` for all `z₁ ∈ X` with `z₁ ≠ w z₂`, then `z₂` is a strict
global minimizer of `h` on `X`. -/
theorem IsWPrequasiInvexOn.isStrictGlobalMin_of_isStrictLocalMinOn_of_fixed
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {w : E → E} {η : E → E → E} {X : Set E} {h : E → ℝ} {z₂ : E}
    (hh : IsWPrequasiInvexOn w η X h) (hloc : IsStrictLocalMinOn h X z₂)
    (hw : w z₂ = z₂) (hη : ∀ z₁ ∈ X, z₁ ≠ w z₂ → η z₁ (w z₂) ≠ 0) :
    ∀ z₁ ∈ X, z₁ ≠ z₂ → h z₂ < h z₁ := by
  intro z₁ hz₁ hzne
  by_contra hnot
  have hle : h z₁ ≤ h z₂ := le_of_not_gt hnot
  obtain ⟨hX, hq⟩ := (isWPrequasiInvexOn_iff w η X h).mp hh
  obtain ⟨hz₂, hloc_ev⟩ := (isStrictLocalMinOn_iff h X z₂).mp hloc
  have hηne : η z₁ (w z₂) ≠ 0 := hη z₁ hz₁ (by rwa [hw])
  obtain ⟨δ, hδ0, hδ1, hmem, hstep⟩ :=
    exists_Ioo_mem_nhdsGT_eventually hX hz₁ hz₂ hw hloc_ev
  have hne : w z₂ + δ • η z₁ (w z₂) ≠ z₂ := add_smul_ne_of_ne_zero hw hδ0 hηne
  have hlt : h z₂ < h (w z₂ + δ • η z₁ (w z₂)) := hstep hmem hne
  have hbound := hq hz₁ hz₂ hδ0.le hδ1.le
  rw [max_eq_right hle] at hbound
  linarith

end WPrequasiInvexStrictLocalMin

/-! ### 6. Inequality-Constrained Feasibility and Global Optimality -/

section Optimality

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
variable {w : E → E} {η : E → E → E}

/-- If each inequality constraint `g i` is `w`-preinvex on `Set.univ`, then the inequality
feasible set `ineqFeasibleSet g` is `w`-invex. -/
theorem isWInvex_ineqFeasibleSet_of_isWPreinvexOn {ι : Type*} {g : ι → E → ℝ}
    (hg : ∀ i, IsWPreinvexOn w η Set.univ (g i)) :
    IsWInvex w η (ineqFeasibleSet g) := by
  have heq : ineqFeasibleSet g = ⋂ i, sublevelSet Set.univ (g i) 0 := by
    ext z
    simp only [mem_ineqFeasibleSet_iff, mem_iInter, mem_sublevelSet_iff, mem_univ, true_and]
  rw [heq]
  exact isWInvex_iInter fun i ↦ (hg i).isWInvex_sublevelSet 0

/-- If `S` is `w`-invex and each inequality constraint `g i` (`i : Fin m`) is `w`-preinvex on
`S`, then `S ∩ ineqFeasibleSet g` is `w`-invex. -/
theorem isWInvex_inter_ineqFeasibleSet_of_isWPreinvexOn {m : ℕ} {S : Set E}
    {g : Fin m → E → ℝ} (hS : IsWInvex w η S) (hg : ∀ i, IsWPreinvexOn w η S (g i)) :
    IsWInvex w η (S ∩ ineqFeasibleSet g) := by
  have heq : S ∩ ineqFeasibleSet g = S ∩ ⋂ i : Fin m, sublevelSet S (g i) 0 := by
    ext z
    simp only [mem_inter_iff, mem_ineqFeasibleSet_iff, mem_iInter, mem_sublevelSet_iff]
    exact ⟨fun ⟨hzS, hg0⟩ ↦ ⟨hzS, fun i ↦ ⟨hzS, hg0 i⟩⟩,
      fun ⟨hzS, hg0⟩ ↦ ⟨hzS, fun i ↦ (hg0 i).2⟩⟩
  rw [heq]
  exact isWInvex_inter hS (isWInvex_iInter fun i ↦ (hg i).isWInvex_sublevelSet 0)

/-- Uniqueness of global minimizers: if `h` is `w`-strictly preinvex on `X`, then any two
global minimizers `z₁, z₂ ∈ X` of `h` on `X` are equal. -/
theorem IsWStrictPreinvexOn.unique_globalMin {X : Set E} {h : E → ℝ} {z₁ z₂ : E}
    (hh : IsWStrictPreinvexOn w η X h) (hz₁ : z₁ ∈ X) (hz₂ : z₂ ∈ X)
    (hm₁ : IsMinOn h X z₁) (hm₂ : IsMinOn h X z₂) : z₁ = z₂ := by
  by_contra hne
  obtain ⟨hX, hlt⟩ := (isWStrictPreinvexOn_iff w η X h).mp hh
  have hmem : w z₂ + (1 / 2 : ℝ) • η z₁ (w z₂) ∈ X :=
    (isWInvexAt_iff w η z₂ X).mp ((isWInvex_iff w η X).mp hX hz₂) hz₁
      (by norm_num) (by norm_num)
  have hstrict := hlt hz₁ hz₂ hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h12 : h z₁ = h z₂ := le_antisymm (hm₁ hz₂) (hm₂ hz₁)
  have hge : h z₂ ≤ h (w z₂ + (1 / 2 : ℝ) • η z₁ (w z₂)) := hm₂ hmem
  linarith

/-- Subsingleton global minimizer set: if `h` is `w`-strictly preinvex on `X`, then
`{z ∈ X | IsMinOn h X z}` has at most one element. -/
theorem IsWStrictPreinvexOn.subsingleton_globalMinSet {X : Set E} {h : E → ℝ}
    (hh : IsWStrictPreinvexOn w η X h) : {z ∈ X | IsMinOn h X z}.Subsingleton :=
  fun _ hz₁ _ hz₂ ↦ hh.unique_globalMin hz₁.1 hz₂.1 hz₁.2 hz₂.2

/-- Unique optimal solution under inequality constraints: if each `g i` is `w`-preinvex on
`Set.univ`, `h` is `w`-strictly preinvex on `Set.univ`, and `h` attains a global minimum on
`ineqFeasibleSet g`, then `h` has a unique global minimizer on `ineqFeasibleSet g`. -/
theorem IsWStrictPreinvexOn.existsUnique_globalMin_ineqFeasibleSet {ι : Type*}
    {g : ι → E → ℝ} {h : E → ℝ}
    (hg : ∀ i, IsWPreinvexOn w η Set.univ (g i))
    (hh : IsWStrictPreinvexOn w η Set.univ h)
    (hatt : ∃ z ∈ ineqFeasibleSet g, IsMinOn h (ineqFeasibleSet g) z) :
    ∃! z, z ∈ ineqFeasibleSet g ∧ IsMinOn h (ineqFeasibleSet g) z := by
  have hhX := hh.mono_set (subset_univ _) (isWInvex_ineqFeasibleSet_of_isWPreinvexOn hg)
  obtain ⟨z, hz, hm⟩ := hatt
  exact ⟨z, ⟨hz, hm⟩, fun z' hz' ↦ hhX.unique_globalMin hz'.1 hz hz'.2 hm⟩

/-- `w`-invexity of the optimal level set: if `h` is `w`-prequasi-invex on `X` and bounded
below on `X` by `γ`, then `{z ∈ X | h z = γ}` is `w`-invex. -/
theorem IsWPrequasiInvexOn.isWInvex_optimalSet {X : Set E} {h : E → ℝ} {γ : ℝ}
    (hh : IsWPrequasiInvexOn w η X h) (hγ : ∀ z ∈ X, γ ≤ h z) :
    IsWInvex w η {z ∈ X | h z = γ} := by
  have heq : {z ∈ X | h z = γ} = sublevelSet X h γ := by
    ext z
    rw [mem_sublevelSet_iff]
    exact ⟨fun hz ↦ ⟨hz.1, hz.2.le⟩, fun hz ↦ ⟨hz.1, le_antisymm hz.2 (hγ z hz.1)⟩⟩
  rw [heq]
  exact isWPrequasiInvexOn_iff_isWInvex_sublevelSet.mp hh γ

/-- Subsingleton optimal level set: if `h` is `w`-strictly prequasi-invex on `X` and bounded
below on `X` by `γ`, then `{z ∈ X | h z = γ}` has at most one element. -/
theorem IsWStrictPrequasiInvexOn.subsingleton_optimalSet {X : Set E} {h : E → ℝ} {γ : ℝ}
    (hh : IsWStrictPrequasiInvexOn w η X h) (hγ : ∀ z ∈ X, γ ≤ h z) :
    {z ∈ X | h z = γ}.Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  obtain ⟨hX, hlt⟩ := (isWStrictPrequasiInvexOn_iff w η X h).mp hh
  have hmem : w z₂ + (1 / 2 : ℝ) • η z₁ (w z₂) ∈ X :=
    (isWInvexAt_iff w η z₂ X).mp ((isWInvex_iff w η X).mp hX hz₂.1) hz₁.1
      (by norm_num) (by norm_num)
  have hstrict := hlt hz₁.1 hz₂.1 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hge : γ ≤ h (w z₂ + (1 / 2 : ℝ) • η z₁ (w z₂)) := hγ _ hmem
  rw [hz₁.2, hz₂.2, max_self] at hstrict
  linarith

/-- Attained singleton optimal level set: if `h` is `w`-strictly prequasi-invex on `X`,
bounded below on `X` by `γ`, and attains `γ` on `X`, then `{z ∈ X | h z = γ} = {z₀}` for some
`z₀ ∈ X`. -/
theorem IsWStrictPrequasiInvexOn.exists_singleton_optimalSet {X : Set E} {h : E → ℝ} {γ : ℝ}
    (hh : IsWStrictPrequasiInvexOn w η X h) (hγ : ∀ z ∈ X, γ ≤ h z)
    (hatt : ∃ z ∈ X, h z = γ) :
    ∃ z₀ ∈ X, {z ∈ X | h z = γ} = {z₀} := by
  obtain ⟨z₀, hz₀, heq⟩ := hatt
  exact ⟨z₀, hz₀, (hh.subsingleton_optimalSet hγ).eq_singleton_of_mem ⟨hz₀, heq⟩⟩

/-- `w`-invexity of the constrained optimal level set: if each `g i` is `w`-preinvex on
`Set.univ` and `h` is `w`-prequasi-invex on `Set.univ` with lower bound `γ` on
`ineqFeasibleSet g`, then `{z ∈ ineqFeasibleSet g | h z = γ}` is `w`-invex. -/
theorem isWInvex_optimalSet_ineqFeasibleSet {ι : Type*} {g : ι → E → ℝ} {h : E → ℝ} {γ : ℝ}
    (hg : ∀ i, IsWPreinvexOn w η Set.univ (g i))
    (hh : IsWPrequasiInvexOn w η Set.univ h)
    (hγ : ∀ z ∈ ineqFeasibleSet g, γ ≤ h z) :
    IsWInvex w η {z ∈ ineqFeasibleSet g | h z = γ} :=
  (hh.mono_set (subset_univ _)
    (isWInvex_ineqFeasibleSet_of_isWPreinvexOn hg)).isWInvex_optimalSet hγ

/-- Singleton constrained optimal level set: if each `g i` is `w`-preinvex on `Set.univ`, `h`
is `w`-strictly prequasi-invex on `Set.univ`, and `h` attains its lower bound `γ` on
`ineqFeasibleSet g`, then `{z ∈ ineqFeasibleSet g | h z = γ} = {z₀}` for some
`z₀ ∈ ineqFeasibleSet g`. -/
theorem exists_singleton_optimalSet_ineqFeasibleSet {ι : Type*} {g : ι → E → ℝ} {h : E → ℝ}
    {γ : ℝ} (hg : ∀ i, IsWPreinvexOn w η Set.univ (g i))
    (hh : IsWStrictPrequasiInvexOn w η Set.univ h)
    (hγ : ∀ z ∈ ineqFeasibleSet g, γ ≤ h z)
    (hatt : ∃ z ∈ ineqFeasibleSet g, h z = γ) :
    ∃ z₀ ∈ ineqFeasibleSet g, {z ∈ ineqFeasibleSet g | h z = γ} = {z₀} :=
  (hh.mono_set (subset_univ _)
    (isWInvex_ineqFeasibleSet_of_isWPreinvexOn hg)).exists_singleton_optimalSet hγ hatt

end Optimality

/-! ### 7. Concrete Intended-Domain Non-Vacuity Witnesses (`EuclideanSpace ℝ (Fin 2)`) -/

section Witnesses

private lemma inner_norm_sq_convex_combo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) (δ : ℝ) :
    ‖(1 - δ) • u + δ • v‖ ^ 2 =
      (1 - δ) * ‖u‖ ^ 2 + δ * ‖v‖ ^ 2 - δ * (1 - δ) * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  ring

private lemma wHalf_etaSub_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (z₁ z₂ : E) (δ : ℝ) :
    (1 / 2 : ℝ) • z₂ + δ • (z₁ - (1 / 2 : ℝ) • z₂) =
      (1 - δ) • ((1 / 2 : ℝ) • z₂) + δ • z₁ := by
  rw [sub_smul, one_smul, smul_sub]
  abel

private lemma isWStrictPreinvexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsWStrictPreinvexOn (fun z : E ↦ (1 / 2 : ℝ) • z) (fun z₁ z₂ : E ↦ z₁ - z₂) Set.univ
      (fun z : E ↦ ‖z‖ ^ 2) := by
  refine (isWStrictPreinvexOn_iff _ _ Set.univ _).mpr ⟨isWInvex_univ _ _, ?_⟩
  intro z₁ _ z₂ _ hne δ h0 h1
  rw [wHalf_etaSub_eq, inner_norm_sq_convex_combo]
  have hhalf_norm : ‖(1 / 2 : ℝ) • z₂‖ ^ 2 = (1 / 4 : ℝ) * ‖z₂‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_pow]
    ring
  rw [hhalf_norm]
  by_cases hz2 : z₂ = 0
  · have hz1 : z₁ ≠ 0 := by simpa [hz2] using hne
    have hdiff_ne : (1 / 2 : ℝ) • z₂ - z₁ ≠ 0 := by
      simpa [hz2] using neg_ne_zero.mpr hz1
    have hdiff_pos : 0 < ‖(1 / 2 : ℝ) • z₂ - z₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne)
    have hdrop : 0 < δ * (1 - δ) * ‖(1 / 2 : ℝ) • z₂ - z₁‖ ^ 2 :=
      mul_pos (mul_pos h0 (sub_pos.mpr h1)) hdiff_pos
    nlinarith [sq_nonneg ‖z₂‖]
  · have hz2_pos : 0 < ‖z₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz2)
    have hdrop : 0 < (1 - δ) * (3 / 4 : ℝ) * ‖z₂‖ ^ 2 :=
      mul_pos (mul_pos (sub_pos.mpr h1) (by norm_num)) hz2_pos
    have hdiff_nn : 0 ≤ δ * (1 - δ) * ‖(1 / 2 : ℝ) • z₂ - z₁‖ ^ 2 := by positivity
    nlinarith

private lemma isWPreinvexOn_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) :
    IsWPreinvexOn (fun z : E ↦ (1 / 2 : ℝ) • z) (fun z₁ z₂ : E ↦ z₁ - z₂) Set.univ
      (fun z : E ↦ ‖z‖ ^ 2 - c) := by
  refine (isWPreinvexOn_iff _ _ Set.univ _).mpr ⟨isWInvex_univ _ _, ?_⟩
  intro z₁ _ z₂ _ δ h0 h1
  rw [wHalf_etaSub_eq, inner_norm_sq_convex_combo]
  have hhalf_norm : ‖(1 / 2 : ℝ) • z₂‖ ^ 2 = (1 / 4 : ℝ) * ‖z₂‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_pow]
    ring
  rw [hhalf_norm]
  have hdiff_nn : 0 ≤ δ * (1 - δ) * ‖(1 / 2 : ℝ) • z₂ - z₁‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖z₂‖]

/-- Concrete 2D constrained optimization witness on `EuclideanSpace ℝ (Fin 2)` with non-identity
scaling `w z = (1 / 2 : ℝ) • z`, `η z₁ z₂ = z₁ - z₂`, two `w`-preinvex constraints
`g 0 z = ‖z‖ ^ 2 - 4` and `g 1 z = (z 0) ^ 2 - 1`, and `w`-strictly preinvex objective
`h z = ‖z‖ ^ 2`: `ineqFeasibleSet g` is nonempty and `w`-invex, `h` is `w`-strictly preinvex on
it, and `0` is its unique global optimal solution. -/
theorem problem41_strict_fin2_witness :
    ∃ (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (η : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (h : EuclideanSpace ℝ (Fin 2) → ℝ),
      w ≠ id ∧
      (∀ i : Fin 2, IsWPreinvexOn w η Set.univ (g i)) ∧
      (ineqFeasibleSet g).Nonempty ∧
      IsWInvex w η (ineqFeasibleSet g) ∧
      IsWStrictPreinvexOn w η (ineqFeasibleSet g) h ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ ineqFeasibleSet g ∧
      IsMinOn h (ineqFeasibleSet g) 0 ∧
      ∃! z, z ∈ ineqFeasibleSet g ∧ IsMinOn h (ineqFeasibleSet g) z := by
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (1 / 2 : ℝ) • z
  let η : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z₁ z₂ ↦ z₁ - z₂
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i z ↦
    if i = 0 then ‖z‖ ^ 2 - 4 else (z 0) ^ 2 - 1
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2
  have hw_ne : w ≠ id := by
    intro heq
    have hpt := congr_arg (fun f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ↦
      (f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0) heq
    simp [w] at hpt
  have hg : ∀ i : Fin 2, IsWPreinvexOn w η Set.univ (g i) := by
    intro i
    fin_cases i
    · simpa [g, w, η] using isWPreinvexOn_half_norm_sq_sub (E := EuclideanSpace ℝ (Fin 2)) 4
    · refine (isWPreinvexOn_iff w η Set.univ (g 1)).mpr ⟨isWInvex_univ w η, ?_⟩
      intro z₁ _ z₂ _ δ h0 h1
      have hreal := ((isWPreinvexOn_iff _ _ Set.univ _).mp
        (isWPreinvexOn_half_norm_sq_sub (E := ℝ) 1)).2
          (mem_univ (z₁ 0)) (mem_univ (z₂ 0)) h0 h1
      have hcoord : (w z₂ + δ • η z₁ (w z₂)) 0 =
          (1 / 2 : ℝ) • z₂ 0 + δ • (z₁ 0 - (1 / 2 : ℝ) • z₂ 0) := by
        simp [w, η, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      simpa [g, hcoord, Real.norm_eq_abs, sq_abs] using hreal
  have hX : IsWInvex w η (ineqFeasibleSet g) := isWInvex_ineqFeasibleSet_of_isWPreinvexOn hg
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ineqFeasibleSet g := by
    rw [mem_ineqFeasibleSet_iff]
    intro i
    fin_cases i <;> simp [g]
  have hh_univ : IsWStrictPreinvexOn w η Set.univ h := isWStrictPreinvexOn_half_norm_sq
  have hh_feas : IsWStrictPreinvexOn w η (ineqFeasibleSet g) h :=
    hh_univ.mono_set (subset_univ _) hX
  have hmin0 : IsMinOn h (ineqFeasibleSet g) 0 := by
    intro z _
    change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ ‖z‖ ^ 2
    rw [norm_zero, zero_pow two_ne_zero]
    positivity
  have huniq : ∃! z, z ∈ ineqFeasibleSet g ∧ IsMinOn h (ineqFeasibleSet g) z :=
    hh_univ.existsUnique_globalMin_ineqFeasibleSet hg ⟨0, h0_mem, hmin0⟩
  exact ⟨w, η, g, h, hw_ne, hg, ⟨0, h0_mem⟩, hX, hh_feas, h0_mem, hmin0, huniq⟩

/-- Concrete 2D witness on `EuclideanSpace ℝ (Fin 2)` with non-identity scaling
`w z = (1 / 2 : ℝ) • z` (fixing `0`), `η z₁ z₂ = z₁ - z₂`, and `h z = ‖z‖ ^ 2`, satisfying all
hypotheses and conclusions of the local-to-global and strict local-to-global optimality theorems
across `w`-preinvexity, `w`-prequasi-invexity, and `w`-pre-pseudoinvexity simultaneously. -/
theorem repaired_localToGlobal_nonId_fin2_witness :
    ∃ (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (η : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ) (z₂ : EuclideanSpace ℝ (Fin 2)),
      w ≠ id ∧
      IsWPreinvexOn w η Set.univ h ∧
      IsWPrequasiInvexOn w η Set.univ h ∧
      IsWPrePseudoinvexOn w η Set.univ h ∧
      IsLocalMinOn h Set.univ z₂ ∧
      IsStrictLocalMinOn h Set.univ z₂ ∧
      w z₂ = z₂ ∧
      (∀ z₁ ∈ Set.univ, z₁ ≠ w z₂ → η z₁ (w z₂) ≠ 0) ∧
      IsMinOn h Set.univ z₂ ∧
      (∀ z₁ ∈ Set.univ, z₁ ≠ z₂ → h z₂ < h z₁) := by
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (1 / 2 : ℝ) • z
  let η : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z₁ z₂ ↦ z₁ - z₂
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2
  have hw_ne : w ≠ id := by
    intro heq
    have hpt := congr_arg (fun f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ↦
      (f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0) heq
    simp [w] at hpt
  have hh_pre : IsWPreinvexOn w η Set.univ h := by
    simpa [h, w, η] using isWPreinvexOn_half_norm_sq_sub (E := EuclideanSpace ℝ (Fin 2)) 0
  have hh_quasi : IsWPrequasiInvexOn w η Set.univ h := hh_pre.isWPrequasiInvexOn
  have hh_pseudo : IsWPrePseudoinvexOn w η Set.univ h := hh_pre.isWPrePseudoinvexOn
  have hw0 : w 0 = 0 := by simp [w]
  have hη : ∀ z₁ ∈ Set.univ, z₁ ≠ w 0 → η z₁ (w 0) ≠ 0 := by
    intro z₁ _ hne
    simpa [η, hw0] using sub_ne_zero.mpr hne
  have hstrict_loc : IsStrictLocalMinOn h Set.univ 0 := by
    refine (isStrictLocalMinOn_iff h Set.univ 0).mpr ⟨mem_univ 0, ?_⟩
    refine Eventually.of_forall fun y _ hyne ↦ ?_
    change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 < ‖y‖ ^ 2
    rw [norm_zero, zero_pow two_ne_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr hyne)
  have hloc : IsLocalMinOn h Set.univ 0 := hstrict_loc.isLocalMinOn
  have hmin : IsMinOn h Set.univ 0 :=
    hh_pre.isMinOn_of_isLocalMinOn_of_fixed (mem_univ 0) hloc hw0
  have hstrict_glob : ∀ z₁ ∈ Set.univ, z₁ ≠ 0 → h 0 < h z₁ :=
    hh_quasi.isStrictGlobalMin_of_isStrictLocalMinOn_of_fixed hstrict_loc hw0 hη
  exact ⟨w, η, h, 0, hw_ne, hh_pre, hh_quasi, hh_pseudo, hloc, hstrict_loc, hw0, hη,
    hmin, hstrict_glob⟩

end Witnesses

end Papers.arxiv_2208_10080
