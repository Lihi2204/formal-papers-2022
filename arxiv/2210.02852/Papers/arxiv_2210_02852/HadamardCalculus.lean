module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram Surat Chauhan, Debdas Ghosh, Qamrul
   Hasan Ansari, "Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its
   Applications to Interval Optimization", arXiv:2210.02852, https://arxiv.org/abs/2210.02852.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02852.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Hukuhara Hadamard Calculus, Fréchet Equivalence, and Convexity (`arXiv:2210.02852`)

This module formalizes the first half of Section 3 ("`gH`-Hadamard Derivative of Interval-valued
Functions", lines 438–622) of Ram Surat Chauhan, Debdas Ghosh, and Qamrul Hasan
Ansari, *Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its Applications
to Interval Optimization* (`arXiv:2210.02852v1`).

## Main declarations

* Automatic continuity of directional Hadamard limit maps:
  `continuous_of_forall_hasGHHadamardLimAt`, `HasGHHadamardDerivAt.continuous_deriv`.
* Norm-squared example: `exampleNormSqIVF`,
  `hasGHHadamardDerivAt_exampleNormSqIVF`, `hasGHHadamardDerivAt_exampleNormSqIVF_zero`.
* Equivalence between `gH`-Fréchet and `gH`-Hadamard differentiability:
  `HasGHFrechetDerivAt.hasGHHadamardDerivAt`, `hasGHFrechetDerivAt_iff_hasGHHadamardDerivAt`,
  `ghFrechetDifferentiableAt_iff_ghHadamardDifferentiableAt`, plus the infinite-dimensional `ℓ²`
  counterexample `yuCounterexampleIVF`, `isDegenerateIVFOn_yuCounterexampleIVF`,
  `hasGHHadamardDerivAt_yuCounterexampleIVF_zero`,
  `not_ghFrechetDifferentiableAt_yuCounterexampleIVF_zero`.
* Generalized Hukuhara continuity from Hadamard differentiability and its converse
  analysis: `HasGHHadamardLimAt.isGHContinuousAt`, `GHHadamardDifferentiableAt.isGHContinuousAt`,
  `exampleNormIVF`, `not_isLinearIVF_exampleNormIVF`,
  `not_ghHadamardDifferentiableAt_exampleNormIVF`, `erratum_remark_conv_the1_symmetric_interval`.
* Comparison with Gâteaux and directional derivatives:
  `HasGHHadamardDerivAt.hasGHGateauxDerivAt`, `gateauxCounterexampleIVF`, `remarkR2IVF`,
  `remark_r2_gateaux_not_hadamard`.
* Convex interval-valued functions and Hadamard gradient inequalities:
  `IsConvexIVFOn.compLe_markovSub_of_hasGHHadamardDerivAt`,
  `IsConvexIVFOn.not_compStrictLe_markovSub_of_hasGHHadamardDerivAt`, `remarkNee1IVF`,
  `remark_nee1_not_convex`, `remarkConvexMonotoneIVF`, `remark_convex_minkowski_diff_not_compLe`,
  `IsConvexIVFOn.markovSub_deriv_compLe_zero`, `erratum_remark_convex_markovSub_monotone`.

## Source correspondence

* `main.tex` (`arXiv:2210.02852v1`), Section 3 (lines 438–622):
  * `\label{ee1}` & `\label{0_1}` (lines 457–473) -> `exampleNormSqIVF`,
    `hasGHHadamardDerivAt_exampleNormSqIVF`, `hasGHHadamardDerivAt_exampleNormSqIVF_zero`
  * `\label{th31}` (`\label{th1}`, lines 486–519) ->
    `HasGHFrechetDerivAt.hasGHHadamardDerivAt`, `hasGHFrechetDerivAt_iff_hasGHHadamardDerivAt`,
    `ghFrechetDifferentiableAt_iff_ghHadamardDifferentiableAt`
  * Remark at lines 521–523 -> `yuCounterexampleIVF`, `isDegenerateIVFOn_yuCounterexampleIVF`,
    `hasGHHadamardDerivAt_yuCounterexampleIVF_zero`,
    `not_ghFrechetDifferentiableAt_yuCounterexampleIVF_zero`
  * `\label{the1}` (lines 526–532) & Remark at lines 534–542 ->
    `HasGHHadamardLimAt.isGHContinuousAt`, `GHHadamardDifferentiableAt.isGHContinuousAt`,
    `exampleNormIVF`, `not_isLinearIVF_exampleNormIVF`,
    `not_ghHadamardDifferentiableAt_exampleNormIVF`, `erratum_remark_conv_the1_symmetric_interval`
  * `\label{r2}` & `\label{eq1}` (lines 545–567) -> `HasGHHadamardDerivAt.hasGHGateauxDerivAt`,
    `remarkR2IVF`, `remark_r2_gateaux_not_hadamard`
  * `\label{eth33}` & `\label{gc}` (lines 569–600) ->
    `IsConvexIVFOn.compLe_markovSub_of_hasGHHadamardDerivAt`,
    `IsConvexIVFOn.not_compStrictLe_markovSub_of_hasGHHadamardDerivAt`
  * `\label{nee1}` (lines 603–615) & Remark at lines 617–621 -> `remarkNee1IVF`,
    `remark_nee1_not_convex`, `remarkConvexMonotoneIVF`,
    `remark_convex_minkowski_diff_not_compLe`, `IsConvexIVFOn.markovSub_deriv_compLe_zero`,
    `erratum_remark_convex_markovSub_monotone`

## Formalization Notes

* Remark after `\label{the1}` (lines 534–542): the remark asserts without restricting `C` that for
  `F(x) = ‖x‖ • C` on `ℝ^n`, the directional Hadamard limit `v ↦ ‖v‖ • C` at `0` is not a linear
  IVF. Under `\label{linear}`, `v ↦ ‖v‖ • C` fails linearity when `n ≥ 1` and `C.fst + C.snd ≠ 0`
  (`not_isLinearIVF_exampleNormIVF`), whereas for any symmetric interval `C` with
  `C.fst + C.snd = 0` (such as `C = [-1, 1] ≠ 0`), `v ↦ ‖v‖ • C` is a genuine linear IVF and `F`
  is `gH`-Hadamard differentiable at `0` (`erratum_remark_conv_the1_symmetric_interval`).
* Second remark after `\label{eth33}` (lines 617–621): line 618 writes `\ominus_{gH}` (`markovSub`)
  when claiming `F_H(x₀)(v - x₀) \ominus_{gH} F_H(v)(v - x₀) ⪯ 0` fails for convex IVFs, while
  line 620 computes standard Minkowski subtraction `[2, 6] + (-[4, 12]) = [-10, 2] \npreceq 0` for
  `F(x) = [x^2, 3x^2]` at `x₀ = 1, v = 2` (`remark_convex_minkowski_diff_not_compLe`). With the
  `gH`-difference `markovSub`, `compLe (markovSub (G_{x₀}(v - x₀)) (G_v(v - x₀))) 0` actually holds
  for all convex `gH`-Hadamard differentiable IVFs (`IsConvexIVFOn.markovSub_deriv_compLe_zero`,
  `erratum_remark_convex_markovSub_monotone`).
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2210_02852

open NonemptyInterval
open scoped IntervalCalculus

/-! ### Private interval algebra helpers -/

private lemma isLinearIVF_zero {E : Type*} [AddCommGroup E] [Module ℝ E] :
    IsLinearIVF (fun _ : E ↦ (0 : NonemptyInterval ℝ)) := by
  simpa using isLinearIVF_linearMap_smul (0 : E →ₗ[ℝ] ℝ) 0

private lemma pure_zero_eq : (NonemptyInterval.pure (0 : ℝ)) = 0 := by
  ext <;> rfl

private lemma eventually_pos_fst {E : Type*} [TopologicalSpace E] (v : E) :
    ∀ᶠ p : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 v, (0 : ℝ) < p.1 :=
  tendsto_fst.eventually self_mem_nhdsWithin

private lemma markovSub_smul_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C : NonemptyInterval ℝ) :
    markovSub (a • C) (b • C) = (a - b) • C := by
  simp only [markovSub_def, smul_of_nonneg ha, smul_of_nonneg hb, smul_def, sub_mul]

private lemma markovSub_convex_comb {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (a b : NonemptyInterval ℝ) :
    markovSub (t • a + (1 - t) • b) b = t • markovSub a b := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rw [smul_of_nonneg ht0 a, smul_of_nonneg h1t b, smul_of_nonneg ht0 (markovSub a b)]
  ext
  · change min (_ - b.fst) (_ - b.snd) = t * min (a.fst - b.fst) (a.snd - b.snd)
    rw [mul_min_of_nonneg _ _ ht0]
    congr 1 <;> simp <;> ring
  · change max (_ - b.fst) (_ - b.snd) = t * max (a.fst - b.fst) (a.snd - b.snd)
    rw [mul_max_of_nonneg _ _ ht0]
    congr 1 <;> simp <;> ring

/-! ### Automatic continuity of Hadamard directional limit maps -/

/-- If an interval-valued function `F` admits a directional `gH`-Hadamard limit `G v` at `x₀` in
every direction `v : E`, then the direction map `G : E → NonemptyInterval ℝ` is automatically
continuous. -/
theorem continuous_of_forall_hasGHHadamardLimAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {F G : E → NonemptyInterval ℝ} {x₀ : E}
    (h : ∀ v : E, HasGHHadamardLimAt F (G v) x₀ v) : Continuous G := by
  rw [Metric.continuous_iff]
  intro v ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hv : ∀ᶠ p : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 v,
      dist (p.1⁻¹ • markovSub (F (x₀ + p.1 • p.2)) (F x₀)) (G v) < ε / 2 := by
    have ht := h v
    rw [hasGHHadamardLimAt_def, Metric.tendsto_nhds] at ht
    exact ht (ε / 2) hε2
  obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := Filter.eventually_prod_iff.mp hv
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hp₂
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  have hdir := (h w).hasGHDirDerivAt
  rw [hasGHDirDerivAt_def, Metric.tendsto_nhds] at hdir
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t, ht₁, htw⟩ := (hp₁.and (hdir (ε / 2) hε2)).exists
  calc dist (G w) (G v)
      ≤ dist (G w) (t⁻¹ • markovSub (F (x₀ + t • w)) (F x₀)) +
          dist (t⁻¹ • markovSub (F (x₀ + t • w)) (F x₀)) (G v) := dist_triangle _ _ _
    _ = dist (t⁻¹ • markovSub (F (x₀ + t • w)) (F x₀)) (G w) +
          dist (t⁻¹ • markovSub (F (x₀ + t • w)) (F x₀)) (G v) := by rw [dist_comm]
    _ < ε / 2 + ε / 2 := add_lt_add htw (hp ht₁ (hball hw))
    _ = ε := add_halves ε

/-- Any `gH`-Hadamard derivative operator `G : E → NonemptyInterval ℝ` is continuous. -/
theorem HasGHHadamardDerivAt.continuous_deriv {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {F G : E → NonemptyInterval ℝ} {x₀ : E}
    (h : HasGHHadamardDerivAt F G x₀) : Continuous G :=
  continuous_of_forall_hasGHHadamardLimAt ((hasGHHadamardDerivAt_def F G x₀).mp h).2

/-! ### Norm-squared example -/

/-- The norm-squared interval-valued function `x ↦ ‖x‖ ^ 2 • C`. -/
def exampleNormSqIVF {E : Type*} [SeminormedAddCommGroup E] (C : NonemptyInterval ℝ) (x : E) :
    NonemptyInterval ℝ :=
  (‖x‖ ^ 2) • C

@[simp]
theorem exampleNormSqIVF_apply {E : Type*} [SeminormedAddCommGroup E] (C : NonemptyInterval ℝ)
    (x : E) : exampleNormSqIVF C x = (‖x‖ ^ 2) • C := by rfl

/-- On any real inner product space (in particular `EuclideanSpace ℝ (Fin n)`), `x ↦ ‖x‖ ^ 2 • C`
has `gH`-Hadamard derivative `v ↦ (2 * ⟪x₀, v⟫) • C` at every point `x₀`. -/
theorem hasGHHadamardDerivAt_exampleNormSqIVF {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : NonemptyInterval ℝ) (x₀ : E) :
    HasGHHadamardDerivAt (exampleNormSqIVF C)
      (fun v : E ↦ (2 * @inner ℝ E _ x₀ v) • C) x₀ := by
  rw [hasGHHadamardDerivAt_def]
  refine ⟨?_, fun v ↦ ?_⟩
  · simpa [two_mul] using isLinearIVF_linearMap_smul (((2 : ℝ) • innerSL ℝ x₀).toLinearMap) C
  · rw [hasGHHadamardLimAt_def]
    have hcont : Continuous (fun p : ℝ × E ↦ (2 * @inner ℝ E _ x₀ p.2 + p.1 * ‖p.2‖ ^ 2) • C) := by
      have hsc : Continuous (fun p : ℝ × E ↦ 2 * @inner ℝ E _ x₀ p.2 + p.1 * ‖p.2‖ ^ 2) :=
        (continuous_const.mul (continuous_const.inner _root_.continuous_snd)).add
          (_root_.continuous_fst.mul (_root_.continuous_snd.norm.pow 2))
      exact NonemptyInterval.continuous_smul.comp (hsc.prodMk continuous_const)
    have htend : Tendsto (fun p : ℝ × E ↦ (2 * @inner ℝ E _ x₀ p.2 + p.1 * ‖p.2‖ ^ 2) • C)
        (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 ((2 * @inner ℝ E _ x₀ v) • C)) := by
      have hbase : Tendsto (id : ℝ × E → ℝ × E) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 (0, v)) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
      simpa using (hcont.tendsto (0, v)).comp hbase
    refine htend.congr' ?_
    filter_upwards [eventually_pos_fst v] with ⟨t, h⟩ (ht : 0 < t)
    symm
    rw [exampleNormSqIVF_apply, exampleNormSqIVF_apply,
      markovSub_smul_of_nonneg (sq_nonneg _) (sq_nonneg _), ← mul_smul_real]
    congr 1
    have hsq : ‖x₀ + t • h‖ ^ 2 - ‖x₀‖ ^ 2 = t * (2 * @inner ℝ E _ x₀ h + t * ‖h‖ ^ 2) := by
      rw [norm_add_sq_real, inner_smul_right, _root_.norm_smul, Real.norm_of_nonneg ht.le]
      ring
    rw [hsq, inv_mul_cancel_left₀ ht.ne']

/-- At the origin `x₀ = 0`, the `gH`-Hadamard derivative of `x ↦ ‖x‖ ^ 2 • C` on
`EuclideanSpace ℝ (Fin n)` is identically `0`. -/
theorem hasGHHadamardDerivAt_exampleNormSqIVF_zero (n : ℕ) (C : NonemptyInterval ℝ) :
    HasGHHadamardDerivAt (exampleNormSqIVF C)
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ 0) 0 := by
  simpa using hasGHHadamardDerivAt_exampleNormSqIVF (E := EuclideanSpace ℝ (Fin n)) C 0

/-! ### Equivalence of Fréchet and Hadamard derivatives and infinite-dimensional counterexample -/

/-- On any real normed space, `gH`-Fréchet differentiability implies `gH`-Hadamard
differentiability with the same derivative operator. -/
theorem HasGHFrechetDerivAt.hasGHHadamardDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F G : E → NonemptyInterval ℝ} {x₀ : E}
    (hF : HasGHFrechetDerivAt F G x₀) : HasGHHadamardDerivAt F G x₀ := by
  rcases (hasGHFrechetDerivAt_def F G x₀).mp hF with ⟨hGlin, hGcont, hlim⟩
  rw [hasGHHadamardDerivAt_def]
  refine ⟨hGlin, fun v ↦ ?_⟩
  rw [hasGHHadamardLimAt_def, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₂', hδ₂', hGball⟩ :=
    Metric.continuousAt_iff.mp (hGcont.continuousAt (x := v)) (ε / 2) hε2
  set M : ℝ := ‖v‖ + 1
  have hM : 0 < M := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨η, hη, hηbound⟩ := hlim ((ε / 2) / M) (div_pos hε2 hM)
  set δ₁ : ℝ := η / M
  set δ₂ : ℝ := min δ₂' 1
  have hp₁ : Ioo (0 : ℝ) δ₁ ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (div_pos hη hM)
  have hp₂ : Metric.ball v δ₂ ∈ 𝓝 v := Metric.ball_mem_nhds v (lt_min hδ₂' zero_lt_one)
  refine Filter.eventually_prod_iff.mpr ⟨_, hp₁, _, hp₂, fun {t} ht {h} hh ↦ ?_⟩
  have hh_cont : dist (G h) (G v) < ε / 2 := hGball (lt_of_lt_of_le hh (min_le_left _ _))
  have hquot : dist (t⁻¹ • markovSub (F (x₀ + t • h)) (F x₀)) (G h) < ε / 2 := by
    rcases eq_or_ne h 0 with rfl | hh0
    · simp [hGlin.map_zero, hε2]
    · have hhnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hhnorm_lt : ‖h‖ < M := by
        have h1 : dist h v < 1 := lt_of_lt_of_le hh (min_le_right _ _)
        have h2 : ‖h‖ ≤ dist h v + ‖v‖ := by
          rw [dist_eq_norm]
          simpa using norm_add_le (h - v) v
        linarith
      have hd_ne : t • h ≠ 0 := smul_ne_zero ht.1.ne' hh0
      have hd_norm : ‖t • h‖ = t * ‖h‖ := by
        rw [_root_.norm_smul, Real.norm_of_nonneg ht.1.le]
      have hd_lt : dist (t • h) 0 < η := by
        rw [dist_zero_right, hd_norm]
        calc t * ‖h‖ < δ₁ * M := mul_lt_mul'' ht.2 hhnorm_lt ht.1.le hhnorm_pos.le
          _ = η := div_mul_cancel₀ η hM.ne'
      have hq := hηbound hd_ne hd_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
        (inv_nonneg.mpr (_root_.norm_nonneg (t • h))) (NonemptyInterval.norm_nonneg _))] at hq
      have hdist_eq : dist (t⁻¹ • markovSub (F (x₀ + t • h)) (F x₀)) (G h) =
          ‖h‖ * (‖t • h‖⁻¹ * ‖markovSub (markovSub (F (x₀ + t • h)) (F x₀)) (G (t • h))‖) := by
        have hGh : G h = t⁻¹ • G (t • h) := by
          rw [hGlin.map_smul h t, ← mul_smul_real, inv_mul_cancel₀ ht.1.ne', one_smul]
        conv_lhs => rw [hGh]
        rw [dist_smul, abs_of_pos (inv_pos.mpr ht.1), ← norm_markovSub, hd_norm, mul_inv_rev]
        field_simp [hhnorm_pos.ne']
      rw [hdist_eq]
      calc ‖h‖ * (‖t • h‖⁻¹ * ‖markovSub (markovSub (F (x₀ + t • h)) (F x₀)) (G (t • h))‖)
          < M * ((ε / 2) / M) :=
            mul_lt_mul'' hhnorm_lt hq hhnorm_pos.le
              (mul_nonneg (inv_nonneg.mpr (_root_.norm_nonneg (t • h)))
                (NonemptyInterval.norm_nonneg _))
        _ = ε / 2 := mul_div_cancel₀ _ hM.ne'
  calc dist (t⁻¹ • markovSub (F (x₀ + t • h)) (F x₀)) (G v)
      ≤ dist (t⁻¹ • markovSub (F (x₀ + t • h)) (F x₀)) (G h) + dist (G h) (G v) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hquot hh_cont
    _ = ε := add_halves ε

/-- On any proper real normed space (in particular every finite-dimensional space such as
`EuclideanSpace ℝ (Fin n)`), `gH`-Hadamard differentiability implies `gH`-Fréchet
differentiability with the same derivative operator. -/
theorem HasGHHadamardDerivAt.hasGHFrechetDerivAt_of_properSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F G : E → NonemptyInterval ℝ} {x₀ : E}
    (hF : HasGHHadamardDerivAt F G x₀) : HasGHFrechetDerivAt F G x₀ := by
  have hGcont : Continuous G := hF.continuous_deriv
  rcases (hasGHHadamardDerivAt_def F G x₀).mp hF with ⟨hGlin, hlim⟩
  rw [hasGHFrechetDerivAt_def]
  refine ⟨hGlin, hGcont, ?_⟩
  set Q : E → ℝ := fun d ↦ ‖d‖⁻¹ * ‖markovSub (markovSub (F (x₀ + d)) (F x₀)) (G d)‖
  by_contra hnot
  rw [Metric.tendsto_nhdsWithin_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hex : ∀ k : ℕ, ∃ d : E, d ≠ 0 ∧ ‖d‖ < 1 / (k + 1 : ℝ) ∧ ε ≤ dist (Q d) 0 := by
    intro k
    obtain ⟨d, hd_ne, hd_lt, hd_ge⟩ := hbad (1 / (k + 1 : ℝ)) (by positivity)
    rw [dist_zero_right] at hd_lt
    exact ⟨d, hd_ne, hd_lt, hd_ge⟩
  choose d hd_ne hd_norm hd_ge using hex
  set t : ℕ → ℝ := fun k ↦ ‖d k‖
  set w : ℕ → E := fun k ↦ (t k)⁻¹ • d k
  have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.mpr (hd_ne k)
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ (hd_norm k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hw_mem : ∀ k, w k ∈ Metric.sphere (0 : E) 1 := by
    intro k
    rw [Metric.mem_sphere, dist_zero_right, _root_.norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le), inv_mul_cancel₀ (ht_pos k).ne']
  obtain ⟨v, _, φ, hφmono, hw_conv⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hw_mem
  have hhad := ((hasGHHadamardLimAt_iff_seq F (G v) x₀ v).mp (hlim v))
    (t ∘ φ) (w ∘ φ) (fun k ↦ ht_pos (φ k)) (ht_lim.comp hφmono.tendsto_atTop) hw_conv
  have hGw : Tendsto (fun k ↦ G (w (φ k))) atTop (𝓝 (G v)) :=
    (hGcont.tendsto v).comp hw_conv
  have hdiff : Tendsto (fun k ↦ dist
      ((t (φ k))⁻¹ • markovSub (F (x₀ + t (φ k) • w (φ k))) (F x₀)) (G (w (φ k))))
      atTop (𝓝 0) := by
    simpa using Filter.Tendsto.dist hhad hGw
  have hQ_eq : ∀ k, Q (d (φ k)) =
      dist ((t (φ k))⁻¹ • markovSub (F (x₀ + t (φ k) • w (φ k))) (F x₀)) (G (w (φ k))) := by
    intro k
    have htw : t (φ k) • w (φ k) = d (φ k) := smul_inv_smul₀ (ht_pos (φ k)).ne' (d (φ k))
    have hGd : G (d (φ k)) = t (φ k) • G (w (φ k)) := by
      rw [← htw, hGlin.map_smul _ (t (φ k))]
    dsimp only [Q]
    have hg_inv : (t (φ k))⁻¹ • (t (φ k) • G (w (φ k))) = G (w (φ k)) := by
      rw [← mul_smul_real, inv_mul_cancel₀ (ht_pos (φ k)).ne', one_smul]
    rw [dist_comm, ← norm_markovSub, ← hg_inv, ← smul_markovSub,
      NonemptyInterval.norm_smul, abs_of_pos (inv_pos.mpr (ht_pos (φ k))),
      markovSub_comm_neg (t (φ k) • G (w (φ k))), norm_neg]
    simp only [t, htw, hGd]
  have hQ_lim : Tendsto (fun k ↦ Q (d (φ k))) atTop (𝓝 0) := hdiff.congr fun k ↦ (hQ_eq k).symm
  rw [Metric.tendsto_atTop] at hQ_lim
  obtain ⟨N, hN⟩ := hQ_lim ε hε
  linarith [hN N le_rfl, hd_ge (φ N)]

/-- Equivalence of `gH`-Fréchet and `gH`-Hadamard derivatives on `EuclideanSpace ℝ (Fin n)`. -/
theorem hasGHFrechetDerivAt_iff_hasGHHadamardDerivAt {n : ℕ}
    {F G : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    HasGHFrechetDerivAt F G x₀ ↔ HasGHHadamardDerivAt F G x₀ :=
  ⟨HasGHFrechetDerivAt.hasGHHadamardDerivAt,
    HasGHHadamardDerivAt.hasGHFrechetDerivAt_of_properSpace⟩

/-- Equivalence of `gH`-Fréchet and `gH`-Hadamard differentiability on
`EuclideanSpace ℝ (Fin n)`. -/
theorem ghFrechetDifferentiableAt_iff_ghHadamardDifferentiableAt {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    GHFrechetDifferentiableAt F x₀ ↔ GHHadamardDifferentiableAt F x₀ := by
  rw [ghFrechetDifferentiableAt_def, ghHadamardDifferentiableAt_def]
  exact exists_congr fun _ ↦ hasGHFrechetDerivAt_iff_hasGHHadamardDerivAt

private noncomputable def yuBadSeq (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ((1 : ℝ) / (k + 1 : ℝ)) • lp.single 2 k (1 : ℝ)

private noncomputable def yuBadSet : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Set.range yuBadSeq

/-- Infinite-dimensional degenerate interval-valued function on `ℓ²(ℕ, ℝ)` separating `gH`-Hadamard
differentiability from `gH`-Fréchet differentiability at the origin. -/
noncomputable def yuCounterexampleIVF (x : lp (fun _ : ℕ ↦ ℝ) 2) : NonemptyInterval ℝ := by
  classical
  exact NonemptyInterval.pure (if x ∈ yuBadSet then ‖x‖ else 0)

private lemma norm_yuBadSeq (k : ℕ) : ‖yuBadSeq k‖ = 1 / (k + 1 : ℝ) := by
  have hk : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) := by positivity
  rw [yuBadSeq, _root_.norm_smul, Real.norm_of_nonneg hk,
    lp.norm_single (by positivity : (0 : ℝ≥0∞) < 2), norm_one, mul_one]

private lemma yuCounterexampleIVF_zero : yuCounterexampleIVF 0 = 0 := by
  classical
  have h0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∉ yuBadSet := by
    rintro ⟨k, hk⟩
    have hnorm := congrArg norm hk
    rw [norm_yuBadSeq, _root_.norm_zero] at hnorm
    have hkpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    linarith
  change NonemptyInterval.pure (if (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ yuBadSet then _ else _) = 0
  rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h0, pure_zero_eq]

/-- The `ℓ²` counterexample `yuCounterexampleIVF` is a degenerate interval-valued function on the
whole space. -/
theorem isDegenerateIVFOn_yuCounterexampleIVF :
    IsDegenerateIVFOn yuCounterexampleIVF univ := by
  classical
  rw [isDegenerateIVFOn_iff]
  intro x _
  change (NonemptyInterval.pure _).fst = (NonemptyInterval.pure _).snd
  rfl

/-- At the origin of `ℓ²(ℕ, ℝ)`, `yuCounterexampleIVF` has `gH`-Hadamard derivative `0`. -/
theorem hasGHHadamardDerivAt_yuCounterexampleIVF_zero :
    HasGHHadamardDerivAt yuCounterexampleIVF (fun _ ↦ 0) 0 := by
  classical
  rw [hasGHHadamardDerivAt_def]
  refine ⟨isLinearIVF_zero, fun v ↦ ?_⟩
  rw [hasGHHadamardLimAt_def, Metric.tendsto_nhds]
  intro ε hε
  rcases eq_or_ne v 0 with rfl | hv0
  · have hp₁ : Ioi (0 : ℝ) ∈ 𝓝[>] 0 := self_mem_nhdsWithin
    have hp₂ : Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) ε ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hε
    refine Filter.eventually_prod_iff.mpr ⟨_, hp₁, _, hp₂, fun {t} ht {h} hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    rw [zero_add, yuCounterexampleIVF_zero, markovSub_zero, ← norm_eq_dist_zero,
      NonemptyInterval.norm_smul, abs_of_pos (inv_pos.mpr ht)]
    change t⁻¹ * ‖NonemptyInterval.pure (if t • h ∈ yuBadSet then ‖t • h‖ else 0)‖ < ε
    split_ifs with hmem
    · rw [norm_pure, abs_norm, _root_.norm_smul, Real.norm_of_nonneg ht.le,
        inv_mul_cancel_left₀ ht.ne']
      exact hh
    · simpa [pure_zero_eq] using hε
  · have hex : ∃ j₀ : ℕ, v j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (lp.ext (funext hall))
    obtain ⟨j₀, hj₀⟩ := hex
    have hvj : 0 < |v j₀| := abs_pos.mpr hj₀
    set δ₂ : ℝ := |v j₀| / 2
    set δ₁ : ℝ := (1 / (j₀ + 1 : ℝ)) / (2 * |v j₀|)
    have hp₁ : Ioo (0 : ℝ) δ₁ ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by positivity)
    have hp₂ : Metric.ball v δ₂ ∈ 𝓝 v := Metric.ball_mem_nhds v (half_pos hvj)
    refine Filter.eventually_prod_iff.mpr ⟨_, hp₁, _, hp₂, fun {t} ht {h} hh ↦ ?_⟩
    rw [dist_eq_norm] at hh
    have hcoord_diff : |h j₀ - v j₀| < |v j₀| / 2 :=
      lt_of_le_of_lt (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (h - v) j₀) hh
    have hhj_pos : |v j₀| / 2 < |h j₀| := by
      have htri : |v j₀| ≤ |h j₀ - v j₀| + |h j₀| := by
        simpa [abs_sub_comm] using abs_sub_le (v j₀) (h j₀) 0
      linarith
    have hhj_lt : |h j₀| < 2 * |v j₀| := by
      have htri : |h j₀| ≤ |h j₀ - v j₀| + |v j₀| := by
        calc |h j₀| = |(h j₀ - v j₀) + v j₀| := by ring_nf
          _ ≤ |h j₀ - v j₀| + |v j₀| := abs_add_le _ _
      linarith
    have hnotmem : t • h ∉ yuBadSet := by
      rintro ⟨k, hk⟩
      have heval := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x j₀) hk.symm
      simp only [yuBadSeq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply] at heval
      rcases eq_or_ne j₀ k with rfl | hne
      · rw [Pi.single_eq_same, mul_one] at heval
        have habs : |t * h j₀| = 1 / (j₀ + 1 : ℝ) := by
          rw [heval, abs_of_pos (by positivity)]
        rw [abs_mul, abs_of_pos ht.1] at habs
        have hlt : t * |h j₀| < 1 / (j₀ + 1 : ℝ) := by
          calc t * |h j₀| < δ₁ * (2 * |v j₀|) :=
                mul_lt_mul'' ht.2 hhj_lt ht.1.le (by positivity)
            _ = 1 / (j₀ + 1 : ℝ) := div_mul_cancel₀ _ (by positivity)
        linarith
      · rw [Pi.single_eq_of_ne hne, mul_zero] at heval
        have hne0 : h j₀ ≠ 0 := abs_pos.mp (lt_trans (half_pos hvj) hhj_pos)
        exact mul_ne_zero ht.1.ne' hne0 heval
    rw [zero_add, yuCounterexampleIVF_zero, markovSub_zero]
    change dist (t⁻¹ • NonemptyInterval.pure (if t • h ∈ yuBadSet then ‖t • h‖ else 0)) 0 < ε
    rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnotmem, pure_zero_eq,
      NonemptyInterval.smul_zero, dist_self]
    exact hε

/-- Despite being degenerate and `gH`-Hadamard differentiable at `0`, `yuCounterexampleIVF` is not
`gH`-Fréchet differentiable at `0` on `ℓ²(ℕ, ℝ)`. -/
theorem not_ghFrechetDifferentiableAt_yuCounterexampleIVF_zero :
    ¬ GHFrechetDifferentiableAt yuCounterexampleIVF 0 := by
  classical
  intro hfre
  obtain ⟨G, hG⟩ := (ghFrechetDifferentiableAt_def yuCounterexampleIVF 0).mp hfre
  have hG0 : G = fun _ ↦ 0 :=
    hG.hasGHHadamardDerivAt.unique hasGHHadamardDerivAt_yuCounterexampleIVF_zero
  subst hG0
  rcases (hasGHFrechetDerivAt_def yuCounterexampleIVF (fun _ ↦ 0) 0).mp hG with ⟨_, _, hlim⟩
  have hseq_tendsto : Tendsto yuBadSeq atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k hk ↦ ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero, norm_yuBadSeq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    · have hnorm := congrArg norm hk
      rw [norm_yuBadSeq, _root_.norm_zero] at hnorm
      have hkpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      linarith
  have hcomp : Tendsto (fun k : ℕ ↦ ‖yuBadSeq k‖⁻¹ *
      ‖markovSub (markovSub (yuCounterexampleIVF (0 + yuBadSeq k)) (yuCounterexampleIVF 0)) 0‖)
      atTop (𝓝 0) := hlim.comp hseq_tendsto
  have heq1 : (fun k : ℕ ↦
      ‖yuBadSeq k‖⁻¹ *
        ‖markovSub (markovSub (yuCounterexampleIVF (0 + yuBadSeq k)) (yuCounterexampleIVF 0)) 0‖) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext k
    have hmem : yuBadSeq k ∈ yuBadSet := ⟨k, rfl⟩
    have hkpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    rw [zero_add, yuCounterexampleIVF_zero, markovSub_zero, markovSub_zero]
    change ‖yuBadSeq k‖⁻¹ *
      ‖NonemptyInterval.pure (if yuBadSeq k ∈ yuBadSet then ‖yuBadSeq k‖ else 0)‖ = 1
    rw [ite_eq_left_iff.mpr fun hm ↦ absurd hmem hm, norm_pure, abs_norm, norm_yuBadSeq,
      inv_mul_cancel₀ hkpos.ne']
  rw [heq1] at hcomp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hcomp)

/-! ### Generalized Hukuhara continuity from Hadamard differentiability -/

/-- Existence of the directional `gH`-Hadamard limit at `0` implies `gH`-continuity at `x₀` on any
real normed space. -/
theorem HasGHHadamardLimAt.isGHContinuousAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → NonemptyInterval ℝ} {L : NonemptyInterval ℝ} {x₀ : E}
    (h0 : HasGHHadamardLimAt F L x₀ 0) : IsGHContinuousAt F x₀ := by
  rw [isGHContinuousAt_def, Metric.tendsto_nhds]
  have h1 : ∀ᶠ p : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 0,
      dist (p.1⁻¹ • markovSub (F (x₀ + p.1 • p.2)) (F x₀)) L < 1 := by
    rw [hasGHHadamardLimAt_def, Metric.tendsto_nhds] at h0
    exact h0 1 zero_lt_one
  obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := Filter.eventually_prod_iff.mp h1
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhdsWithin_iff.mp hp₁
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhds_iff.mp hp₂
  intro ε hε
  set B : ℝ := 1 + ‖L‖
  have hB : 0 < B := by linarith [NonemptyInterval.norm_nonneg L]
  set r : ℝ := min δ₁ (min δ₂ (ε / B))
  have hr : 0 < r := lt_min hδ₁ (lt_min hδ₂ (div_pos hε hB))
  refine Metric.eventually_nhds_iff.mpr ⟨r ^ 2, sq_pos_of_pos hr, fun {d} hd ↦ ?_⟩
  rw [dist_zero_right] at hd
  rcases eq_or_ne d 0 with rfl | hd0
  · simpa using hε
  · have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    set t : ℝ := Real.sqrt ‖d‖
    set w : E := t⁻¹ • d
    have htpos : 0 < t := Real.sqrt_pos.mpr hdpos
    have htr : t < r := by
      calc Real.sqrt ‖d‖ < Real.sqrt (r ^ 2) := Real.sqrt_lt_sqrt hdpos.le hd
        _ = r := Real.sqrt_sq hr.le
    have htw : t • w = d := smul_inv_smul₀ htpos.ne' d
    have hwnorm : ‖w‖ = t := by
      rw [_root_.norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le),
        ← Real.mul_self_sqrt hdpos.le, inv_mul_cancel_left₀ htpos.ne']
    have ht_dist : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
      exact lt_of_lt_of_le htr (min_le_left _ _)
    have ht_p₁ : p₁ t := hsub₁ ⟨ht_dist, htpos⟩
    have hw_p₂ : p₂ w := hsub₂ (by
      rw [Metric.mem_ball, dist_zero_right, hwnorm]
      exact lt_of_lt_of_le htr (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hdistL : dist (t⁻¹ • markovSub (F (x₀ + t • w)) (F x₀)) L < 1 := hp ht_p₁ hw_p₂
    have hnorm_quot : ‖t⁻¹ • markovSub (F (x₀ + d)) (F x₀)‖ < B := by
      rw [← htw, norm_eq_dist_zero]
      calc dist (t⁻¹ • markovSub (F (x₀ + t • w)) (F x₀)) 0
          ≤ dist (t⁻¹ • markovSub (F (x₀ + t • w)) (F x₀)) L + dist L 0 := dist_triangle _ _ _
        _ < 1 + ‖L‖ := by rw [← norm_eq_dist_zero]; linarith
    rw [NonemptyInterval.norm_smul, abs_of_pos (inv_pos.mpr htpos)] at hnorm_quot
    rw [← norm_eq_dist_zero]
    have hlt_tB : ‖markovSub (F (x₀ + d)) (F x₀)‖ < t * B := by
      have hmul := mul_lt_mul_of_pos_left hnorm_quot htpos
      rwa [mul_inv_cancel_left₀ htpos.ne'] at hmul
    have ht_eps : t < ε / B :=
      lt_of_lt_of_le htr (le_trans (min_le_right _ _) (min_le_right _ _))
    calc ‖markovSub (F (x₀ + d)) (F x₀)‖ < t * B := hlt_tB
      _ < (ε / B) * B := mul_lt_mul_of_pos_right ht_eps hB
      _ = ε := div_mul_cancel₀ ε hB.ne'

/-- If `F` has a `gH`-Hadamard derivative at `x₀`, then `F` is `gH`-continuous at `x₀`. -/
theorem HasGHHadamardDerivAt.isGHContinuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F G : E → NonemptyInterval ℝ} {x₀ : E}
    (h : HasGHHadamardDerivAt F G x₀) : IsGHContinuousAt F x₀ :=
  (((hasGHHadamardDerivAt_def F G x₀).mp h).2 0).isGHContinuousAt

/-- Every `gH`-Hadamard differentiable interval-valued function at `x₀` is `gH`-continuous at
`x₀`. -/
theorem GHHadamardDifferentiableAt.isGHContinuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → NonemptyInterval ℝ} {x₀ : E}
    (h : GHHadamardDifferentiableAt F x₀) : IsGHContinuousAt F x₀ := by
  obtain ⟨_, hG⟩ := (ghHadamardDifferentiableAt_def F x₀).mp h
  exact hG.isGHContinuousAt

/-- Every `gH`-Hadamard differentiable interval-valued function at `x₀` is continuous at `x₀`. -/
theorem GHHadamardDifferentiableAt.continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → NonemptyInterval ℝ} {x₀ : E}
    (h : GHHadamardDifferentiableAt F x₀) : ContinuousAt F x₀ :=
  (isGHContinuousAt_iff_continuousAt F x₀).mp h.isGHContinuousAt

/-- The norm-scaled interval-valued function `x ↦ ‖x‖ • C`. -/
def exampleNormIVF {E : Type*} [SeminormedAddCommGroup E] (C : NonemptyInterval ℝ) (x : E) :
    NonemptyInterval ℝ :=
  ‖x‖ • C

@[simp]
theorem exampleNormIVF_apply {E : Type*} [SeminormedAddCommGroup E] (C : NonemptyInterval ℝ)
    (x : E) : exampleNormIVF C x = ‖x‖ • C := by rfl

/-- The norm-scaled interval-valued function `x ↦ ‖x‖ • C` is `gH`-continuous at `0` and admits the
directional `gH`-Hadamard limit `‖v‖ • C` at `0` in every direction `v`. -/
theorem hasGHHadamardLimAt_exampleNormIVF_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (C : NonemptyInterval ℝ) :
    IsGHContinuousAt (exampleNormIVF (E := E) C) 0 ∧
      ∀ v : E, HasGHHadamardLimAt (exampleNormIVF C) (‖v‖ • C) 0 v := by
  have hcont : Continuous (exampleNormIVF (E := E) C) :=
    NonemptyInterval.continuous_smul.comp (continuous_norm.prodMk continuous_const)
  refine ⟨(isGHContinuousAt_iff_continuousAt _ 0).mpr (hcont.tendsto 0), fun v ↦ ?_⟩
  rw [hasGHHadamardLimAt_def]
  have htend : Tendsto (fun p : ℝ × E ↦ ‖p.2‖ • C) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 (‖v‖ • C)) :=
    (hcont.tendsto v).comp tendsto_snd
  refine htend.congr' ?_
  filter_upwards [eventually_pos_fst v] with ⟨t, h⟩ (ht : 0 < t)
  symm
  dsimp only
  rw [zero_add, exampleNormIVF_apply, exampleNormIVF_apply, _root_.norm_zero,
    NonemptyInterval.zero_smul, markovSub_zero, _root_.norm_smul, Real.norm_of_nonneg ht.le,
    ← mul_smul_real, inv_mul_cancel_left₀ ht.ne']

/-- When `n ≥ 1` (`[NeZero n]`) and `C` is not symmetric about `0` (`C.fst + C.snd ≠ 0`),
`v ↦ ‖v‖ • C` on `EuclideanSpace ℝ (Fin n)` is not a linear IVF. -/
theorem not_isLinearIVF_exampleNormIVF {n : ℕ} [NeZero n] {C : NonemptyInterval ℝ}
    (hC : C.fst + C.snd ≠ 0) :
    ¬ IsLinearIVF (exampleNormIVF (E := EuclideanSpace ℝ (Fin n)) C) := by
  intro hlin
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, NeZero.pos n⟩) h0
    simp [e₀] at h1
  have hr : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀
  have hneg := hlin.map_smul e₀ (-1)
  rw [exampleNormIVF_apply, exampleNormIVF_apply, _root_.neg_one_smul, _root_.norm_neg,
    NonemptyInterval.neg_one_smul] at hneg
  have hsum : (‖e₀‖ • C).fst + (‖e₀‖ • C).snd = (-(‖e₀‖ • C)).fst + (-(‖e₀‖ • C)).snd :=
    congrArg (fun x : NonemptyInterval ℝ ↦ x.fst + x.snd) hneg
  rw [smul_of_nonneg hr.le] at hsum
  simp only [fst_neg, snd_neg] at hsum
  exact mul_ne_zero hr.ne' hC (by linarith)

/-- Converse failure for `gH`-continuity vs. `gH`-Hadamard differentiability: for `n ≥ 1` and
`C.fst + C.snd ≠ 0` (for instance `C = [1, 2]`), `x ↦ ‖x‖ • C` is `gH`-continuous at `0` and has
directional Hadamard limits in all directions, yet is not `gH`-Hadamard differentiable at `0`. -/
theorem not_ghHadamardDifferentiableAt_exampleNormIVF {n : ℕ} [NeZero n] {C : NonemptyInterval ℝ}
    (hC : C.fst + C.snd ≠ 0) :
    ¬ GHHadamardDifferentiableAt (exampleNormIVF (E := EuclideanSpace ℝ (Fin n)) C) 0 := by
  intro hdiff
  obtain ⟨G, hG⟩ := (ghHadamardDifferentiableAt_def _ 0).mp hdiff
  rcases (hasGHHadamardDerivAt_def _ G 0).mp hG with ⟨hGlin, hGlim⟩
  have hlim := (hasGHHadamardLimAt_exampleNormIVF_zero (E := EuclideanSpace ℝ (Fin n)) C).2
  have hGeq : G = exampleNormIVF C := funext fun v ↦ (hGlim v).unique (hlim v)
  exact not_isLinearIVF_exampleNormIVF hC (hGeq ▸ hGlin)

/-- Discrepancy counterexample for the unrestricted norm-interval remark: for the nonzero symmetric
interval `C = [-1, 1]` (`C.fst + C.snd = 0`), `x ↦ ‖x‖ • C` is a linear IVF and is `gH`-Hadamard
differentiable at `0`. -/
theorem erratum_remark_conv_the1_symmetric_interval (n : ℕ) :
    let C : NonemptyInterval ℝ := ⟨(-1, 1), by norm_num⟩
    C ≠ 0 ∧
      IsLinearIVF (exampleNormIVF (E := EuclideanSpace ℝ (Fin n)) C) ∧
      HasGHHadamardDerivAt (exampleNormIVF (E := EuclideanSpace ℝ (Fin n)) C)
        (exampleNormIVF C) 0 := by
  intro C
  have hCne : C ≠ 0 := by
    intro h
    have hs := congrArg (fun x : NonemptyInterval ℝ ↦ x.snd) h
    norm_num [C] at hs
  have hsmulC : ∀ r : ℝ, r • C = |r| • C := by
    intro r
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_nonpos hr, smul_of_nonpos hr, smul_of_nonneg (neg_nonneg.mpr hr)]
      ext <;> simp [C]
  have hlin : IsLinearIVF (exampleNormIVF (E := EuclideanSpace ℝ (Fin n)) C) := by
    rw [isLinearIVF_def]
    refine ⟨fun x c ↦ ?_, fun x y ↦ ?_⟩
    · rw [exampleNormIVF_apply, exampleNormIVF_apply, _root_.norm_smul, Real.norm_eq_abs,
        mul_comm, mul_smul_real, ← hsmulC c, ← mul_smul_real, mul_comm, mul_smul_real]
    · simp only [exampleNormIVF_apply]
      have hx := norm_nonneg x
      have hy := norm_nonneg y
      have hxy := norm_nonneg (x + y)
      rcases (norm_add_le x y).eq_or_lt with heq | hlt
      · left
        rw [heq, add_smul_of_mul_nonneg (mul_nonneg hx hy)]
      · right
        rw [intervalsIncomparable_iff_endpoints]
        left
        rw [smul_of_nonneg hx, smul_of_nonneg hy, smul_of_nonneg hxy]
        simp only [fst_add, snd_add, C]
        exact ⟨by linarith, by linarith⟩
  exact ⟨hCne, hlin, (hasGHHadamardDerivAt_def _ _ 0).mpr
    ⟨hlin, (hasGHHadamardLimAt_exampleNormIVF_zero (E := EuclideanSpace ℝ (Fin n)) C).2⟩⟩

/-! ### Comparison with Gâteaux and directional derivatives -/

/-- Any `gH`-Hadamard derivative at `x₀` is also a `gH`-Gâteaux derivative at `x₀`. -/
theorem HasGHHadamardDerivAt.hasGHGateauxDerivAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {F G : E → NonemptyInterval ℝ} {x₀ : E}
    (h : HasGHHadamardDerivAt F G x₀) : HasGHGateauxDerivAt F G x₀ := by
  rcases (hasGHHadamardDerivAt_def F G x₀).mp h with ⟨hlin, hlim⟩
  exact (hasGHGateauxDerivAt_def F G x₀).mpr
    ⟨hlin, h.continuous_deriv, fun v ↦ (hlim v).hasGHDirDerivAt⟩

/-- Any `gH`-Hadamard derivative at `x₀` yields the `gH`-directional derivative in every direction
`v`. -/
theorem HasGHHadamardDerivAt.hasGHDirDerivAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {F G : E → NonemptyInterval ℝ} {x₀ : E}
    (h : HasGHHadamardDerivAt F G x₀) (v : E) : HasGHDirDerivAt F (G v) x₀ v :=
  (((hasGHHadamardDerivAt_def F G x₀).mp h).2 v).hasGHDirDerivAt

/-- Planar rational interval-valued function `((x₀ ^ 6) / ((x₁ - x₀ ^ 2) ^ 2 + x₀ ^ 8)) • C` off
`0` and `0` at `0`, used to separate `gH`-Gâteaux from `gH`-Hadamard differentiability and to show
failure of the Gâteaux chain rule. -/
noncomputable def gateauxCounterexampleIVF (C : NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : NonemptyInterval ℝ := by
  classical
  exact if x = 0 then 0 else ((x 0) ^ 6 / ((x 1 - (x 0) ^ 2) ^ 2 + (x 0) ^ 8)) • C

theorem gateauxCounterexampleIVF_zero (C : NonemptyInterval ℝ) :
    gateauxCounterexampleIVF C 0 = 0 := by
  classical
  change (if (0 : EuclideanSpace ℝ (Fin 2)) = 0 then 0 else _) = 0
  simp

theorem gateauxCounterexampleIVF_of_ne_zero (C : NonemptyInterval ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    gateauxCounterexampleIVF C x =
      ((x 0) ^ 6 / ((x 1 - (x 0) ^ 2) ^ 2 + (x 0) ^ 8)) • C := by
  classical
  change (if x = 0 then 0 else _) = _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- For every nonzero `x ∈ ℝ²`, the denominator `(x₁ - x₀ ^ 2) ^ 2 + x₀ ^ 8` in
`gateauxCounterexampleIVF` is strictly positive. -/
theorem gateauxCounterexample_denom_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < (x 1 - (x 0) ^ 2) ^ 2 + (x 0) ^ 8 := by
  have h1 : 0 ≤ (x 1 - (x 0) ^ 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (x 0) ^ 8 := by positivity
  refine lt_of_le_of_ne (add_nonneg h1 h2) fun h0 ↦ hx ?_
  have hx0_pow : (x 0) ^ 8 = 0 := by linarith
  have hx0 : x 0 = 0 := (pow_eq_zero_iff (by decide)).mp hx0_pow
  have hx1_sq : (x 1 - 0 ^ 2) ^ 2 = 0 := by rw [← hx0]; linarith
  have hx1 : x 1 = 0 := by linarith [(pow_eq_zero_iff (by decide)).mp hx1_sq]
  ext i
  fin_cases i
  · exact hx0
  · exact hx1

/-- For any compact interval `C`, `gateauxCounterexampleIVF C` has `gH`-Gâteaux derivative `0` at
`0`. -/
theorem hasGHGateauxDerivAt_gateauxCounterexampleIVF (C : NonemptyInterval ℝ) :
    HasGHGateauxDerivAt (gateauxCounterexampleIVF C) (fun _ ↦ 0) 0 := by
  rw [hasGHGateauxDerivAt_def]
  refine ⟨isLinearIVF_zero, continuous_const, fun h ↦ ?_⟩
  rw [hasGHDirDerivAt_def]
  rcases eq_or_ne (h 0) 0 with hh0 | hh0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    symm
    rw [zero_add, gateauxCounterexampleIVF_zero, markovSub_zero]
    rcases eq_or_ne (t • h) 0 with hth | hth
    · simp [hth, gateauxCounterexampleIVF_zero]
    · rw [gateauxCounterexampleIVF_of_ne_zero C hth]
      simp [hh0]
  · have hne : ∀ t : ℝ, 0 < t → t • h ≠ 0 := fun t ht h0 ↦
      mul_ne_zero ht.ne' hh0 (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0)
    rcases eq_or_ne (h 1) 0 with hh1 | hh1
    · have hsc : Tendsto (fun t : ℝ ↦ (t * (h 0) ^ 6 / ((h 0) ^ 4 + t ^ 4 * (h 0) ^ 8)) • C)
          (𝓝[>] 0) (𝓝 0) := by
        have hd0 : (h 0) ^ 4 + (0 : ℝ) ^ 4 * (h 0) ^ 8 ≠ 0 := by
          simpa using pow_ne_zero 4 hh0
        have hr : ContinuousAt
            (fun t : ℝ ↦ t * (h 0) ^ 6 / ((h 0) ^ 4 + t ^ 4 * (h 0) ^ 8)) 0 :=
          (continuousAt_id.mul continuousAt_const).div
            (continuousAt_const.add ((continuousAt_id.pow 4).mul continuousAt_const)) hd0
        have hrt : Tendsto (fun t : ℝ ↦ t * (h 0) ^ 6 / ((h 0) ^ 4 + t ^ 4 * (h 0) ^ 8))
            (𝓝 0) (𝓝 0) := by simpa using hr.tendsto
        have hc := (NonemptyInterval.continuous_smul.tendsto (0, C)).comp
          (hrt.prodMk_nhds tendsto_const_nhds)
        simpa [Function.comp_def] using hc.mono_left nhdsWithin_le_nhds
      refine hsc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      symm
      rw [zero_add, gateauxCounterexampleIVF_zero, markovSub_zero,
        gateauxCounterexampleIVF_of_ne_zero C (hne t ht), ← mul_smul_real]
      congr 1
      have hd1 : (((t * h 0) ^ 2) ^ 2 + (t * h 0) ^ 8) ≠ 0 := by
        have hpos : 0 < (t * h 0) ^ 4 := Even.pow_pos (by decide) (mul_ne_zero ht.ne' hh0)
        have hnn : 0 ≤ (t * h 0) ^ 8 := by positivity
        linarith
      have hd2 : (h 0) ^ 4 + t ^ 4 * (h 0) ^ 8 ≠ 0 := by
        have hpos : 0 < (h 0) ^ 4 := Even.pow_pos (by decide) hh0
        have hnn : 0 ≤ t ^ 4 * (h 0) ^ 8 := by positivity
        linarith
      simp only [PiLp.smul_apply, smul_eq_mul, hh1, mul_zero, zero_sub, neg_sq]
      rw [inv_mul_eq_div, div_div, div_eq_div_iff (mul_ne_zero hd1 ht.ne') hd2]
      ring
    · have hsc : Tendsto
          (fun t : ℝ ↦ (t ^ 3 * (h 0) ^ 6 / ((h 1 - t * (h 0) ^ 2) ^ 2 + t ^ 6 * (h 0) ^ 8)) • C)
          (𝓝[>] 0) (𝓝 0) := by
        have hd0 : (h 1 - (0 : ℝ) * (h 0) ^ 2) ^ 2 + (0 : ℝ) ^ 6 * (h 0) ^ 8 ≠ 0 := by
          simpa using pow_ne_zero 2 hh1
        have hr : ContinuousAt (fun t : ℝ ↦
            t ^ 3 * (h 0) ^ 6 / ((h 1 - t * (h 0) ^ 2) ^ 2 + t ^ 6 * (h 0) ^ 8)) 0 :=
          ((continuousAt_id.pow 3).mul continuousAt_const).div
            (((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).pow 2).add
              ((continuousAt_id.pow 6).mul continuousAt_const)) hd0
        have hrt : Tendsto (fun t : ℝ ↦
            t ^ 3 * (h 0) ^ 6 / ((h 1 - t * (h 0) ^ 2) ^ 2 + t ^ 6 * (h 0) ^ 8))
            (𝓝 0) (𝓝 0) := by simpa using hr.tendsto
        have hc := (NonemptyInterval.continuous_smul.tendsto (0, C)).comp
          (hrt.prodMk_nhds tendsto_const_nhds)
        simpa [Function.comp_def] using hc.mono_left nhdsWithin_le_nhds
      refine hsc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      symm
      rw [zero_add, gateauxCounterexampleIVF_zero, markovSub_zero,
        gateauxCounterexampleIVF_of_ne_zero C (hne t ht), ← mul_smul_real]
      congr 1
      have hd1 : ((t * h 1 - (t * h 0) ^ 2) ^ 2 + (t * h 0) ^ 8) ≠ 0 := by
        have hpos := gateauxCounterexample_denom_pos (hne t ht)
        simpa [PiLp.smul_apply, smul_eq_mul] using hpos.ne'
      have hd2 : (h 1 - t * (h 0) ^ 2) ^ 2 + t ^ 6 * (h 0) ^ 8 ≠ 0 := by
        intro hzero
        apply hd1
        calc (t * h 1 - (t * h 0) ^ 2) ^ 2 + (t * h 0) ^ 8
            = t ^ 2 * ((h 1 - t * (h 0) ^ 2) ^ 2 + t ^ 6 * (h 0) ^ 8) := by ring
          _ = 0 := by rw [hzero, mul_zero]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [inv_mul_eq_div, div_div, div_eq_div_iff (mul_ne_zero hd1 ht.ne') hd2]
      ring

/-- The concrete planar interval-valued function
`((x₀ ^ 6) / ((x₁ - x₀ ^ 2) ^ 2 + x₀ ^ 8)) • [3, 9]` separating `gH`-Gâteaux differentiability
from `gH`-Hadamard differentiability at `0`. -/
noncomputable def remarkR2IVF (x : EuclideanSpace ℝ (Fin 2)) : NonemptyInterval ℝ :=
  gateauxCounterexampleIVF ⟨(3, 9), by norm_num⟩ x

/-- `remarkR2IVF` is `gH`-Gâteaux differentiable at `0` with derivative `0`, yet along
`tₙ = 1 / (n + 1)` and `hₙ = (1 / (n + 1), 1 / (n + 1) ^ 3)` the Hadamard difference quotient
equals `(n + 1) ^ 5 • [3, 9]`, so `remarkR2IVF` has no directional `gH`-Hadamard limit at `0` in
direction `0` and is not `gH`-Hadamard differentiable at `0`. -/
theorem remark_r2_gateaux_not_hadamard :
    HasGHGateauxDerivAt remarkR2IVF (fun _ ↦ 0) 0 ∧
      (∀ n : ℕ,
        let t : ℝ := 1 / (n + 1 : ℝ)
        let h : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 ![1 / (n + 1 : ℝ), 1 / (n + 1 : ℝ) ^ 3]
        t⁻¹ • markovSub (remarkR2IVF (0 + t • h)) (remarkR2IVF 0) =
          ((n + 1 : ℝ) ^ 5) • ⟨(3, 9), by norm_num⟩) ∧
      (¬ ∃ L : NonemptyInterval ℝ, HasGHHadamardLimAt remarkR2IVF L 0 0) ∧
      ¬ GHHadamardDifferentiableAt remarkR2IVF 0 := by
  have hgateaux := hasGHGateauxDerivAt_gateauxCounterexampleIVF ⟨(3, 9), by norm_num⟩
  have hquot : ∀ n : ℕ,
      let t : ℝ := 1 / (n + 1 : ℝ)
      let h : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 ![1 / (n + 1 : ℝ), 1 / (n + 1 : ℝ) ^ 3]
      t⁻¹ • markovSub (remarkR2IVF (0 + t • h)) (remarkR2IVF 0) =
        ((n + 1 : ℝ) ^ 5) • ⟨(3, 9), by norm_num⟩ := by
    intro n t h
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hth_ne : t • h ≠ 0 := by
      intro h0
      have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
      simp [t, h] at hc
      linarith
    rw [zero_add, remarkR2IVF, remarkR2IVF, gateauxCounterexampleIVF_zero, markovSub_zero,
      gateauxCounterexampleIVF_of_ne_zero _ hth_ne, ← mul_smul_real]
    congr 1
    simp only [t, h, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hn.ne']
    ring
  have hnolim : ¬ ∃ L : NonemptyInterval ℝ, HasGHHadamardLimAt remarkR2IVF L 0 0 := by
    rintro ⟨L, hL⟩
    set t : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
    set h : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      WithLp.toLp 2 ![1 / (n + 1 : ℝ), 1 / (n + 1 : ℝ) ^ 3]
    have htpos : ∀ n, 0 < t n := fun n ↦ by positivity
    have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hh0 : Tendsto h atTop (𝓝 0) := by
      let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have hlin_comb : (fun n ↦ t n • e₀ + (t n ^ 3) • e₁) = h := by
        ext n i
        fin_cases i <;> simp [t, h, e₀, e₁]
      have ht_comb : Tendsto (fun n ↦ t n • e₀ + (t n ^ 3) • e₁) atTop (𝓝 0) := by
        simpa using (ht0.smul_const e₀).add ((ht0.pow 3).smul_const e₁)
      rwa [hlin_comb] at ht_comb
    have hseq := (hasGHHadamardLimAt_iff_seq remarkR2IVF L 0 0).mp hL t h htpos ht0 hh0
    have hsnd := (tendsto_iff_endpoints.mp hseq).2
    have hsnd_eq : (fun n ↦ ((t n)⁻¹ • markovSub (remarkR2IVF (0 + t n • h n))
        (remarkR2IVF 0)).snd) = fun n : ℕ ↦ 9 * (n + 1 : ℝ) ^ 5 := by
      ext n
      rw [hquot n, smul_of_nonneg (by positivity)]
      dsimp
      ring
    rw [hsnd_eq, Metric.tendsto_atTop] at hsnd
    obtain ⟨N, hN⟩ := hsnd 1 zero_lt_one
    obtain ⟨M, hM⟩ := exists_nat_gt (max (N : ℝ) (|L.snd| + 1))
    have hMN : N ≤ M := by exact_mod_cast le_trans (le_max_left (N : ℝ) _) hM.le
    have hdist := hN M hMN
    rw [Real.dist_eq] at hdist
    have hub : 9 * (M + 1 : ℝ) ^ 5 < |L.snd| + 1 := by
      linarith [abs_lt.mp hdist, le_abs_self L.snd]
    have hge1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hpow : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) ^ 5 := le_self_pow₀ hge1 (by decide)
    linarith [lt_of_le_of_lt (le_max_right (N : ℝ) _) hM]
  refine ⟨hgateaux, hquot, hnolim, fun hdiff ↦ ?_⟩
  obtain ⟨G, hG⟩ := (ghHadamardDifferentiableAt_def remarkR2IVF 0).mp hdiff
  exact hnolim ⟨G 0, ((hasGHHadamardDerivAt_def remarkR2IVF G 0).mp hG).2 0⟩

/-! ### Convexity and Hadamard gradient inequalities -/

/-- Subgradient inequality for convex interval-valued functions under `gH`-directional
differentiation: if `F` is convex on `S` and has `gH`-directional derivative `L` at `x₀ ∈ S` in
direction `v - x₀` for `v ∈ S`, then `compLe L (markovSub (F v) (F x₀))`. -/
theorem IsConvexIVFOn.compLe_markovSub_of_hasGHDirDerivAt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {F : E → NonemptyInterval ℝ} {S : Set E}
    (hconv : IsConvexIVFOn F S) {x₀ v : E} (hx₀ : x₀ ∈ S) (hv : v ∈ S)
    {L : NonemptyInterval ℝ} (hderiv : HasGHDirDerivAt F L x₀ (v - x₀)) :
    compLe L (markovSub (F v) (F x₀)) := by
  rcases (isConvexIVFOn_def F S).mp hconv with ⟨_, hF⟩
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine compLe_of_tendsto ((hasGHDirDerivAt_def F L x₀ (v - x₀)).mp hderiv)
    tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  have hcomb : x₀ + t • (v - x₀) = t • v + (1 - t) • x₀ := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hc : compLe (F (x₀ + t • (v - x₀))) (t • F v + (1 - t) • F x₀) := by
    rw [hcomb]
    exact hF hv hx₀ ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
  have hm := markovSub_compLe_markovSub_right (F x₀) hc
  rw [markovSub_convex_comb ht0.le ht1.le] at hm
  have hsm := compLe_smul_of_nonneg (inv_nonneg.mpr ht0.le) hm
  rwa [← mul_smul_real, inv_mul_cancel₀ ht0.ne', one_smul] at hsm

/-- Subgradient inequality for convex interval-valued functions with `gH`-Hadamard
derivative `G` at `x₀ ∈ S`: `compLe (G (v - x₀)) (markovSub (F v) (F x₀))` for all `v ∈ S`. -/
theorem IsConvexIVFOn.compLe_markovSub_of_hasGHHadamardDerivAt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {F G : E → NonemptyInterval ℝ} {S : Set E}
    (hconv : IsConvexIVFOn F S) {x₀ v : E} (hx₀ : x₀ ∈ S) (hv : v ∈ S)
    (hderiv : HasGHHadamardDerivAt F G x₀) :
    compLe (G (v - x₀)) (markovSub (F v) (F x₀)) :=
  hconv.compLe_markovSub_of_hasGHDirDerivAt hx₀ hv (hderiv.hasGHDirDerivAt (v - x₀))

/-- Non-strict-dominance characterization for convex `gH`-Hadamard differentiable interval-valued
functions: for all `x₀, v ∈ S`,
`¬ compStrictLe (markovSub (F v) (F x₀)) (G (v - x₀))`. -/
theorem IsConvexIVFOn.not_compStrictLe_markovSub_of_hasGHHadamardDerivAt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {F G : E → NonemptyInterval ℝ} {S : Set E}
    (hconv : IsConvexIVFOn F S) {x₀ v : E} (hx₀ : x₀ ∈ S) (hv : v ∈ S)
    (hderiv : HasGHHadamardDerivAt F G x₀) :
    ¬ compStrictLe (markovSub (F v) (F x₀)) (G (v - x₀)) :=
  not_compStrictLe_of_compLe (hconv.compLe_markovSub_of_hasGHHadamardDerivAt hx₀ hv hderiv)

/-- The non-convex interval-valued function `x ↦ [-4x^2, 6x^2]` on `ℝ`. -/
def remarkNee1IVF (x : ℝ) : NonemptyInterval ℝ :=
  ⟨(-4 * x ^ 2, 6 * x ^ 2), by nlinarith⟩

/-- `remarkNee1IVF` (`x ↦ [-4x^2, 6x^2]`) has `gH`-Hadamard derivative `0` at `0` and satisfies
`¬ compStrictLe (markovSub (F v) (F 0)) 0` for all `v ∈ ℝ`, yet is not convex on `ℝ`. -/
theorem remark_nee1_not_convex :
    HasGHHadamardDerivAt remarkNee1IVF (fun _ ↦ 0) 0 ∧
      (∀ v : ℝ, ¬ compStrictLe (markovSub (remarkNee1IVF v) (remarkNee1IVF 0)) 0) ∧
      ¬ IsConvexIVFOn remarkNee1IVF univ := by
  have hF0 : remarkNee1IVF 0 = 0 := by ext <;> simp [remarkNee1IVF]
  have hderiv : HasGHHadamardDerivAt remarkNee1IVF (fun _ ↦ 0) 0 := by
    rw [hasGHHadamardDerivAt_def]
    refine ⟨isLinearIVF_zero, fun v ↦ ?_⟩
    rw [hasGHHadamardLimAt_def]
    have htend : Tendsto (fun p : ℝ × ℝ ↦ p.1 • remarkNee1IVF p.2) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ p.1 • remarkNee1IVF p.2) := by
        have hFcont : Continuous remarkNee1IVF :=
          continuous_induced_rng.2
            ((continuous_const.mul (continuous_id.pow 2)).prodMk
              (continuous_const.mul (continuous_id.pow 2)))
        exact NonemptyInterval.continuous_smul.comp
          (_root_.continuous_fst.prodMk (hFcont.comp _root_.continuous_snd))
      have hbase : Tendsto (id : ℝ × ℝ → ℝ × ℝ) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 (0, v)) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
      simpa using (hc.tendsto (0, v)).comp hbase
    refine htend.congr' ?_
    filter_upwards [eventually_pos_fst v] with ⟨t, h⟩ (ht : 0 < t)
    symm
    rw [zero_add, hF0, markovSub_zero, smul_of_nonneg (inv_nonneg.mpr ht.le),
      smul_of_nonneg ht.le]
    ext <;> dsimp [remarkNee1IVF] <;> field_simp [ht.ne']
  have hnotstrict : ∀ v : ℝ, ¬ compStrictLe (markovSub (remarkNee1IVF v) (remarkNee1IVF 0)) 0 := by
    intro v
    rw [hF0, markovSub_zero, not_compStrictLe_zero_iff]
    rcases eq_or_ne v 0 with rfl | hv0
    · exact .inr hF0
    · exact .inl (by dsimp [remarkNee1IVF]; positivity)
  have hnotconv : ¬ IsConvexIVFOn remarkNee1IVF univ := by
    intro hc
    have hfst : ConvexOn ℝ univ (fun x ↦ (remarkNee1IVF x).fst) :=
      ((isConvexIVFOn_iff_endpoints remarkNee1IVF univ).mp hc).1
    rcases hfst with ⟨_, hfst_ineq⟩
    have hineq := @hfst_ineq (-1) (mem_univ _) 1 (mem_univ _) ((1 : ℝ) / 2) ((1 : ℝ) / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [remarkNee1IVF] at hineq
  exact ⟨hderiv, hnotstrict, hnotconv⟩

/-- The convex quadratic interval-valued function `x ↦ [x^2, 3x^2]` on `ℝ`. -/
def remarkConvexMonotoneIVF (x : ℝ) : NonemptyInterval ℝ :=
  ⟨(x ^ 2, 3 * x ^ 2), by nlinarith⟩

/-- `remarkConvexMonotoneIVF` (`x ↦ [x^2, 3x^2]`) is convex on `ℝ` and has `gH`-Hadamard derivative
`d ↦ (2 * x₀ * d) • [1, 3]` at every `x₀ ∈ ℝ`; at `x₀ = 1` and `v = 2`, the standard Minkowski
difference `G₁(2 - 1) + (-G₂(2 - 1))` equals `[-10, 2]`, which does not satisfy `compLe _ 0`. -/
theorem remark_convex_minkowski_diff_not_compLe :
    let C : NonemptyInterval ℝ := ⟨(1, 3), by norm_num⟩
    let G : ℝ → ℝ → NonemptyInterval ℝ := fun x₀ d ↦ (2 * x₀ * d) • C
    IsConvexIVFOn remarkConvexMonotoneIVF univ ∧
      (∀ x₀ : ℝ, HasGHHadamardDerivAt remarkConvexMonotoneIVF (G x₀) x₀) ∧
      G 1 (2 - 1) + (-G 2 (2 - 1)) = ⟨(-10, 2), by norm_num⟩ ∧
      ¬ compLe (G 1 (2 - 1) + (-G 2 (2 - 1))) 0 := by
  intro C G
  have hconv : IsConvexIVFOn remarkConvexMonotoneIVF univ := by
    rw [isConvexIVFOn_iff_endpoints]
    refine ⟨⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩,
      ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩⟩ <;>
    · dsimp [remarkConvexMonotoneIVF]
      nlinarith [sq_nonneg (x₁ - x₂), mul_nonneg ha hb]
  have hFeq : remarkConvexMonotoneIVF = exampleNormSqIVF (E := ℝ) C := by
    ext x <;>
    · rw [exampleNormSqIVF_apply, smul_of_nonneg (sq_nonneg ‖x‖)]
      simp [remarkConvexMonotoneIVF, C, mul_comm]
  have hderiv : ∀ x₀ : ℝ, HasGHHadamardDerivAt remarkConvexMonotoneIVF (G x₀) x₀ := by
    intro x₀
    have h0 := hasGHHadamardDerivAt_exampleNormSqIVF (E := ℝ) C x₀
    have hGeq : (fun d : ℝ ↦ (2 * @inner ℝ ℝ _ x₀ d) • C) = G x₀ := by
      ext d <;> simp [G, mul_comm x₀ d, mul_assoc]
    rwa [← hFeq, hGeq] at h0
  have h1 : G 1 (2 - 1) = ⟨(2, 6), by norm_num⟩ := by
    dsimp [G]; rw [smul_of_nonneg (by norm_num)]; ext <;> norm_num [C]
  have h2 : G 2 (2 - 1) = ⟨(4, 12), by norm_num⟩ := by
    dsimp [G]; rw [smul_of_nonneg (by norm_num)]; ext <;> norm_num [C]
  have hdiff : G 1 (2 - 1) + (-G 2 (2 - 1)) = ⟨(-10, 2), by norm_num⟩ := by
    rw [h1, h2]; ext <;> norm_num
  refine ⟨hconv, hderiv, hdiff, ?_⟩
  rw [hdiff, compLe_def]
  intro hle
  norm_num at hle

/-- Monotonicity of `gH`-Hadamard derivatives of convex interval-valued functions under
`markovSub`: for any convex `F` on `S` and `x₀, v ∈ S`,
`compLe (markovSub (G₁ (v - x₀)) (G₂ (v - x₀))) 0`. -/
theorem IsConvexIVFOn.markovSub_deriv_compLe_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {F G₁ G₂ : E → NonemptyInterval ℝ} {S : Set E}
    (hconv : IsConvexIVFOn F S) {x₀ v : E} (hx₀ : x₀ ∈ S) (hv : v ∈ S)
    (h₁ : HasGHHadamardDerivAt F G₁ x₀) (h₂ : HasGHHadamardDerivAt F G₂ v) :
    compLe (markovSub (G₁ (v - x₀)) (G₂ (v - x₀))) 0 := by
  have hc₁ := hconv.compLe_markovSub_of_hasGHHadamardDerivAt hx₀ hv h₁
  have hc₂ := hconv.compLe_markovSub_of_hasGHHadamardDerivAt hv hx₀ h₂
  have h₂lin := ((hasGHHadamardDerivAt_def F G₂ v).mp h₂).1
  have hneg : G₂ (x₀ - v) = -G₂ (v - x₀) := by
    rw [show x₀ - v = -(v - x₀) from (neg_sub v x₀).symm, h₂lin.map_neg]
  rw [hneg, markovSub_comm_neg (F x₀) (F v), compLe_def, fst_neg, fst_neg, snd_neg, snd_neg] at hc₂
  have hc₂' : compLe (markovSub (F v) (F x₀)) (G₂ (v - x₀)) :=
    ⟨by linarith [hc₂.2], by linarith [hc₂.1]⟩
  exact (compLe_iff_markovSub_compLe_zero _ _).mp (compLe_trans hc₁ hc₂')

/-- Discrepancy witness for `\ominus_{gH}` vs. Minkowski `\ominus` on `x ↦ [x^2, 3x^2]` at
`x₀ = 1, v = 2`: with `markovSub`, `markovSub (G₁(2 - 1)) (G₂(2 - 1)) = [-6, -2]` satisfies
`compLe _ 0`. -/
theorem erratum_remark_convex_markovSub_monotone :
    let C : NonemptyInterval ℝ := ⟨(1, 3), by norm_num⟩
    let G : ℝ → ℝ → NonemptyInterval ℝ := fun x₀ d ↦ (2 * x₀ * d) • C
    markovSub (G 1 (2 - 1)) (G 2 (2 - 1)) = ⟨(-6, -2), by norm_num⟩ ∧
      compLe (markovSub (G 1 (2 - 1)) (G 2 (2 - 1))) 0 := by
  intro C G
  have h1 : G 1 (2 - 1) = ⟨(2, 6), by norm_num⟩ := by
    dsimp [G]; rw [smul_of_nonneg (by norm_num)]; ext <;> norm_num [C]
  have h2 : G 2 (2 - 1) = ⟨(4, 12), by norm_num⟩ := by
    dsimp [G]; rw [smul_of_nonneg (by norm_num)]; ext <;> norm_num [C]
  have hm : markovSub (G 1 (2 - 1)) (G 2 (2 - 1)) = ⟨(-6, -2), by norm_num⟩ := by
    rw [h1, h2]; ext <;> norm_num
  exact ⟨hm, hm ▸ ⟨by norm_num, by norm_num⟩⟩

end Papers.arxiv_2210_02852
