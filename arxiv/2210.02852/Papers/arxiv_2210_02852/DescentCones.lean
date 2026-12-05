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

import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Descent Directions, Feasible Cones, and Active-Constraint Cones (`arXiv:2210.02852`)

This module formalizes the first half of Section 5 ("Fritz John and Karush-Kuhn-Tucker Optimality
Conditions", lines 917–1005) of Ram Surat Chauhan, Debdas Ghosh, and Qamrul
Hasan Ansari, *Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its
Applications to Interval Optimization* (`arXiv:2210.02852v1`), under standard Lean axioms.

## Main declarations

* Strict descent along `compLt`-negative directional derivatives:
  `erratum_lemma_K1`, `exists_compLt_of_hasGHDirDerivAt_compLt_zero`,
  `exists_compLt_of_hasGHHadamardLimAt_compLt_zero`.
* Disjointness of strict descent and feasible-direction cones at local efficient points:
  `erratum_lemma_lk4`, `strictDescentCone_inter_feasibleDirCone_eq_empty`,
  `IsEfficientOn.strictDescentCone_inter_feasibleDirCone_eq_empty`.
* Active-constraint cone containment and constrained primal optimality condition:
  `erratum_lemma_prop1`, `erratum_thm_theorem13`,
  `activeSetZeroMem_eq_activeSetEq_of_compLt`, `activeConstraintCone_subset_feasibleDirCone`,
  `strictDescentCone_inter_activeConstraintCone_eq_empty`,
  `strictDescentCone_inter_activeSetEqCone_eq_empty`.

## Source correspondence

* `main.tex` (`arXiv:2210.02852v1`), Section 5:
  * `\label{K1}` (lines 920–936) -> `erratum_lemma_K1`,
    `exists_compLt_of_hasGHDirDerivAt_compLt_zero`,
    `exists_compLt_of_hasGHHadamardLimAt_compLt_zero`
  * `\label{dK2}` & `\label{dK3}` (lines 938–947) -> `descentCone`, `strictDescentCone`,
    `feasibleDirCone` (defined in `Defs.lean`)
  * `\label{lk4}` (lines 949–961) -> `erratum_lemma_lk4`,
    `strictDescentCone_inter_feasibleDirCone_eq_empty`
  * `\label{prop1}` (lines 964–974) -> `erratum_lemma_prop1`,
    `activeConstraintCone_subset_feasibleDirCone`
  * `\label{theorem13}`, `\label{const_IOP}` (lines 980–1001) -> `erratum_thm_theorem13`,
    `strictDescentCone_inter_activeConstraintCone_eq_empty`,
    `strictDescentCone_inter_activeSetEqCone_eq_empty`

## Formalization Notes

* Lemma 5 (`\label{K1}`, lines 920–936) and Lemma 6 (`\label{lk4}`, lines 949–961): because
  `{a | compStrictLe a 0}` is not open at boundary intervals such as `[-1, 0]`,
  `compStrictLe (DF v) 0` does not imply `compStrictLe (F (x₀ + t • v)) (F x₀)` for small `t > 0`
  (`erratum_lemma_K1`, `erratum_lemma_lk4`). Replacing `compStrictLe` on the directional
  derivative by strict dominance `compLt` repairs both results.
* Lemma 7 (`\label{prop1}`, lines 964–974) and Theorem 11 (`\label{theorem13}`, lines 980–1001):
  defining the active set by exact interval equality `G i x₀ = 0` (`activeSetEq`) misses feasible
  constraints with `G i x₀ = [-1, 0]` (`erratum_lemma_prop1`, `erratum_thm_theorem13`). Using
  `activeSetZeroMem G x₀ = {i | 0 ∈ G i x₀}` and `d ≠ 0` repairs both results.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2210_02852

open NonemptyInterval
open scoped IntervalCalculus

private lemma isLinearIVF_pure_linearMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ₗ[ℝ] ℝ) : IsLinearIVF (fun v : E ↦ NonemptyInterval.pure (φ v)) := by
  have heq : (fun v : E ↦ NonemptyInterval.pure (φ v)) =
      (fun v : E ↦ φ v • NonemptyInterval.pure 1) :=
    funext fun v ↦ by rw [NonemptyInterval.smul_pure, mul_one]
  rw [heq]
  exact isLinearIVF_linearMap_smul φ (NonemptyInterval.pure 1)


/-! ### Descent directions and feasible-direction cones -/

private lemma quadraticCounterexampleIVF_hasGHHadamardDerivAt :
    let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
      fun x ↦ ⟨((x 0) ^ 2 - x 0, 2 * (x 0) ^ 2 + 1), by nlinarith [sq_nonneg (x 0)]⟩
    let DF : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
      fun d ↦ (d 0) • ⟨(-1, 0), by norm_num⟩
    HasGHHadamardDerivAt F DF 0 := by
  intro F DF
  rw [hasGHHadamardDerivAt_def]
  refine ⟨isLinearIVF_linearMap_smul (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
    ⟨(-1, 0), by norm_num⟩, fun v ↦ ?_⟩
  rw [hasGHHadamardLimAt_def]
  have hproj : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
    (EuclideanSpace.proj 0).continuous.comp _root_.continuous_snd
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      unordered (p.1 * (p.2 0) ^ 2 - p.2 0) (2 * p.1 * (p.2 0) ^ 2)) :=
    NonemptyInterval.continuous_unordered.comp
      (((_root_.continuous_fst.mul (hproj.pow 2)).sub hproj).prodMk
        ((continuous_const.mul _root_.continuous_fst).mul (hproj.pow 2)))
  have hlim : Tendsto
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        unordered (p.1 * (p.2 0) ^ 2 - p.2 0) (2 * p.1 * (p.2 0) ^ 2))
      (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 (DF v)) := by
    have ht : Tendsto
        (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          unordered (p.1 * (p.2 0) ^ 2 - p.2 0) (2 * p.1 * (p.2 0) ^ 2))
        (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 (unordered ((0 : ℝ) * (v 0) ^ 2 - v 0) (2 * 0 * (v 0) ^ 2))) :=
      (hcont.tendsto (0, v)).mono_left
        (by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl)
    have heq : unordered ((0 : ℝ) * (v 0) ^ 2 - v 0) (2 * 0 * (v 0) ^ 2) = DF v := by
      simp [DF, smul_def]
    rwa [heq] at ht
  refine hlim.congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
  have ht : 0 < p.1 := hp.1
  have htne : p.1 ≠ 0 := ht.ne'
  simp only [F, zero_add, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, markovSub_def, smul_def,
    fst_unordered, snd_unordered]
  rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr ht.le),
    mul_max_of_nonneg _ _ (inv_nonneg.mpr ht.le)]
  have h1 : p.1⁻¹ * ((p.1 * p.2 0) ^ 2 - p.1 * p.2 0 - (0 ^ 2 - 0)) =
      p.1 * (p.2 0) ^ 2 - p.2 0 := by field_simp [htne]; ring
  have h2 : p.1⁻¹ * (2 * (p.1 * p.2 0) ^ 2 + 1 - (2 * 0 ^ 2 + 1)) =
      2 * p.1 * (p.2 0) ^ 2 := by field_simp [htne]; ring
  rw [h1, h2]
  ext <;> simp [unordered_def]

/-- Counterexample showing that `compStrictLe (DF v) 0` is insufficient for local `compStrictLe`
descent: for `F(x) = [x₀² - x₀, 2x₀² + 1]` on `EuclideanSpace ℝ (Fin 1)` at `0` in direction
`v = e₀`, `DF v = [-1, 0]` satisfies `compStrictLe (DF v) 0`, yet `¬ compStrictLe (F (0 + t • v))
(F 0)` for every `t > 0`. -/
theorem erratum_lemma_K1 :
    ∃ (F DF : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ) (v : EuclideanSpace ℝ (Fin 1)),
      HasGHHadamardDerivAt F DF 0 ∧ compStrictLe (DF v) 0 ∧
        ∀ t : ℝ, 0 < t → ¬ compStrictLe (F (0 + t • v)) (F 0) := by
  refine ⟨fun x ↦ ⟨((x 0) ^ 2 - x 0, 2 * (x 0) ^ 2 + 1), by nlinarith [sq_nonneg (x 0)]⟩,
    fun d ↦ (d 0) • ⟨(-1, 0), by norm_num⟩, EuclideanSpace.single 0 1,
    quadraticCounterexampleIVF_hasGHHadamardDerivAt, ?_, ?_⟩
  · rw [compStrictLe_iff_endpoints]
    right
    simp [EuclideanSpace.single, one_smul]
  · intro t ht hlt
    have hsnd : 2 * (t * 1) ^ 2 + 1 ≤ 2 * (0 : ℝ) ^ 2 + 1 := by
      simpa [EuclideanSpace.single] using hlt.2.1
    nlinarith [sq_pos_of_pos ht]

/-- If `F` has one-sided `gH`-directional derivative `L` at `x₀` in direction `v` with
`compLt L 0`, then `compLt (F (x₀ + t • v)) (F x₀)` holds for all sufficiently small `t > 0`. -/
theorem exists_compLt_of_hasGHDirDerivAt_compLt_zero
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → NonemptyInterval ℝ} {L : NonemptyInterval ℝ} {x₀ v : E}
    (hF : HasGHDirDerivAt F L x₀ v) (hL : compLt L 0) :
    ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, compLt (F (x₀ + t • v)) (F x₀) := by
  rw [hasGHDirDerivAt_def] at hF
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, compLt (t⁻¹ • markovSub (F (x₀ + t • v)) (F x₀)) 0 :=
    hF.eventually (isOpen_compLt_zero.mem_nhds hL)
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hev
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hsmul := compLt_smul_zero_of_pos ht.1 (hsub ht)
  rw [← mul_smul_real, mul_inv_cancel₀ ht.1.ne', one_smul] at hsmul
  exact (compLt_iff_markovSub_compLt_zero _ _).mpr hsmul

/-- If `F` has `gH`-Hadamard directional limit `L` at `x₀` in direction `v` with `compLt L 0`,
then `compLt (F (x₀ + t • v)) (F x₀)` holds for all sufficiently small `t > 0`. -/
theorem exists_compLt_of_hasGHHadamardLimAt_compLt_zero
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → NonemptyInterval ℝ} {L : NonemptyInterval ℝ} {x₀ v : E}
    (hF : HasGHHadamardLimAt F L x₀ v) (hL : compLt L 0) :
    ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, compLt (F (x₀ + t • v)) (F x₀) :=
  exists_compLt_of_hasGHDirDerivAt_compLt_zero hF.hasGHDirDerivAt hL

/-- Counterexample showing that the `compStrictLe`-based descent cone can meet the cone of
feasible directions at a global efficient point: for `F(x) = [x₀² - x₀, 2x₀² + 1]` on
`EuclideanSpace ℝ (Fin 1)`, `0` is globally efficient on `univ`, yet `e₀ ∈ descentCone DF ∩
feasibleDirCone univ 0`. -/
theorem erratum_lemma_lk4 :
    ∃ (F DF : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ),
      HasGHHadamardDerivAt F DF 0 ∧ IsEfficientOn F univ 0 ∧
        (descentCone DF ∩ feasibleDirCone univ 0).Nonempty := by
  refine ⟨fun x ↦ ⟨((x 0) ^ 2 - x 0, 2 * (x 0) ^ 2 + 1), by nlinarith [sq_nonneg (x 0)]⟩,
    fun d ↦ (d 0) • ⟨(-1, 0), by norm_num⟩,
    quadraticCounterexampleIVF_hasGHHadamardDerivAt, ?_, ?_⟩
  · rw [isEfficientOn_def]
    refine ⟨trivial, fun x _ hlt ↦ ?_⟩
    rcases eq_or_ne (x 0) 0 with hx0 | hx0
    · apply hlt.2.2; ext <;> simp [hx0]
    · have hsnd := hlt.2.1
      simp only [PiLp.zero_apply] at hsnd
      linarith [sq_pos_of_ne_zero hx0]
  · refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
    · rw [mem_descentCone_iff, compStrictLe_iff_endpoints]
      right; simp [EuclideanSpace.single, one_smul]
    · rw [mem_feasibleDirCone_iff]
      refine ⟨?_, 1, zero_lt_one, fun _ _ ↦ trivial⟩
      intro h0
      have h1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 0 := by rw [h0]; simp
      simp [EuclideanSpace.single] at h1

/-- At any local efficient point `x₀` of `F` on `S`, the `compLt`-based strict descent cone of the
`gH`-Hadamard derivative is disjoint from the cone of feasible directions of `S` at `x₀`. -/
theorem strictDescentCone_inter_feasibleDirCone_eq_empty
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → NonemptyInterval ℝ} {S : Set E} {x₀ : E}
    (hEff : IsLocalEfficientOn F S x₀) (hDeriv : HasGHHadamardDerivAt F G x₀) :
    strictDescentCone G ∩ feasibleDirCone S x₀ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro d ⟨hdDesc, hdFeas⟩
  rw [isLocalEfficientOn_def] at hEff
  obtain ⟨_, U, hU, hNoDom⟩ := hEff
  rw [mem_feasibleDirCone_iff] at hdFeas
  obtain ⟨_, δ₁, hδ₁, hS⟩ := hdFeas
  rw [mem_strictDescentCone_iff] at hdDesc
  rw [hasGHHadamardDerivAt_def] at hDeriv
  obtain ⟨δ₂, hδ₂, hLt⟩ := exists_compLt_of_hasGHHadamardLimAt_compLt_zero (hDeriv.2 d) hdDesc
  have hcont : Continuous (fun t : ℝ ↦ x₀ + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hU0 : {t : ℝ | x₀ + t • d ∈ U} ∈ 𝓝[>] (0 : ℝ) := by
    have ht := hcont.tendsto 0
    rw [_root_.zero_smul, add_zero] at ht
    exact mem_nhdsWithin_of_mem_nhds (ht hU)
  obtain ⟨δ₀, hδ₀, hUsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hU0
  set δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have ht₀ : δ / 2 ∈ Ioo (0 : ℝ) δ₀ := ⟨by linarith, by linarith [min_le_left δ₀ (min δ₁ δ₂)]⟩
  have ht₁ : δ / 2 ∈ Ioo (0 : ℝ) δ₁ :=
    ⟨by linarith, by linarith [min_le_right δ₀ (min δ₁ δ₂), min_le_left δ₁ δ₂]⟩
  have ht₂ : δ / 2 ∈ Ioo (0 : ℝ) δ₂ :=
    ⟨by linarith, by linarith [min_le_right δ₀ (min δ₁ δ₂), min_le_right δ₁ δ₂]⟩
  exact hNoDom (x₀ + (δ / 2) • d) ⟨hS (δ / 2) ht₁, hUsub ht₀⟩ (hLt (δ / 2) ht₂).compStrictLe

/-- At any global efficient point `x₀` of `F` on `S`, `strictDescentCone G` and
`feasibleDirCone S x₀` have empty intersection. -/
theorem IsEfficientOn.strictDescentCone_inter_feasibleDirCone_eq_empty
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → NonemptyInterval ℝ} {S : Set E} {x₀ : E}
    (hEff : IsEfficientOn F S x₀) (hDeriv : HasGHHadamardDerivAt F G x₀) :
    strictDescentCone G ∩ feasibleDirCone S x₀ = ∅ :=
  Papers.arxiv_2210_02852.strictDescentCone_inter_feasibleDirCone_eq_empty
    hEff.isLocalEfficientOn hDeriv

/-! ### Constrained interval optimization and active-set cones -/

private lemma shiftedConstraintIVF_hasGHHadamardDerivAt (x₀ : EuclideanSpace ℝ (Fin 1)) :
    HasGHHadamardDerivAt
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟨(x 0 - 1, x 0), by linarith⟩)
      (fun d : EuclideanSpace ℝ (Fin 1) ↦ NonemptyInterval.pure (d 0)) x₀ := by
  rw [hasGHHadamardDerivAt_def]
  refine ⟨isLinearIVF_pure_linearMap (EuclideanSpace.proj (0 : Fin 1)).toLinearMap, fun v ↦ ?_⟩
  rw [hasGHHadamardLimAt_def]
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ NonemptyInterval.pure (p.2 0)) :=
    NonemptyInterval.continuous_pure.comp
      ((EuclideanSpace.proj 0).continuous.comp _root_.continuous_snd)
  refine ((hcont.tendsto (0, v)).mono_left
    (by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl)).congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, markovSub_def]
  have h1 : x₀ 0 + p.1 * p.2 0 - 1 - (x₀ 0 - 1) = p.1 * p.2 0 := by ring
  have h2 : x₀ 0 + p.1 * p.2 0 - x₀ 0 = p.1 * p.2 0 := by ring
  rw [h1, h2, unordered_self, NonemptyInterval.smul_pure, inv_mul_cancel_left₀ hp.1.ne']

private lemma shiftedConstraintIVF_isGHContinuousAt (x₀ : EuclideanSpace ℝ (Fin 1)) :
    IsGHContinuousAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟨(x 0 - 1, x 0), by linarith⟩) x₀ := by
  rw [isGHContinuousAt_iff_continuousAt]
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - 1) :=
    (EuclideanSpace.proj 0).continuous.sub continuous_const
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj 0).continuous
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (⟨(x 0 - 1, x 0), by linarith⟩ : NonemptyInterval ℝ)) := by
    convert NonemptyInterval.continuous_unordered.comp (h1.prodMk h2) using 1
    ext x <;> [exact (min_eq_left (by linarith)).symm; exact (max_eq_right (by linarith)).symm]
  exact hc.continuousAt

private lemma negCoordObjective_hasGHHadamardDerivAt (x₀ : EuclideanSpace ℝ (Fin 1)) :
    HasGHHadamardDerivAt
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ NonemptyInterval.pure (-(x 0)))
      (fun d : EuclideanSpace ℝ (Fin 1) ↦ NonemptyInterval.pure (-(d 0))) x₀ := by
  rw [hasGHHadamardDerivAt_def]
  refine ⟨isLinearIVF_pure_linearMap (-(EuclideanSpace.proj (0 : Fin 1)).toLinearMap), fun v ↦ ?_⟩
  rw [hasGHHadamardLimAt_def]
  have hcont : Continuous
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ NonemptyInterval.pure (-(p.2 0))) :=
    NonemptyInterval.continuous_pure.comp
      (((EuclideanSpace.proj 0).continuous.comp _root_.continuous_snd).neg)
  refine ((hcont.tendsto (0, v)).mono_left
    (by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl)).congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, markovSub_pure,
    NonemptyInterval.smul_pure]
  congr 1; field_simp [hp.1.ne']; ring

/-- Counterexample to active-constraint cone containment under `activeSetEq`: for `G₀(x) =
[x₀ - 1, x₀]` on `EuclideanSpace ℝ (Fin 1)` at `x₀ = 0`, `0` is feasible with `activeSetEq G 0 =
∅` and `G₀` is `gH`-Hadamard differentiable and `gH`-continuous, yet `d = e₀ ≠ 0` vacuously
satisfies `∀ i ∈ activeSetEq G 0, compLt (DG i d) 0` while `d ∉ feasibleDirCone
(iopFeasibleSet univ G) 0`. -/
theorem erratum_lemma_prop1 :
    ∃ (G DG : Fin 1 → EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ)
      (d : EuclideanSpace ℝ (Fin 1)),
      IsOpen (univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ iopFeasibleSet univ G ∧
      (∀ i, HasGHHadamardDerivAt (G i) (DG i) 0) ∧
      (∀ i, IsGHContinuousAt (G i) 0) ∧
      d ≠ 0 ∧ (∀ i ∈ activeSetEq G 0, compLt (DG i d) 0) ∧
      d ∉ feasibleDirCone (iopFeasibleSet univ G) 0 := by
  refine ⟨fun _ x ↦ ⟨(x 0 - 1, x 0), by linarith⟩, fun _ d ↦ NonemptyInterval.pure (d 0),
    EuclideanSpace.single 0 1, isOpen_univ, ?_, fun _ ↦ shiftedConstraintIVF_hasGHHadamardDerivAt 0,
    fun _ ↦ shiftedConstraintIVF_isGHContinuousAt 0, ?_, ?_, ?_⟩
  · rw [mem_iopFeasibleSet_iff]
    exact ⟨trivial, fun _ ↦ ⟨by simp, by simp⟩⟩
  · intro h0
    have h1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 0 := by rw [h0]; simp
    simp [EuclideanSpace.single] at h1
  · intro i hi
    rw [mem_activeSetEq_iff] at hi
    have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) hi
    simp at hfst
  · rw [mem_feasibleDirCone_iff]
    rintro ⟨_, δ, hδ, hfeas⟩
    have ht : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
    have hmem := (mem_iopFeasibleSet_iff _ _ _).mp (hfeas (δ / 2) ht)
    have hsnd : δ / 2 * 1 ≤ 0 := by simpa [EuclideanSpace.single] using (hmem.2 0).2
    linarith

/-- Counterexample to disjointness of the descent cone and the `activeSetEq`-defined active
constraint cone at an efficient point: for `F(x) = pure (-x₀)` and `G₀(x) = [x₀ - 1, x₀]`, `0` is
globally efficient on `iopFeasibleSet univ G`, yet `e₀ ∈ strictDescentCone DF` and
`∀ i ∈ activeSetEq G 0, compLt (DG i e₀) 0`. -/
theorem erratum_thm_theorem13 :
    ∃ (F DF : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ)
      (G DG : Fin 1 → EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ),
      IsOpen (univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsEfficientOn F (iopFeasibleSet univ G) 0 ∧
      HasGHHadamardDerivAt F DF 0 ∧
      (∀ i, HasGHHadamardDerivAt (G i) (DG i) 0) ∧
      (∀ i, IsGHContinuousAt (G i) 0) ∧
      (strictDescentCone DF ∩ {d | ∀ i ∈ activeSetEq G 0, compLt (DG i d) 0}).Nonempty := by
  refine ⟨fun x ↦ NonemptyInterval.pure (-(x 0)), fun v ↦ NonemptyInterval.pure (-(v 0)),
    fun _ x ↦ ⟨(x 0 - 1, x 0), by linarith⟩, fun _ v ↦ NonemptyInterval.pure (v 0),
    isOpen_univ, ?_, negCoordObjective_hasGHHadamardDerivAt 0,
    fun _ ↦ shiftedConstraintIVF_hasGHHadamardDerivAt 0,
    fun _ ↦ shiftedConstraintIVF_isGHContinuousAt 0, ?_⟩
  · rw [isEfficientOn_def]
    refine ⟨(mem_iopFeasibleSet_iff _ _ _).mpr ⟨trivial, fun _ ↦ ⟨by simp, by simp⟩⟩,
      fun x hx ↦ ?_⟩
    have hx0 : x 0 ≤ 0 := (((mem_iopFeasibleSet_iff _ _ _).mp hx).2 0).2
    rw [compStrictLe_pure_iff]; simp only [PiLp.zero_apply, neg_zero]; linarith
  · refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
    · rw [mem_strictDescentCone_iff, compLt_zero_iff]; simp [EuclideanSpace.single]
    · intro i hi
      rw [mem_activeSetEq_iff] at hi
      have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) hi
      simp at hfst

/-- If every constraint outside `activeSetEq G x₀` satisfies `compLt (G i x₀) 0`, then
`activeSetZeroMem G x₀` coincides with `activeSetEq G x₀`. -/
theorem activeSetZeroMem_eq_activeSetEq_of_compLt {E ι : Type*}
    {G : ι → E → NonemptyInterval ℝ} {x₀ : E}
    (hStrict : ∀ i ∉ activeSetEq G x₀, compLt (G i x₀) 0) :
    activeSetZeroMem G x₀ = activeSetEq G x₀ := by
  ext i
  rw [mem_activeSetZeroMem_iff, mem_activeSetEq_iff]
  constructor
  · intro h0
    by_contra hne
    have hnotin : i ∉ activeSetEq G x₀ := by rwa [mem_activeSetEq_iff]
    linarith [compLt_zero_iff.mp (hStrict i hnotin), h0.2]
  · intro hEq; rw [hEq]; exact ⟨le_rfl, le_rfl⟩

/-- Nonzero directions along which all `activeSetZeroMem`-active constraints have `compLt`-negative
`gH`-Hadamard derivatives belong to the cone of feasible directions of `iopFeasibleSet X G`. -/
theorem activeConstraintCone_subset_feasibleDirCone
    {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {X : Set E} {G DG : ι → E → NonemptyInterval ℝ} {x₀ : E}
    (hX : IsOpen X) (hx₀ : x₀ ∈ iopFeasibleSet X G)
    (hDiff : ∀ i ∈ activeSetZeroMem G x₀, HasGHHadamardDerivAt (G i) (DG i) x₀)
    (hCont : ∀ i ∉ activeSetZeroMem G x₀, IsGHContinuousAt (G i) x₀) :
    {d : E | d ≠ 0 ∧ ∀ i ∈ activeSetZeroMem G x₀, compLt (DG i d) 0} ⊆
      feasibleDirCone (iopFeasibleSet X G) x₀ := by
  rw [mem_iopFeasibleSet_iff] at hx₀
  rintro d ⟨hd0, hdAct⟩
  rw [mem_feasibleDirCone_iff]
  refine ⟨hd0, ?_⟩
  have hline : Continuous (fun t : ℝ ↦ x₀ + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hX_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, x₀ + t • d ∈ X := by
    have ht := hline.tendsto 0
    rw [_root_.zero_smul, add_zero] at ht
    exact mem_nhdsWithin_of_mem_nhds (ht (hX.mem_nhds hx₀.1))
  have hG_ev : ∀ i : ι, ∀ᶠ t : ℝ in 𝓝[>] 0, compLe (G i (x₀ + t • d)) 0 := by
    intro i
    by_cases hi : i ∈ activeSetZeroMem G x₀
    · have hDeriv := (hasGHHadamardDerivAt_def _ _ _).mp (hDiff i hi)
      obtain ⟨δ, hδ, hLt⟩ :=
        exists_compLt_of_hasGHHadamardLimAt_compLt_zero (hDeriv.2 d) (hdAct i hi)
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      exact compLe_trans (hLt t ht).compLe (hx₀.2 i)
    · have hsnd_lt : (G i x₀).snd < 0 := by
        refine lt_of_le_of_ne (hx₀.2 i).2 fun heq ↦ hi ?_
        rw [mem_activeSetZeroMem_iff]
        exact ⟨(G i x₀).fst_le_snd.trans_eq heq, heq.symm.le⟩
      have hcAt : ContinuousAt (G i) x₀ :=
        (isGHContinuousAt_iff_continuousAt (G i) x₀).mp (hCont i hi)
      have ht : Tendsto (fun t : ℝ ↦ G i (x₀ + t • d)) (𝓝 0) (𝓝 (G i x₀)) := by
        have h0 := hline.tendsto 0
        rw [_root_.zero_smul, add_zero] at h0
        exact hcAt.tendsto.comp h0
      have hopen : {t : ℝ | compLt (G i (x₀ + t • d)) 0} ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds
          (ht.eventually (isOpen_compLt_zero.mem_nhds (compLt_zero_iff.mpr hsnd_lt)))
      filter_upwards [hopen] with _ h using h.compLe
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, x₀ + t • d ∈ iopFeasibleSet X G := by
    filter_upwards [hX_ev, Filter.eventually_all.mpr hG_ev] with t htX htG
    exact (mem_iopFeasibleSet_iff _ _ _).mpr ⟨htX, htG⟩
  exact (mem_nhdsGT_iff_exists_Ioo_subset).mp hall

/-- At a local efficient point `x₀` of a constrained IOP on an open set `X`, `strictDescentCone DF`
has empty intersection with `{d | ∀ i ∈ activeSetZeroMem G x₀, compLt (DG i d) 0}`. -/
theorem strictDescentCone_inter_activeConstraintCone_eq_empty
    {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {X : Set E} {F DF : E → NonemptyInterval ℝ} {G DG : ι → E → NonemptyInterval ℝ} {x₀ : E}
    (hX : IsOpen X) (hEff : IsLocalEfficientOn F (iopFeasibleSet X G) x₀)
    (hDF : HasGHHadamardDerivAt F DF x₀)
    (hDiff : ∀ i ∈ activeSetZeroMem G x₀, HasGHHadamardDerivAt (G i) (DG i) x₀)
    (hCont : ∀ i ∉ activeSetZeroMem G x₀, IsGHContinuousAt (G i) x₀) :
    strictDescentCone DF ∩ {d : E | ∀ i ∈ activeSetZeroMem G x₀, compLt (DG i d) 0} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro d ⟨hdF, hdG⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [mem_strictDescentCone_iff, ((hasGHHadamardDerivAt_def _ _ _).mp hDF).1.map_zero] at hdF
    exact compLt_irrefl 0 hdF
  have hx₀ : x₀ ∈ iopFeasibleSet X G := ((isLocalEfficientOn_def _ _ _).mp hEff).1
  have hFeas : d ∈ feasibleDirCone (iopFeasibleSet X G) x₀ :=
    activeConstraintCone_subset_feasibleDirCone hX hx₀ hDiff hCont ⟨hd0, hdG⟩
  exact eq_empty_iff_forall_notMem.mp
    (strictDescentCone_inter_feasibleDirCone_eq_empty hEff hDF) d ⟨hdF, hFeas⟩

/-- Corollary of `strictDescentCone_inter_activeConstraintCone_eq_empty` using `activeSetEq` when
all inactive constraints satisfy `compLt (G i x₀) 0`. -/
theorem strictDescentCone_inter_activeSetEqCone_eq_empty
    {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {X : Set E} {F DF : E → NonemptyInterval ℝ} {G DG : ι → E → NonemptyInterval ℝ} {x₀ : E}
    (hX : IsOpen X) (hEff : IsLocalEfficientOn F (iopFeasibleSet X G) x₀)
    (hStrict : ∀ i ∉ activeSetEq G x₀, compLt (G i x₀) 0)
    (hDF : HasGHHadamardDerivAt F DF x₀)
    (hDiff : ∀ i ∈ activeSetEq G x₀, HasGHHadamardDerivAt (G i) (DG i) x₀)
    (hCont : ∀ i ∉ activeSetEq G x₀, IsGHContinuousAt (G i) x₀) :
    strictDescentCone DF ∩ {d : E | ∀ i ∈ activeSetEq G x₀, compLt (DG i d) 0} = ∅ := by
  have hEq := activeSetZeroMem_eq_activeSetEq_of_compLt hStrict
  rw [← hEq] at hDiff hCont ⊢
  exact strictDescentCone_inter_activeConstraintCone_eq_empty hX hEff hDF hDiff hCont


end Papers.arxiv_2210_02852
