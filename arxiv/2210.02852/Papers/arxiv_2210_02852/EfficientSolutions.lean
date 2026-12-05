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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of Efficient Solutions via Hadamard Derivatives (`arXiv:2210.02852`)

This module formalizes Section 4 ("Characterization of Efficient Solutions") of
Ram Surat Chauhan, Debdas Ghosh, and Qamrul Hasan Ansari, *Generalized Hukuhara Hadamard Derivative
of Interval-valued Functions and Its Applications to Interval Optimization* (`arXiv:2210.02852v1`).

## Main declarations

* Convex difference-quotient inequality and sufficient optimality conditions:
  `HasGHHadamardDerivOnSubspace.hasGHDirDerivAt`,
  `compLe_markovSub_of_isConvexIVFOn_hasGHDirDerivAt`,
  `isEfficientOn_of_convex_not_compStrictLe_zero`,
  `isEfficientOn_of_hasGHHadamardDerivAt_not_compStrictLe_zero_on`,
  `isEfficientOn_of_hasGHHadamardDerivAt_not_compStrictLe_zero`,
  `benchmark_sufficient_efficient`.
* Explicit convex non-subspace and converse-failure witnesses:
  `remark_ne1_efficient_with_strict_dom_deriv`, `erratum_remark_in_endpoint_order`,
  `remark_in_convex_subset_not_subspace`.
* Necessary optimality conditions, counterexamples, and sharp repairs:
  `snd_nonneg_of_isLocalEfficientOn_convex_hasGHDirDerivAt`,
  `erratum_thm_eeth42`, `eq_zero_and_not_compStrictLe_of_isLocalEfficientOn_subspace_deg`,
  `erratum_thm_eeth42r_nonconvex_domain`, `not_compLt_zero_of_isLocalEfficientOn_convex`,
  `not_betterStrictDom_zero_of_isEfficientOn_convex`,
  `not_compLt_zero_of_isLocalEfficientOn_subspace`.
* Zero-inclusion characterization on linear subspaces:
  `zero_mem_ghHadamardDeriv_of_isLocalEfficientOn_subspace`,
  `zero_mem_ghHadamardDeriv_of_isEfficientOn_subspace`,
  `erratum_thm_eeth42ddd_converse`, `IsLinearIVFOn.forall_not_compStrictLe_zero_iff`,
  `isEfficientOn_subspace_of_convex_zero_interior_or_eq_zero`.

## Source correspondence

* `main.tex` (`arXiv:2210.02852v1`), Section 4:
  * `\label{tgd}`, `\label{k}` (lines 813–848) ->
    `compLe_markovSub_of_isConvexIVFOn_hasGHDirDerivAt`,
    `isEfficientOn_of_convex_not_compStrictLe_zero`,
    `isEfficientOn_of_hasGHHadamardDerivAt_not_compStrictLe_zero_on`,
    `isEfficientOn_of_hasGHHadamardDerivAt_not_compStrictLe_zero`,
    `benchmark_sufficient_efficient`
  * `\label{ne1}` (lines 850–862) -> `remark_ne1_efficient_with_strict_dom_deriv`
  * `\label{eeth42}`, `\label{algn1}` (lines 866–878) -> `erratum_thm_eeth42`,
    `eq_zero_and_not_compStrictLe_of_isLocalEfficientOn_subspace_deg`
  * `\label{in}` (lines 881–884) -> `erratum_remark_in_endpoint_order`,
    `remark_in_convex_subset_not_subspace`
  * `\label{eeth42r}`, `\label{r}` (lines 887–901) -> `erratum_thm_eeth42r_nonconvex_domain`,
    `snd_nonneg_of_isLocalEfficientOn_convex_hasGHDirDerivAt`,
    `not_compLt_zero_of_isLocalEfficientOn_convex`,
    `not_betterStrictDom_zero_of_isEfficientOn_convex`,
    `not_compLt_zero_of_isLocalEfficientOn_subspace`
  * `\label{eeth42ddd}` (lines 903–913) ->
    `zero_mem_ghHadamardDeriv_of_isLocalEfficientOn_subspace`,
    `zero_mem_ghHadamardDeriv_of_isEfficientOn_subspace`,
    `erratum_thm_eeth42ddd_converse`, `IsLinearIVFOn.forall_not_compStrictLe_zero_iff`,
    `isEfficientOn_subspace_of_convex_zero_interior_or_eq_zero`

## Formalization Notes

* `\label{eeth42}` (lines 866–878): for a general nondegenerate interval-valued function on a
  linear subspace `S`, efficiency at `x₀` does not exclude `compStrictLe (G (v - x₀)) 0` when the
  upper derivative endpoint vanishes while the lower endpoint is negative (`erratum_thm_eeth42`,
  on `S = ⊤ ≤ ℝ` with `F x = [x^2 - x, 2x^2 + 1]` at `x₀ = 0`). The literal conclusion holds when
  `G` is degenerate on `S` (`eq_zero_and_not_compStrictLe_of_isLocalEfficientOn_subspace_deg`), and
  in general repairs to `¬ compLt (G (v - x₀)) 0` (`not_compLt_zero_of_isLocalEfficientOn_subspace`)
  and `(0 : ℝ) ∈ G v` (`zero_mem_ghHadamardDeriv_of_isLocalEfficientOn_subspace`).
* `\label{in}` (lines 881–884): the endpoint inequality `x^2 - 4x + 4 ≤ x^2 + 5` holds if and only
  if `-1/4 ≤ x`, failing on `[-1, -1/4) ⊆ [-1, 7]` (`erratum_remark_in_endpoint_order`). On the
  maximal valid convex domain `[-1/4, 7]`, all claims of the example hold verbatim
  (`remark_in_convex_subset_not_subspace`).
* `\label{eeth42r}` (lines 887–901): the step `x₀ + λ(h - x₀) ∈ S` for small `λ > 0` requires
  convexity (or radial feasibility) of `S`; on the disconnected domain `S = {0, 2} ⊆ ℝ` with
  `F x = [x^2 - x, x^2 - x]` at `x₀ = 0`, `0` is globally efficient on `S` yet
  `compLt (G (2 - 0)) 0` holds (`erratum_thm_eeth42r_nonconvex_domain`). Under `Convex ℝ S`, the
  conclusion holds even for local efficient points (`not_compLt_zero_of_isLocalEfficientOn_convex`).
* `\label{eeth42ddd}` (lines 903–913): the forward implication (`0 ∈ G v` for all `v ∈ S`) holds
  unconditionally (`zero_mem_ghHadamardDeriv_of_isEfficientOn_subspace`), whereas the literal
  converse under convexity fails when `0` lies only on the boundary of `G w`
  (`erratum_thm_eeth42ddd_converse`). Replacing closed membership by `G w = 0` or strict interior
  membership `(G w).fst < 0 ∧ 0 < (G w).snd` yields the sharp sufficient converse
  (`isEfficientOn_subspace_of_convex_zero_interior_or_eq_zero`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2210_02852

open NonemptyInterval
open scoped IntervalCalculus

/-! ### Private algebraic, convexity, and quadratic derivative helpers -/

private lemma markovSub_convex_comb {a b : NonemptyInterval ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : markovSub (t • a + (1 - t) • b) b = t • markovSub a b := by
  have hb : t • b + (1 - t) • b = b := by
    rw [← add_smul_of_mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)), add_sub_cancel, one_smul]
  have h1 : markovSub (t • a + (1 - t) • b) (t • b + (1 - t) • b) = t • markovSub a b :=
    (add_markovSub_add (t • a) (t • b) ((1 - t) • b)).trans (smul_markovSub t a b).symm
  rwa [hb] at h1

private lemma convex_comb_eq_add_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ y : E) (t : ℝ) : t • y + (1 - t) • x₀ = x₀ + t • (y - x₀) := by
  rw [smul_sub, sub_smul, one_smul]
  abel

private lemma inv_smul_unordered_mul {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    t⁻¹ • unordered (t * a) (t * b) = unordered a b := by
  have hinv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
  rw [smul_of_nonneg hinv]
  ext
  · change t⁻¹ * min (t * a) (t * b) = min a b
    rw [mul_min_of_nonneg _ _ hinv, inv_mul_cancel_left₀ ht.ne', inv_mul_cancel_left₀ ht.ne']
  · change t⁻¹ * max (t * a) (t * b) = max a b
    rw [mul_max_of_nonneg _ _ hinv, inv_mul_cancel_left₀ ht.ne', inv_mul_cancel_left₀ ht.ne']

private lemma markovSub_unordered_pure (a b c : ℝ) :
    markovSub (unordered a b) (pure c) = unordered (a - c) (b - c) := by
  ext
  · change min (min a b - c) (max a b - c) = min (a - c) (b - c)
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h, min_eq_left (sub_le_sub_right h c)]
    · rw [min_eq_right h, max_eq_left h, min_eq_right (sub_le_sub_right h c),
        min_eq_left (sub_le_sub_right h c)]
  · change max (min a b - c) (max a b - c) = max (a - c) (b - c)
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h, max_eq_right (sub_le_sub_right h c)]
    · rw [min_eq_right h, max_eq_left h, max_eq_left (sub_le_sub_right h c),
        max_eq_right (sub_le_sub_right h c)]

private lemma convexOn_quad (a b c : ℝ) (ha : 0 ≤ a) {S : Set ℝ} (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun x : ℝ ↦ a * x ^ 2 + b * x + c) := by
  refine ⟨hS, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have hv_eq : v = 1 - u := by linarith
  subst hv_eq
  have hdiff :
      u * (a * x ^ 2 + b * x + c) + (1 - u) * (a * y ^ 2 + b * y + c) -
        (a * (u * x + (1 - u) * y) ^ 2 + b * (u * x + (1 - u) * y) + c) =
        a * (u * (1 - u) * (x - y) ^ 2) := by ring
  have hnonneg : 0 ≤ a * (u * (1 - u) * (x - y) ^ 2) :=
    mul_nonneg ha (mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x - y)))
  linarith

private lemma prod_nhdsGT_le_nhds (v : ℝ) : 𝓝[>] (0 : ℝ) ×ˢ 𝓝 v ≤ 𝓝 (0, v) := by
  rw [nhds_prod_eq]
  exact Filter.prod_mono nhdsWithin_le_nhds le_rfl

private lemma eventually_fst_pos (v : ℝ) : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 v, 0 < p.1 :=
  Filter.tendsto_fst.eventually self_mem_nhdsWithin

private lemma tendsto_add_mul_nhds (x₀ v : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ x₀ + p.1 * p.2) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 x₀) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ x₀ + p.1 * p.2) :=
    continuous_const.add (_root_.continuous_fst.mul _root_.continuous_snd)
  have ht0 : Tendsto (fun p : ℝ × ℝ ↦ x₀ + p.1 * p.2) (𝓝 (0, v)) (𝓝 x₀) := by
    simpa using hcont.tendsto (0, v)
  exact ht0.mono_left (prod_nhdsGT_le_nhds v)

private lemma hasGHHadamardDerivAt_of_quad_markovSub {F : ℝ → NonemptyInterval ℝ}
    (a₁ b₁ a₂ b₂ x₀ : ℝ) (hd : 2 * a₁ * x₀ + b₁ ≤ 2 * a₂ * x₀ + b₂)
    (hsub : ∀ᶠ x in 𝓝 x₀,
      markovSub (F x) (F x₀) =
        unordered ((a₁ * x ^ 2 + b₁ * x) - (a₁ * x₀ ^ 2 + b₁ * x₀))
          ((a₂ * x ^ 2 + b₂ * x) - (a₂ * x₀ ^ 2 + b₂ * x₀))) :
    HasGHHadamardDerivAt F
      (fun v : ℝ ↦ v • ⟨(2 * a₁ * x₀ + b₁, 2 * a₂ * x₀ + b₂), hd⟩) x₀ := by
  let C : NonemptyInterval ℝ := ⟨(2 * a₁ * x₀ + b₁, 2 * a₂ * x₀ + b₂), hd⟩
  rw [hasGHHadamardDerivAt_def]
  refine ⟨isLinearIVF_linearMap_smul LinearMap.id C, fun v ↦ ?_⟩
  rw [hasGHHadamardLimAt_def]
  let g : ℝ × ℝ → NonemptyInterval ℝ := fun p ↦
    unordered (p.2 * (2 * a₁ * x₀ + b₁) + a₁ * p.1 * p.2 ^ 2)
      (p.2 * (2 * a₂ * x₀ + b₂) + a₂ * p.1 * p.2 ^ 2)
  have hg_cont : Continuous g :=
    continuous_unordered.comp
      (((_root_.continuous_snd.mul continuous_const).add
        ((continuous_const.mul _root_.continuous_fst).mul (_root_.continuous_snd.pow 2))).prodMk
        ((_root_.continuous_snd.mul continuous_const).add
          ((continuous_const.mul _root_.continuous_fst).mul (_root_.continuous_snd.pow 2))))
  have hg0 : g (0, v) = v • C := by
    simp only [g, zero_mul, mul_zero, add_zero, smul_def, C]
  have hgtend : Tendsto g (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 (v • C)) := by
    rw [← hg0]
    exact (hg_cont.tendsto (0, v)).mono_left (prod_nhdsGT_le_nhds v)
  have hev := (tendsto_add_mul_nhds x₀ v).eventually hsub
  refine hgtend.congr' ?_
  filter_upwards [eventually_fst_pos v, hev] with p hp hpsub
  simp only [smul_eq_mul]
  rw [hpsub]
  have h1 : (a₁ * (x₀ + p.1 * p.2) ^ 2 + b₁ * (x₀ + p.1 * p.2)) -
      (a₁ * x₀ ^ 2 + b₁ * x₀) =
      p.1 * (p.2 * (2 * a₁ * x₀ + b₁) + a₁ * p.1 * p.2 ^ 2) := by ring
  have h2 : (a₂ * (x₀ + p.1 * p.2) ^ 2 + b₂ * (x₀ + p.1 * p.2)) -
      (a₂ * x₀ ^ 2 + b₂ * x₀) =
      p.1 * (p.2 * (2 * a₂ * x₀ + b₂) + a₂ * p.1 * p.2 ^ 2) := by ring
  rw [h1, h2, inv_smul_unordered_mul hp]

private lemma hasGHHadamardDerivAt_quad {F : ℝ → NonemptyInterval ℝ}
    (a₁ b₁ c₁ a₂ b₂ c₂ x₀ : ℝ) (hd : 2 * a₁ * x₀ + b₁ ≤ 2 * a₂ * x₀ + b₂)
    (hF : ∀ᶠ x in 𝓝 x₀,
      (F x).fst = a₁ * x ^ 2 + b₁ * x + c₁ ∧ (F x).snd = a₂ * x ^ 2 + b₂ * x + c₂) :
    HasGHHadamardDerivAt F
      (fun v : ℝ ↦ v • ⟨(2 * a₁ * x₀ + b₁, 2 * a₂ * x₀ + b₂), hd⟩) x₀ := by
  have hx₀ := hF.self_of_nhds
  refine hasGHHadamardDerivAt_of_quad_markovSub a₁ b₁ a₂ b₂ x₀ hd ?_
  filter_upwards [hF] with x hx
  rw [markovSub_def, hx.1, hx.2, hx₀.1, hx₀.2]
  congr 1 <;> ring

/-! ### Subspace directional derivatives and convex difference-quotient monotonicity -/

section NormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restricting a `gH`-Hadamard derivative along a linear subspace `S` to radial perturbations in a
direction `v ∈ S` yields the one-sided `gH`-directional derivative `G v`. -/
theorem HasGHHadamardDerivOnSubspace.hasGHDirDerivAt {F G : E → NonemptyInterval ℝ}
    {S : Submodule ℝ E} {x₀ v : E} (h : HasGHHadamardDerivOnSubspace F G S x₀) (hv : v ∈ S) :
    HasGHDirDerivAt F (G v) x₀ v := by
  rw [hasGHDirDerivAt_def]
  have hlim := ((hasGHHadamardDerivOnSubspace_def F G S x₀).mp h).2 v hv
  have hv_tendsto : Tendsto (fun _ : ℝ ↦ v) (𝓝[>] 0) (𝓝[S] v) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall fun _ ↦ hv⟩
  exact hlim.comp (tendsto_id.prodMk hv_tendsto)

/-- For a convex interval-valued function `F` on `S` and points `x₀, y ∈ S`, any `gH`-directional
derivative `L` of `F` at `x₀` in direction `y - x₀` is componentwise dominated by
`markovSub (F y) (F x₀)`. -/
theorem compLe_markovSub_of_isConvexIVFOn_hasGHDirDerivAt {F : E → NonemptyInterval ℝ} {S : Set E}
    {L : NonemptyInterval ℝ} {x₀ y : E} (hconv : IsConvexIVFOn F S) (hx₀ : x₀ ∈ S) (hy : y ∈ S)
    (hderiv : HasGHDirDerivAt F L x₀ (y - x₀)) :
    compLe L (markovSub (F y) (F x₀)) := by
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  refine compLe_of_tendsto ((hasGHDirDerivAt_def F L x₀ (y - x₀)).mp hderiv) tendsto_const_nhds ?_
  filter_upwards [hIoo] with t ht
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hFconv := ((isConvexIVFOn_def F S).mp hconv).2 hy hx₀ ht0 ht1 (add_sub_cancel t 1)
  rw [convex_comb_eq_add_smul_sub] at hFconv
  have hsub := markovSub_compLe_markovSub_right (F x₀) hFconv
  rw [markovSub_convex_comb ht0 ht.2.le] at hsub
  have hsmul := compLe_smul_of_nonneg (inv_nonneg.mpr ht0) hsub
  rwa [← mul_smul_real, inv_mul_cancel₀ ht.1.ne', one_smul] at hsmul

/-! ### Sufficient conditions for efficient solutions -/

/-- Sufficient optimality condition for convex interval optimization problems: if `F` is convex on
`S`, `x₀ ∈ S`, and in every feasible chord direction `v - x₀` (`v ∈ S`) the `gH`-Hadamard
directional limit `L` satisfies `¬ compStrictLe L 0`, then `x₀` is a global efficient point of `F`
on `S`. -/
theorem isEfficientOn_of_convex_not_compStrictLe_zero {F : E → NonemptyInterval ℝ} {S : Set E}
    {x₀ : E} (hconv : IsConvexIVFOn F S) (hx₀ : x₀ ∈ S)
    (hdom : ∀ v ∈ S, ∃ L, HasGHHadamardLimAt F L x₀ (v - x₀) ∧ ¬ compStrictLe L 0) :
    IsEfficientOn F S x₀ := by
  rw [isEfficientOn_iff]
  refine ⟨hx₀, fun y hy hstrict ↦ ?_⟩
  obtain ⟨L, hL, hnL⟩ := hdom y hy
  have hle := compLe_markovSub_of_isConvexIVFOn_hasGHDirDerivAt hconv hx₀ hy hL.hasGHDirDerivAt
  have hm := (compStrictLe_iff_markovSub_compStrictLe_zero (F y) (F x₀)).mp hstrict
  exact hnL (compStrictLe_of_compLe_of_compStrictLe hle hm)

/-- Sufficient optimality condition under `HasGHHadamardDerivAt` requiring non-strict-dominance of
zero along chord directions `v - x₀` for `v ∈ S`. -/
theorem isEfficientOn_of_hasGHHadamardDerivAt_not_compStrictLe_zero_on
    {F G : E → NonemptyInterval ℝ} {S : Set E} {x₀ : E} (hconv : IsConvexIVFOn F S) (hx₀ : x₀ ∈ S)
    (hderiv : HasGHHadamardDerivAt F G x₀)
    (hdom : ∀ v ∈ S, ¬ compStrictLe (G (v - x₀)) 0) :
    IsEfficientOn F S x₀ :=
  isEfficientOn_of_convex_not_compStrictLe_zero hconv hx₀ fun v hv ↦
    ⟨G (v - x₀), ((hasGHHadamardDerivAt_def F G x₀).mp hderiv).2 (v - x₀), hdom v hv⟩

/-- Sufficient optimality condition for convex interval-valued functions with a `gH`-Hadamard
derivative `G` at `x₀ ∈ S` satisfying `¬ compStrictLe (G (v - x₀)) 0` for all `v : E`. -/
theorem isEfficientOn_of_hasGHHadamardDerivAt_not_compStrictLe_zero
    {F G : E → NonemptyInterval ℝ} {S : Set E} {x₀ : E} (hconv : IsConvexIVFOn F S) (hx₀ : x₀ ∈ S)
    (hderiv : HasGHHadamardDerivAt F G x₀)
    (hdom : ∀ v : E, ¬ compStrictLe (G (v - x₀)) 0) :
    IsEfficientOn F S x₀ :=
  isEfficientOn_of_hasGHHadamardDerivAt_not_compStrictLe_zero_on hconv hx₀ hderiv fun v _ ↦ hdom v

end NormedSpace

/-- Non-degenerate benchmark witness on `S = [-2, 2] ⊆ ℝ` jointly satisfying all hypotheses of
`isEfficientOn_of_hasGHHadamardDerivAt_not_compStrictLe_zero` with a non-zero non-degenerate
interval derivative `G v = v • [-1, 1]` and certifying global efficiency at `0`. -/
theorem benchmark_sufficient_efficient :
    ∃ (F G : ℝ → NonemptyInterval ℝ),
      IsConvexIVFOn F (Icc (-2 : ℝ) 2) ∧
      (0 : ℝ) ∈ Icc (-2 : ℝ) 2 ∧
      HasGHHadamardDerivAt F G 0 ∧
      (G 1).fst < (G 1).snd ∧
      (∀ v : ℝ, ¬ compStrictLe (G (v - 0)) 0) ∧
      IsEfficientOn F (Icc (-2 : ℝ) 2) 0 := by
  let F : ℝ → NonemptyInterval ℝ := fun x ↦
    ⟨(x ^ 2 - x - 1, 2 * x ^ 2 + x + 3), by nlinarith⟩
  let C : NonemptyInterval ℝ := ⟨(-1, 1), by norm_num⟩
  let G : ℝ → NonemptyInterval ℝ := fun v ↦ v • C
  have hconv : IsConvexIVFOn F (Icc (-2 : ℝ) 2) := by
    rw [isConvexIVFOn_iff_endpoints]
    refine ⟨?_, ?_⟩
    · simpa [F, sub_eq_add_neg] using convexOn_quad 1 (-1) (-1) (by norm_num) (convex_Icc (-2) 2)
    · simpa [F] using convexOn_quad 2 1 3 (by norm_num) (convex_Icc (-2) 2)
  have h0S : (0 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
  have hderiv : HasGHHadamardDerivAt F G 0 := by
    have hd : 2 * (1 : ℝ) * 0 + (-1) ≤ 2 * 2 * 0 + 1 := by norm_num
    have hq := hasGHHadamardDerivAt_quad (F := F) 1 (-1) (-1) 2 1 3 0 hd
      (Eventually.of_forall fun x ↦ ⟨by dsimp [F]; ring, by dsimp [F]; ring⟩)
    convert hq using 2 with v
    dsimp [G, C]
    congr 1
    ext <;> norm_num
  have hdom : ∀ v : ℝ, ¬ compStrictLe (G (v - 0)) 0 := by
    intro v
    rw [not_compStrictLe_zero_iff]
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · left
      simp only [G, C, sub_zero, smul_of_nonpos hv.le]
      linarith
    · right
      simp [G]
    · left
      simp only [G, C, sub_zero, smul_of_nonneg hv.le]
      linarith
  refine ⟨F, G, hconv, h0S, hderiv, ?_, hdom,
    isEfficientOn_of_hasGHHadamardDerivAt_not_compStrictLe_zero hconv h0S hderiv hdom⟩
  simp [G, C, one_smul]

/-! ### Failure of the converse of the sufficient condition -/

/-- Explicit convex example on `S = [-1, 2] ⊆ ℝ` with `F(x) = [4x^2 - 4x + 1, 2x^2 + 75]` on `S`
showing that the sufficient optimality condition is not necessary: `0` is globally efficient on `S`,
yet `G v = v • [-4, 0]` satisfies `compStrictLe (G v) 0` for every `v > 0`. -/
theorem remark_ne1_efficient_with_strict_dom_deriv :
    ∃ F : ℝ → NonemptyInterval ℝ,
      (∀ x ∈ Icc (-1 : ℝ) 2, (F x).fst = 4 * x ^ 2 - 4 * x + 1 ∧ (F x).snd = 2 * x ^ 2 + 75) ∧
      IsConvexIVFOn F (Icc (-1 : ℝ) 2) ∧
      HasGHHadamardDerivAt F (fun v : ℝ ↦ v • ⟨(-4, 0), by norm_num⟩) 0 ∧
      IsEfficientOn F (Icc (-1 : ℝ) 2) 0 ∧
      (∀ v : ℝ, 0 < v → compStrictLe (v • ⟨(-4, 0), by norm_num⟩) 0) := by
  let F : ℝ → NonemptyInterval ℝ := fun x ↦
    unordered (4 * x ^ 2 - 4 * x + 1) (2 * x ^ 2 + 75)
  have hle_ball : ∀ x ∈ Ioo (-4 : ℝ) 4, 4 * x ^ 2 - 4 * x + 1 ≤ 2 * x ^ 2 + 75 := by
    rintro x ⟨hx1, hx2⟩
    nlinarith
  have hFS : ∀ x ∈ Icc (-1 : ℝ) 2,
      (F x).fst = 4 * x ^ 2 - 4 * x + 1 ∧ (F x).snd = 2 * x ^ 2 + 75 := by
    rintro x ⟨hx1, hx2⟩
    have hle : 4 * x ^ 2 - 4 * x + 1 ≤ 2 * x ^ 2 + 75 := by nlinarith
    simp [F, unordered_of_le hle]
  refine ⟨F, hFS, ?_, ?_, ?_, ?_⟩
  · rw [isConvexIVFOn_iff_endpoints]
    have hc1 := convexOn_quad 4 (-4) 1 (by norm_num) (convex_Icc (-1) 2)
    have hc2 := convexOn_quad 2 0 75 (by norm_num) (convex_Icc (-1) 2)
    refine ⟨hc1.congr fun x hx ↦ ?_, hc2.congr fun x hx ↦ ?_⟩
    · rw [(hFS x hx).1]
      ring
    · rw [(hFS x hx).2]
      ring
  · have hd : 2 * (4 : ℝ) * 0 + (-4) ≤ 2 * 2 * 0 + 0 := by norm_num
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ),
        (F x).fst = 4 * x ^ 2 + (-4) * x + 1 ∧ (F x).snd = 2 * x ^ 2 + 0 * x + 75 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 4)]
        with x hx
      simp only [F, unordered_of_le (hle_ball x hx)]
      exact ⟨by ring, by ring⟩
    have hq := hasGHHadamardDerivAt_quad (F := F) 4 (-4) 1 2 0 75 0 hd hev
    convert hq using 2 with v
    ext <;> norm_num
  · rw [isEfficientOn_iff]
    refine ⟨by norm_num, fun x hx hstrict ↦ ?_⟩
    rw [compStrictLe_def] at hstrict
    have hsnd := hstrict.2.1
    rw [(hFS x hx).2, (hFS 0 (by norm_num)).2] at hsnd
    have hx0 : x = 0 := by nlinarith
    exact hstrict.2.2 (hx0 ▸ rfl)
  · intro v hv
    rw [compStrictLe_iff_endpoints, smul_of_nonneg hv.le]
    right
    simp only [toProd_zero, Prod.fst_zero, Prod.snd_zero]
    exact ⟨by linarith, by linarith⟩

/-! ### Necessary conditions on convex sets and linear subspaces -/

section NecessaryConditions

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local efficiency along an eventually feasible ray `t ↦ x₀ + t • d` forces the upper endpoint of
any `gH`-directional derivative `L` in direction `d` to be nonnegative. -/
theorem snd_nonneg_of_isLocalEfficientOn_eventually_mem {F : E → NonemptyInterval ℝ} {S : Set E}
    {L : NonemptyInterval ℝ} {x₀ d : E} (heff : IsLocalEfficientOn F S x₀)
    (hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, x₀ + t • d ∈ S) (hderiv : HasGHDirDerivAt F L x₀ d) :
    0 ≤ L.snd := by
  obtain ⟨_, U, hU, hno⟩ := (isLocalEfficientOn_def F S x₀).mp heff
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hcont : Continuous (fun t : ℝ ↦ x₀ + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htU : ∀ᶠ t : ℝ in 𝓝[>] 0, x₀ + t • d ∈ U := by
    have ht0 : Tendsto (fun t : ℝ ↦ x₀ + t • d) (𝓝 0) (𝓝 x₀) := by
      simpa using hcont.tendsto 0
    exact (ht0.mono_left nhdsWithin_le_nhds).eventually hU
  have hsnd_lim := (tendsto_iff_endpoints.mp ((hasGHDirDerivAt_def F L x₀ d).mp hderiv)).2
  refine ge_of_tendsto hsnd_lim ?_
  filter_upwards [self_mem_nhdsWithin, hmem, htU] with t ht hS hUt
  have hnstrict : ¬ compStrictLe (markovSub (F (x₀ + t • d)) (F x₀)) 0 := fun hm ↦
    hno (x₀ + t • d) ⟨hS, hUt⟩
      ((compStrictLe_iff_markovSub_compStrictLe_zero _ _).mpr hm)
  have hsnd_nonneg : 0 ≤ (markovSub (F (x₀ + t • d)) (F x₀)).snd := by
    by_contra hlt
    push Not at hlt
    exact hnstrict ((compStrictLe_zero_iff _).mpr (.inl hlt))
  rw [smul_of_nonneg (inv_nonneg.mpr ht.le)]
  exact mul_nonneg (inv_nonneg.mpr ht.le) hsnd_nonneg

/-- On a convex set `S`, local efficiency at `x₀` implies `0 ≤ L.snd` for every `gH`-directional
derivative `L` in direction `v - x₀` (`v ∈ S`). -/
theorem snd_nonneg_of_isLocalEfficientOn_convex_hasGHDirDerivAt {F : E → NonemptyInterval ℝ}
    {S : Set E} {L : NonemptyInterval ℝ} {x₀ v : E} (hS : Convex ℝ S)
    (heff : IsLocalEfficientOn F S x₀) (hv : v ∈ S) (hderiv : HasGHDirDerivAt F L x₀ (v - x₀)) :
    0 ≤ L.snd := by
  have hx₀ : x₀ ∈ S := ((isLocalEfficientOn_def F S x₀).mp heff).1
  refine snd_nonneg_of_isLocalEfficientOn_eventually_mem heff ?_ hderiv
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [← convex_comb_eq_add_smul_sub]
  exact hS hv hx₀ ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)

/-- Sharp repair of the subspace necessary condition under a degenerate derivative: if `S` is a
linear subspace of `E`, `x₀` is a local efficient point on `S`, `F` has `gH`-Hadamard derivative
`G` along `S` at `x₀`, and `G` is degenerate on `S`, then `G (v - x₀) = 0` and
`¬ compStrictLe (G (v - x₀)) 0` for all `v ∈ S`. -/
theorem eq_zero_and_not_compStrictLe_of_isLocalEfficientOn_subspace_deg
    {F G : E → NonemptyInterval ℝ} {S : Submodule ℝ E} {x₀ : E}
    (heff : IsLocalEfficientOn F S x₀) (hderiv : HasGHHadamardDerivOnSubspace F G S x₀)
    (hdeg : IsDegenerateIVFOn G S) {v : E} (hv : v ∈ S) :
    G (v - x₀) = 0 ∧ ¬ compStrictLe (G (v - x₀)) 0 := by
  have hx₀ : x₀ ∈ S := ((isLocalEfficientOn_def F S x₀).mp heff).1
  have hw : v - x₀ ∈ S := S.sub_mem hv hx₀
  have hpos : 0 ≤ (G (v - x₀)).snd :=
    snd_nonneg_of_isLocalEfficientOn_eventually_mem heff
      (Eventually.of_forall fun t ↦ S.add_mem hx₀ (S.smul_mem t hw))
      (hderiv.hasGHDirDerivAt hw)
  have hneg_mem : -(v - x₀) ∈ S := S.neg_mem hw
  have hneg : 0 ≤ (G (-(v - x₀))).snd :=
    snd_nonneg_of_isLocalEfficientOn_eventually_mem heff
      (Eventually.of_forall fun t ↦ S.add_mem hx₀ (S.smul_mem t hneg_mem))
      (hderiv.hasGHDirDerivAt hneg_mem)
  have hGlin := ((hasGHHadamardDerivOnSubspace_def F G S x₀).mp hderiv).1
  rw [hGlin.map_neg hw, snd_neg] at hneg
  have heq_end : (G (v - x₀)).fst = (G (v - x₀)).snd :=
    (isDegenerateIVFOn_iff G S).mp hdeg (v - x₀) hw
  have hzero : G (v - x₀) = 0 := by
    ext <;> simp <;> linarith
  exact ⟨hzero, hzero ▸ compStrictLe_irrefl 0⟩

end NecessaryConditions

/-- Counterexample to the literal subspace necessary condition `¬ compStrictLe (G (v - x₀)) 0` for
general nondegenerate interval-valued functions: on `S = ⊤ ≤ ℝ`, the convex function
`F(x) = [x^2 - x, 2x^2 + 1]` is globally efficient at `0` with `gH`-Hadamard derivative
`G(v) = v • [-1, 0]`, yet `1 ∈ S` satisfies `compStrictLe (G (1 - 0)) 0`. -/
theorem erratum_thm_eeth42 :
    ∃ (F G : ℝ → NonemptyInterval ℝ),
      IsConvexIVFOn F (⊤ : Submodule ℝ ℝ) ∧
      IsEfficientOn F (⊤ : Submodule ℝ ℝ) 0 ∧
      HasGHHadamardDerivAt F G 0 ∧
      HasGHHadamardDerivOnSubspace F G ⊤ 0 ∧
      ∃ v ∈ (⊤ : Submodule ℝ ℝ), compStrictLe (G (v - 0)) 0 := by
  let F : ℝ → NonemptyInterval ℝ := fun x ↦ ⟨(x ^ 2 - x, 2 * x ^ 2 + 1), by nlinarith⟩
  let G : ℝ → NonemptyInterval ℝ := fun v ↦ v • ⟨(-1, 0), by norm_num⟩
  have hconv : IsConvexIVFOn F (⊤ : Submodule ℝ ℝ) := by
    rw [isConvexIVFOn_iff_endpoints]
    refine ⟨?_, ?_⟩
    · simpa [F, sub_eq_add_neg] using convexOn_quad 1 (-1) 0 (by norm_num) convex_univ
    · simpa [F] using convexOn_quad 2 0 1 (by norm_num) convex_univ
  have heff : IsEfficientOn F (⊤ : Submodule ℝ ℝ) 0 := by
    rw [isEfficientOn_iff]
    refine ⟨Submodule.zero_mem ⊤, fun x _ hstrict ↦ ?_⟩
    rw [compStrictLe_def] at hstrict
    have hsnd : 2 * x ^ 2 + 1 ≤ 2 * (0 : ℝ) ^ 2 + 1 := hstrict.2.1
    have hx0 : x = 0 := by nlinarith
    exact hstrict.2.2 (hx0 ▸ rfl)
  have hderiv : HasGHHadamardDerivAt F G 0 := by
    have hd : 2 * (1 : ℝ) * 0 + (-1) ≤ 2 * 2 * 0 + 0 := by norm_num
    have hq := hasGHHadamardDerivAt_quad (F := F) 1 (-1) 0 2 0 1 0 hd
      (Eventually.of_forall fun x ↦ ⟨by dsimp [F]; ring, by dsimp [F]; ring⟩)
    convert hq using 2 with v
    dsimp [G]
    congr 1
    ext <;> norm_num
  refine ⟨F, G, hconv, heff, hderiv, hderiv.hasGHHadamardDerivOnSubspace ⊤, 1, trivial, ?_⟩
  rw [compStrictLe_iff_endpoints]
  right
  simp [G, one_smul]

/-! ### Convex subset versus linear subspace example -/

/-- Endpoint order check for `x^2 - 4x + 4` and `x^2 + 5`: the inequality
`x^2 - 4x + 4 ≤ x^2 + 5` is equivalent to `-1/4 ≤ x` and therefore fails at `x = -1 ∈ [-1, 7]`. -/
theorem erratum_remark_in_endpoint_order :
    (∃ x ∈ Icc (-1 : ℝ) 7, ¬ (x ^ 2 - 4 * x + 4 ≤ x ^ 2 + 5)) ∧
      ∀ x : ℝ, x ^ 2 - 4 * x + 4 ≤ x ^ 2 + 5 ↔ (-1 / 4 : ℝ) ≤ x := by
  refine ⟨⟨-1, by norm_num, by norm_num⟩, fun x ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- On the maximal valid convex interval `S = [-1/4, 7] ⊆ ℝ` where `x^2 - 4x + 4 ≤ x^2 + 5`, the
interval-valued function `F(x) = [x^2 - 4x + 4, x^2 + 5]` is convex, has `gH`-Hadamard derivative
`v ↦ (2v) • [x₀ - 2, x₀]` at every `x₀ ∈ S`, and is globally efficient at `0`, while
`compStrictLe ((2v) • [-2, 0]) 0` holds for every `v > 0`. -/
theorem remark_in_convex_subset_not_subspace :
    ∃ F : ℝ → NonemptyInterval ℝ,
      (∀ x ∈ Icc (-1 / 4 : ℝ) 7, (F x).fst = x ^ 2 - 4 * x + 4 ∧ (F x).snd = x ^ 2 + 5) ∧
      IsConvexIVFOn F (Icc (-1 / 4 : ℝ) 7) ∧
      (∀ x₀ ∈ Icc (-1 / 4 : ℝ) 7,
        HasGHHadamardDerivAt F (fun v : ℝ ↦ (2 * v) • ⟨(x₀ - 2, x₀), by linarith⟩) x₀) ∧
      IsEfficientOn F (Icc (-1 / 4 : ℝ) 7) 0 ∧
      (∀ v : ℝ, 0 < v → compStrictLe ((2 * v) • ⟨(-2, 0), by norm_num⟩) 0) := by
  let F : ℝ → NonemptyInterval ℝ := fun x ↦ unordered (x ^ 2 - 4 * x + 4) (x ^ 2 + 5)
  have hFS : ∀ x ∈ Icc (-1 / 4 : ℝ) 7,
      (F x).fst = x ^ 2 - 4 * x + 4 ∧ (F x).snd = x ^ 2 + 5 := by
    rintro x ⟨hx1, _⟩
    have hle : x ^ 2 - 4 * x + 4 ≤ x ^ 2 + 5 := by linarith
    simp [F, unordered_of_le hle]
  refine ⟨F, hFS, ?_, ?_, ?_, ?_⟩
  · rw [isConvexIVFOn_iff_endpoints]
    have hc1 := convexOn_quad 1 (-4) 4 (by norm_num) (convex_Icc (-1 / 4) 7)
    have hc2 := convexOn_quad 1 0 5 (by norm_num) (convex_Icc (-1 / 4) 7)
    refine ⟨hc1.congr fun x hx ↦ ?_, hc2.congr fun x hx ↦ ?_⟩
    · rw [(hFS x hx).1]
      ring
    · rw [(hFS x hx).2]
      ring
  · intro x₀ hx₀
    have hd : 2 * (1 : ℝ) * x₀ + (-4) ≤ 2 * 1 * x₀ + 0 := by linarith
    have hsub : ∀ᶠ x in 𝓝 x₀,
        markovSub (F x) (F x₀) =
          unordered ((1 * x ^ 2 + (-4) * x) - (1 * x₀ ^ 2 + (-4) * x₀))
            ((1 * x ^ 2 + 0 * x) - (1 * x₀ ^ 2 + 0 * x₀)) := by
      rcases hx₀.1.eq_or_lt with rfl | hgt
      · refine Eventually.of_forall fun x ↦ ?_
        have hpure : F (-1 / 4) = pure (81 / 16) := by
          ext <;> simp [F] <;> norm_num
        rw [hpure, markovSub_unordered_pure]
        congr 1 <;> ring
      · filter_upwards [Ioi_mem_nhds hgt] with x hx
        have hle_x : x ^ 2 - 4 * x + 4 ≤ x ^ 2 + 5 := by linarith [mem_Ioi.mp hx]
        have hle_x0 : x₀ ^ 2 - 4 * x₀ + 4 ≤ x₀ ^ 2 + 5 := by linarith
        simp only [F, unordered_of_le hle_x, unordered_of_le hle_x0, markovSub_def]
        congr 1 <;> ring
    have hq := hasGHHadamardDerivAt_of_quad_markovSub (F := F) 1 (-4) 1 0 x₀ hd hsub
    convert hq using 2 with v
    rw [mul_comm 2 v, mul_smul_real, smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ext
    · change 2 * (x₀ - 2) = 2 * 1 * x₀ + -4
      ring
    · change 2 * x₀ = 2 * 1 * x₀ + 0
      ring
  · rw [isEfficientOn_iff]
    refine ⟨by norm_num, fun x hx hstrict ↦ ?_⟩
    rw [compStrictLe_def] at hstrict
    have hsnd := hstrict.2.1
    rw [(hFS x hx).2, (hFS 0 (by norm_num)).2] at hsnd
    have hx0 : x = 0 := by nlinarith
    exact hstrict.2.2 (hx0 ▸ rfl)
  · intro v hv
    have h2v : 0 < 2 * v := by linarith
    rw [compStrictLe_iff_endpoints, smul_of_nonneg h2v.le]
    right
    simp only [toProd_zero, Prod.fst_zero, Prod.snd_zero]
    exact ⟨by linarith, by linarith⟩

/-! ### Absence of better-strictly-dominating descent directions -/

/-- Counterexample showing that convexity (or radial feasibility) of `S` cannot be omitted when
ruling out `compLt (G (v - x₀)) 0`: on the two-point domain `S = {0, 2} ⊆ ℝ` with
`F(x) = pure (x^2 - x)`, `0` is globally efficient on `S` and `F` has `gH`-Hadamard derivative
`G(v) = pure (-v)` at `0`, yet `2 ∈ S` satisfies both `compLt (G (2 - 0)) 0` and
`BetterStrictDom (G (2 - 0)) 0`. -/
theorem erratum_thm_eeth42r_nonconvex_domain :
    ∃ (S : Set ℝ) (F G : ℝ → NonemptyInterval ℝ),
      S.Nonempty ∧
      IsEfficientOn F S 0 ∧
      HasGHHadamardDerivAt F G 0 ∧
      ∃ v ∈ S, compLt (G (v - 0)) 0 ∧ BetterStrictDom (G (v - 0)) 0 := by
  let S : Set ℝ := {0, 2}
  let F : ℝ → NonemptyInterval ℝ := fun x ↦ pure (x ^ 2 - x)
  let G : ℝ → NonemptyInterval ℝ := fun v ↦ pure (-v)
  have heff : IsEfficientOn F S 0 := by
    rw [isEfficientOn_iff]
    refine ⟨by simp [S], fun x hx ↦ ?_⟩
    rcases hx with rfl | rfl
    · exact compStrictLe_irrefl _
    · simp only [F, compStrictLe_pure_iff]
      norm_num
  have hderiv : HasGHHadamardDerivAt F G 0 := by
    have hd : 2 * (1 : ℝ) * 0 + (-1) ≤ 2 * 1 * 0 + (-1) := by norm_num
    have hq := hasGHHadamardDerivAt_quad (F := F) 1 (-1) 0 1 (-1) 0 0 hd
      (Eventually.of_forall fun x ↦ ⟨by change x ^ 2 - x = _; ring,
        by change x ^ 2 - x = _; ring⟩)
    convert hq using 2 with v
    ext <;> simp [G]
  refine ⟨S, F, G, ⟨0, by simp [S]⟩, heff, hderiv, 2, by simp [S], ?_⟩
  have hlt : compLt (G (2 - 0)) 0 := by
    rw [compLt_zero_iff]
    simp [G]
  exact ⟨hlt, (betterStrictDom_iff_compLt _ _).mpr hlt⟩

section BetterStrictDomNecessary

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Repaired necessary optimality condition under better strict dominance: if `S` is convex, `x₀`
is a local efficient point of `F` on `S`, `v ∈ S`, and `F` has `gH`-directional derivative `L` at
`x₀` in direction `v - x₀`, then neither `compLt L 0` nor `BetterStrictDom L 0` holds. -/
theorem not_compLt_zero_of_isLocalEfficientOn_convex {F : E → NonemptyInterval ℝ} {S : Set E}
    {L : NonemptyInterval ℝ} {x₀ v : E} (hS : Convex ℝ S) (heff : IsLocalEfficientOn F S x₀)
    (hv : v ∈ S) (hderiv : HasGHDirDerivAt F L x₀ (v - x₀)) :
    ¬ compLt L 0 ∧ ¬ BetterStrictDom L 0 := by
  have hsnd := snd_nonneg_of_isLocalEfficientOn_convex_hasGHDirDerivAt hS heff hv hderiv
  have hnlt : ¬ compLt L 0 := by
    rw [compLt_zero_iff]
    linarith
  exact ⟨hnlt, fun hb ↦ hnlt ((betterStrictDom_iff_compLt L 0).mp hb)⟩

/-- If `S` is convex, `x₀` is a global efficient point of `F` on `S`, and `F` has `gH`-Hadamard
derivative `G` at `x₀`, then there is no `v ∈ S` with `compLt (G (v - x₀)) 0` or
`BetterStrictDom (G (v - x₀)) 0`. -/
theorem not_betterStrictDom_zero_of_isEfficientOn_convex {F G : E → NonemptyInterval ℝ} {S : Set E}
    {x₀ : E} (hS : Convex ℝ S) (heff : IsEfficientOn F S x₀) (hderiv : HasGHHadamardDerivAt F G x₀)
    {v : E} (hv : v ∈ S) :
    ¬ compLt (G (v - x₀)) 0 ∧ ¬ BetterStrictDom (G (v - x₀)) 0 :=
  not_compLt_zero_of_isLocalEfficientOn_convex hS heff.isLocalEfficientOn hv
    (((hasGHHadamardDerivAt_def F G x₀).mp hderiv).2 (v - x₀)).hasGHDirDerivAt

/-- Subspace specialization of the repaired better-strict-dominance necessary condition for local
efficient points under `HasGHHadamardDerivOnSubspace`. -/
theorem not_compLt_zero_of_isLocalEfficientOn_subspace {F G : E → NonemptyInterval ℝ}
    {S : Submodule ℝ E} {x₀ : E} (heff : IsLocalEfficientOn F S x₀)
    (hderiv : HasGHHadamardDerivOnSubspace F G S x₀) {v : E} (hv : v ∈ S) :
    ¬ compLt (G (v - x₀)) 0 ∧ ¬ BetterStrictDom (G (v - x₀)) 0 := by
  have hx₀ : x₀ ∈ S := ((isLocalEfficientOn_def F S x₀).mp heff).1
  exact not_compLt_zero_of_isLocalEfficientOn_convex S.convex heff hv
    (hderiv.hasGHDirDerivAt (S.sub_mem hv hx₀))

end BetterStrictDomNecessary

/-! ### Zero-inclusion characterization on linear subspaces -/

section ZeroInclusion

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unconditional forward direction of the subspace zero-inclusion characterization: if `S` is a
linear subspace of `E`, `x₀` is a local efficient point of `F` on `S`, and `F` has `gH`-Hadamard
derivative `G` along `S` at `x₀`, then `0 ∈ G v` for every `v ∈ S`. -/
theorem zero_mem_ghHadamardDeriv_of_isLocalEfficientOn_subspace {F G : E → NonemptyInterval ℝ}
    {S : Submodule ℝ E} {x₀ : E} (heff : IsLocalEfficientOn F S x₀)
    (hderiv : HasGHHadamardDerivOnSubspace F G S x₀) {v : E} (hv : v ∈ S) :
    (0 : ℝ) ∈ G v := by
  have hx₀ : x₀ ∈ S := ((isLocalEfficientOn_def F S x₀).mp heff).1
  have hpos : 0 ≤ (G v).snd :=
    snd_nonneg_of_isLocalEfficientOn_eventually_mem heff
      (Eventually.of_forall fun t ↦ S.add_mem hx₀ (S.smul_mem t hv))
      (hderiv.hasGHDirDerivAt hv)
  have hneg_mem : -v ∈ S := S.neg_mem hv
  have hneg : 0 ≤ (G (-v)).snd :=
    snd_nonneg_of_isLocalEfficientOn_eventually_mem heff
      (Eventually.of_forall fun t ↦ S.add_mem hx₀ (S.smul_mem t hneg_mem))
      (hderiv.hasGHDirDerivAt hneg_mem)
  have hGlin := ((hasGHHadamardDerivOnSubspace_def F G S x₀).mp hderiv).1
  rw [hGlin.map_neg hv, snd_neg] at hneg
  exact ⟨by linarith, hpos⟩

/-- Global-efficiency specialization of the subspace zero-inclusion necessary condition: if `x₀` is
an efficient point of `F` on a linear subspace `S` and `F` has `gH`-Hadamard derivative `G` along
`S` at `x₀`, then `0 ∈ G v` for every `v ∈ S`. -/
theorem zero_mem_ghHadamardDeriv_of_isEfficientOn_subspace {F G : E → NonemptyInterval ℝ}
    {S : Submodule ℝ E} {x₀ : E} (heff : IsEfficientOn F S x₀)
    (hderiv : HasGHHadamardDerivOnSubspace F G S x₀) {v : E} (hv : v ∈ S) :
    (0 : ℝ) ∈ G v :=
  zero_mem_ghHadamardDeriv_of_isLocalEfficientOn_subspace heff.isLocalEfficientOn hderiv hv

/-- For a linear interval-valued function `G` on a subspace `S`, universal non-strict-dominance of
zero (`∀ w ∈ S, ¬ compStrictLe (G w) 0`) is equivalent to requiring that for every `w ∈ S`, either
`G w = 0` or `0` lies strictly in the open interior `((G w).fst, (G w).snd)`. -/
theorem IsLinearIVFOn.forall_not_compStrictLe_zero_iff {G : E → NonemptyInterval ℝ}
    {S : Submodule ℝ E} (hG : IsLinearIVFOn G S) :
    (∀ w ∈ S, ¬ compStrictLe (G w) 0) ↔
      ∀ w ∈ S, G w = 0 ∨ ((G w).fst < 0 ∧ 0 < (G w).snd) := by
  constructor
  · intro h0 w hw
    rcases hG.eq_zero_or_incomparable_of_not_compStrictLe_zero h0 hw with heq | hinc
    · exact .inl heq
    · right
      rw [intervalsIncomparable_iff_endpoints] at hinc
      simp only [toProd_zero, Prod.fst_zero, Prod.snd_zero] at hinc
      rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith [(G w).fst_le_snd]
      · exact ⟨h1, h2⟩
  · intro h w hw
    rcases h w hw with heq | ⟨_, hsnd⟩
    · exact heq ▸ compStrictLe_irrefl 0
    · exact (not_compStrictLe_zero_iff (G w)).mpr (.inl hsnd)

/-- Sharp repaired converse of the subspace zero-inclusion characterization: if `F` is convex on a
linear subspace `S`, `x₀ ∈ S`, `F` has `gH`-Hadamard derivative `G` along `S` at `x₀`, and for
every `w ∈ S` either `G w = 0` or `0` lies in the open interior `((G w).fst, (G w).snd)`, then
`x₀` is a global efficient point of `F` on `S`. -/
theorem isEfficientOn_subspace_of_convex_zero_interior_or_eq_zero {F G : E → NonemptyInterval ℝ}
    {S : Submodule ℝ E} {x₀ : E} (hconv : IsConvexIVFOn F S) (hx₀ : x₀ ∈ S)
    (hderiv : HasGHHadamardDerivOnSubspace F G S x₀)
    (hzero : ∀ w ∈ S, G w = 0 ∨ ((G w).fst < 0 ∧ 0 < (G w).snd)) :
    IsEfficientOn F S x₀ := by
  have hGlin := ((hasGHHadamardDerivOnSubspace_def F G S x₀).mp hderiv).1
  have hnstrict := (hGlin.forall_not_compStrictLe_zero_iff.mpr hzero)
  rw [isEfficientOn_iff]
  refine ⟨hx₀, fun y hy hstrict ↦ ?_⟩
  have hw : y - x₀ ∈ S := S.sub_mem hy hx₀
  have hle := compLe_markovSub_of_isConvexIVFOn_hasGHDirDerivAt hconv hx₀ hy
    (hderiv.hasGHDirDerivAt hw)
  have hm := (compStrictLe_iff_markovSub_compStrictLe_zero (F y) (F x₀)).mp hstrict
  exact hnstrict (y - x₀) hw (compStrictLe_of_compLe_of_compStrictLe hle hm)

end ZeroInclusion

private lemma convexOn_max_zero_sq : ConvexOn ℝ univ (fun z : ℝ ↦ max z 0 ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  let a := max x 0
  let b := max y 0
  have ha0 : 0 ≤ a := le_max_right x 0
  have hb0 : 0 ≤ b := le_max_right y 0
  have hm : max (u * x + v * y) 0 ≤ u * a + v * b :=
    max_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) hu)
        (mul_le_mul_of_nonneg_left (le_max_left y 0) hv))
      (add_nonneg (mul_nonneg hu ha0) (mul_nonneg hv hb0))
  have hpow : max (u * x + v * y) 0 ^ 2 ≤ (u * a + v * b) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hm 2
  have hv_eq : v = 1 - u := by linarith
  have hquad : (u * a + v * b) ^ 2 ≤ u * a ^ 2 + v * b ^ 2 := by
    rw [hv_eq]
    have hdiff : u * a ^ 2 + (1 - u) * b ^ 2 - (u * a + (1 - u) * b) ^ 2 =
        u * (1 - u) * (a - b) ^ 2 := by ring
    have hnn : 0 ≤ u * (1 - u) * (a - b) ^ 2 :=
      mul_nonneg (mul_nonneg hu (by linarith)) (sq_nonneg (a - b))
    linarith
  exact hpow.trans hquad

private def converseCounterUpper (x : ℝ) : ℝ :=
  2 * max (-x) 0 ^ 2 + 2 * max (x - 1) 0 ^ 2 + 1

private lemma converseCounter_le (x : ℝ) : x ^ 2 - x ≤ converseCounterUpper x := by
  dsimp [converseCounterUpper]
  rcases le_total x 0 with hx0 | hx0
  · have hm : max (-x) 0 = -x := max_eq_left (by linarith)
    have h2 : 0 ≤ max (x - 1) 0 ^ 2 := sq_nonneg _
    rw [hm]
    nlinarith
  · rcases le_total x 1 with hx1 | hx1
    · have h1 : 0 ≤ max (-x) 0 ^ 2 := sq_nonneg _
      have h2 : 0 ≤ max (x - 1) 0 ^ 2 := sq_nonneg _
      nlinarith
    · have hm : max (x - 1) 0 = x - 1 := max_eq_left (by linarith)
      have h1 : 0 ≤ max (-x) 0 ^ 2 := sq_nonneg _
      rw [hm]
      nlinarith

/-- Counterexample to the literal converse of the subspace zero-inclusion theorem: on `E = ℝ` and
`S = ⊤`, the convex interval-valued function
`F(x) = [x^2 - x, 2 max(-x, 0)^2 + 2 max(x - 1, 0)^2 + 1]` has `gH`-Hadamard derivative
`G(v) = v • [-1, 0]` at `0`, satisfying `0 ∈ G v` for all `v ∈ ℝ`, yet `F(1/2) = [-1/4, 1]`
strictly dominates `F(0) = [0, 1]`, so `0` is not efficient on `S`. -/
theorem erratum_thm_eeth42ddd_converse :
    ∃ (F G : ℝ → NonemptyInterval ℝ),
      IsConvexIVFOn F univ ∧
      IsConvexIVFOn F (⊤ : Submodule ℝ ℝ) ∧
      HasGHHadamardDerivAt F G 0 ∧
      HasGHHadamardDerivOnSubspace F G ⊤ 0 ∧
      (∀ v : ℝ, (0 : ℝ) ∈ G v) ∧
      compStrictLe (F (1 / 2)) (F 0) ∧
      ¬ IsEfficientOn F (⊤ : Submodule ℝ ℝ) 0 := by
  let F : ℝ → NonemptyInterval ℝ := fun x ↦
    ⟨(x ^ 2 - x, converseCounterUpper x), converseCounter_le x⟩
  let C : NonemptyInterval ℝ := ⟨(-1, 0), by norm_num⟩
  let G : ℝ → NonemptyInterval ℝ := fun v ↦ v • C
  have hconv_univ : IsConvexIVFOn F univ := by
    rw [isConvexIVFOn_iff_endpoints]
    refine ⟨?_, ?_⟩
    · simpa [F, sub_eq_add_neg] using convexOn_quad 1 (-1) 0 (by norm_num) convex_univ
    · refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
      simp only [F, converseCounterUpper, smul_eq_mul]
      have hc1 := convexOn_max_zero_sq.2 (mem_univ (-x)) (mem_univ (-y)) hu hv huv
      have hc2 := convexOn_max_zero_sq.2 (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
      simp only [smul_eq_mul] at hc1 hc2
      have eq1 : -(u * x + v * y) = u * -x + v * -y := by ring
      have eq2 : u * x + v * y - 1 = u * (x - 1) + v * (y - 1) := by linarith
      rw [← eq1] at hc1
      rw [← eq2] at hc2
      linarith
  have hconv_top : IsConvexIVFOn F (⊤ : Submodule ℝ ℝ) := hconv_univ
  have hderiv : HasGHHadamardDerivAt F G 0 := by
    rw [hasGHHadamardDerivAt_def]
    refine ⟨isLinearIVF_linearMap_smul LinearMap.id C, fun v ↦ ?_⟩
    rw [hasGHHadamardLimAt_def]
    let g : ℝ × ℝ → NonemptyInterval ℝ := fun p ↦
      unordered (p.1 * p.2 ^ 2 - p.2) (2 * p.1 * max (-p.2) 0 ^ 2)
    have hg_cont : Continuous g :=
      continuous_unordered.comp
        (((_root_.continuous_fst.mul (_root_.continuous_snd.pow 2)).sub
          _root_.continuous_snd).prodMk
          ((continuous_const.mul _root_.continuous_fst).mul
            ((_root_.continuous_snd.neg.max continuous_const).pow 2)))
    have hg0 : g (0, v) = G v := by
      simp only [g, G, C, smul_def, zero_mul, zero_sub, mul_zero]
      congr 1
      ring
    have hgtend : Tendsto g (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 (G v)) := by
      rw [← hg0]
      exact (hg_cont.tendsto (0, v)).mono_left (prod_nhdsGT_le_nhds v)
    have hlt1 : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 v, 0 + p.1 * p.2 < 1 :=
      (tendsto_add_mul_nhds 0 v).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    refine hgtend.congr' ?_
    filter_upwards [eventually_fst_pos v, hlt1] with p hp0 hp1
    simp only [F, converseCounterUpper, zero_add, smul_eq_mul, markovSub_def]
    have h0a : max (-(0 : ℝ)) 0 = 0 := by norm_num
    have h0b : max ((0 : ℝ) - 1) 0 = 0 := by norm_num
    have hm1 : max (p.1 * p.2 - 1) 0 = 0 := max_eq_right (by linarith)
    have hm2 : max (-(p.1 * p.2)) 0 = p.1 * max (-p.2) 0 := by
      calc
        max (-(p.1 * p.2)) 0 = max (p.1 * -p.2) (p.1 * 0) := by ring_nf
        _ = p.1 * max (-p.2) 0 := (mul_max_of_nonneg (-p.2) 0 hp0.le).symm
    have h1 : (p.1 * p.2) ^ 2 - p.1 * p.2 - ((0 : ℝ) ^ 2 - 0) =
        p.1 * (p.1 * p.2 ^ 2 - p.2) := by ring
    have h2 : (2 * max (-(p.1 * p.2)) 0 ^ 2 + 2 * max (p.1 * p.2 - 1) 0 ^ 2 + 1) -
        (2 * max (-(0 : ℝ)) 0 ^ 2 + 2 * max ((0 : ℝ) - 1) 0 ^ 2 + 1) =
        p.1 * (2 * p.1 * max (-p.2) 0 ^ 2) := by
      rw [h0a, h0b, hm1, hm2]
      ring
    change g p = p.1⁻¹ • unordered ((p.1 * p.2) ^ 2 - p.1 * p.2 - ((0 : ℝ) ^ 2 - 0))
      ((2 * max (-(p.1 * p.2)) 0 ^ 2 + 2 * max (p.1 * p.2 - 1) 0 ^ 2 + 1) -
        (2 * max (-(0 : ℝ)) 0 ^ 2 + 2 * max ((0 : ℝ) - 1) 0 ^ 2 + 1))
    rw [h1, h2, inv_smul_unordered_mul hp0]
  have hzero : ∀ v : ℝ, (0 : ℝ) ∈ G v := by
    intro v
    rcases le_total 0 v with hv | hv
    · simp only [G, C, smul_of_nonneg hv]
      exact ⟨by linarith, by linarith⟩
    · simp only [G, C, smul_of_nonpos hv]
      exact ⟨by linarith, by linarith⟩
  have hdom : compStrictLe (F (1 / 2)) (F 0) := by
    rw [compStrictLe_iff_endpoints]
    right
    have hm1 : max (-(1 / 2 : ℝ)) 0 = 0 := max_eq_right (by norm_num)
    have hm2 : max ((1 / 2 : ℝ) - 1) 0 = 0 := max_eq_right (by norm_num)
    have hm3 : max (-(0 : ℝ)) 0 = 0 := by norm_num
    have hm4 : max ((0 : ℝ) - 1) 0 = 0 := by norm_num
    simp only [F, converseCounterUpper, hm1, hm2, hm3, hm4]
    norm_num
  refine ⟨F, G, hconv_univ, hconv_top, hderiv, hderiv.hasGHHadamardDerivOnSubspace ⊤, hzero, hdom,
    fun heff ↦ ((isEfficientOn_iff F (⊤ : Submodule ℝ ℝ) 0).mp heff).2 (1 / 2) trivial hdom⟩

end Papers.arxiv_2210_02852
