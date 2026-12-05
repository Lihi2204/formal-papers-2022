module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gulcin Dinc Yalcin and Refail Kasimbeyli,
   "On radially epidifferentiable functions and regularity conditions in nonconvex optimization",
   arXiv:2209.02118 (v1, 2022-09-05), https://arxiv.org/abs/2209.02118. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.WeakSubdifferential
public import Papers.arxiv_2209_02118.RadialProperties
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Computing Weak Subgradients via Radial Epiderivatives (`arXiv:2209.02118v1`, Section 5)

Formalization of the main theory and constructive computation theorems in Section 5 of Gulcin
Dinc Yalcin and Refail Kasimbeyli, *On radially
epidifferentiable functions and regularity conditions in nonconvex optimization*
(`arXiv:2209.02118v1`,
`gdy_rk_radial_epiderivatives_05_09_2022.tex`), covering:

1. **Coincidence of weak subdifferentials (, `\eqref{partialsubset}`)**:
   exact equality `weakSubdiff (radialEpideriv f x₀) 0 = weakSubdiff f x₀` (and its inner-product
   counterpart `innerWeakSubdiff`), together with nonemptiness under `IsLowerLipschitzAt` in
   general real seminormed spaces and under `IsRadiallyEpidifferentiableAt` in finite-dimensional
   normed, inner-product, and Euclidean spaces.
2. **Constructive Euclidean ($\ell_2$) computation (,
   `\eqref{weaksubdircomp}`, `\eqref{radialepidercomp}`)**: general face-minimization construction
   `exists_mem_weakSubdiff_smul_of_face_min` on the unit sphere, yielding `(v, c) ∈
   innerWeakSubdiff f x₀` satisfying both `v = (c + (radialEpideriv f x₀ h).toReal - ε) • h` and
   `(radialEpideriv f x₀ h).toReal = ⟪v, h⟫_ℝ - c + ε` for unit directions `‖h‖ = 1` and `ε > 0`.
3. **Constructive $\ell_1$-norm computation (, `\eqref{weaksubdircomp1}`,
   `\eqref{radialepidercomp1}`)**: coordinatewise sign vector `sgnVec`, continuous linear
   functional `l1Dual`, repaired $n$-dimensional computation under `‖h‖ = 1`, nonvanishing
   coordinates `∀ i, h i ≠ 0`, and face minimality (`exists_mem_l1WeakSubdiff_of_face_min`,
   `computing_weak_subgradients_l1_face_min`), and unconditional one-dimensional computation on
   `PiLp 1 (fun _ : Fin 1 ↦ ℝ)` (`exists_mem_l1WeakSubdiff_fin_one`,
   `computing_weak_subgradients_l1_fin_one`).

All declarations are proved under standard Lean axioms. Sharpness counterexamples, the planar
intended-domain witness for , and worked Example  are in
`Papers.arxiv_2209_02118.WeakSubgradientExamples`.

## Main declarations

- **Coincidence of weak subdifferentials**:
  `weakSubdiff_radialEpideriv_zero_eq`, `innerWeakSubdiff_radialEpideriv_zero_eq`,
  `weakSubdiff_radialEpideriv_eq`, `weakSubdiff_radialEpideriv_eq_of_isRadiallyEpidifferentiableAt`,
  `weakSubdiff_radialEpideriv_eq_euclidean`, `innerWeakSubdiff_radialEpideriv_eq`,
  `innerWeakSubdiff_radialEpideriv_eq_euclidean`,
  `innerWeakSubdiff_radialEpideriv_eq_of_isLowerLipschitzAt`.
- **Euclidean ($\ell_2$) weak-subgradient computation**:
  `exists_mem_weakSubdiff_smul_of_face_min`, `exists_mem_innerWeakSubdiff_unit`,
  `computing_weak_subgradients_l2_inner`, `computing_weak_subgradients_l2`.
- **$\ell_1$-norm weak-subgradient computation**:
  `sgnVec`, `sgnVec_def`, `sgnVec_apply`, `l1Dual`, `l1Dual_def`, `l1Dual_apply`, `l1Dual_smul`,
  `exists_mem_l1WeakSubdiff_of_face_min`, `computing_weak_subgradients_l1_face_min`,
  `exists_mem_l1WeakSubdiff_fin_one`, `computing_weak_subgradients_l1_fin_one`.

## Source correspondence

Anchored to `gdy_rk_radial_epiderivatives_05_09_2022.tex`
(`arXiv:2209.02118v1`, Section 5, , lines 1099–1310):

- Lemma  and `\eqref{partialsubset}`:
  `weakSubdiff_radialEpideriv_zero_eq`, `innerWeakSubdiff_radialEpideriv_zero_eq`,
  `weakSubdiff_radialEpideriv_eq`, `weakSubdiff_radialEpideriv_eq_of_isRadiallyEpidifferentiableAt`,
  `weakSubdiff_radialEpideriv_eq_euclidean`, `innerWeakSubdiff_radialEpideriv_eq`,
  `innerWeakSubdiff_radialEpideriv_eq_euclidean`,
  `innerWeakSubdiff_radialEpideriv_eq_of_isLowerLipschitzAt`.
- Theorem , `\eqref{weaksubdircomp}`, and `\eqref{radialepidercomp}`:
  `exists_mem_weakSubdiff_smul_of_face_min`, `exists_mem_innerWeakSubdiff_unit`,
  `computing_weak_subgradients_l2_inner`, `computing_weak_subgradients_l2`.
- Theorem , `\eqref{weaksubdircomp1}`, and `\eqref{radialepidercomp1}`:
  `sgnVec`, `sgnVec_def`, `sgnVec_apply`, `l1Dual`, `l1Dual_def`, `l1Dual_apply`, `l1Dual_smul`,
  `exists_mem_l1WeakSubdiff_of_face_min`, `computing_weak_subgradients_l1_face_min`,
  `exists_mem_l1WeakSubdiff_fin_one`, `computing_weak_subgradients_l1_fin_one`.

## Formalization Notes

Theorem  (`\eqref{weaksubdircomp1}`, `\eqref{radialepidercomp1}`): The
statement requires the unit-sphere normalization `‖h‖ = 1`, nonvanishing coordinates
`∀ i, h i ≠ 0` so that `Sgn(h)` has `±1` entries, and in dimensions `n ≥ 2` an additional
face-minimality hypothesis requiring `h` to minimize `radialEpideriv f x₀` over the $\ell_1$-sphere
face `{x | ‖x‖ = 1 ∧ ∑ i, sgnVec h i * x i = 1}`. Adding `‖h‖ = 1` suffices unconditionally in
dimension one (`computing_weak_subgradients_l1_fin_one`), and adding `‖h‖ = 1`, `∀ i, h i ≠ 0`,
and face minimality repairs the statement in all dimensions
(`computing_weak_subgradients_l1_face_min`). Counterexamples showing the necessity of both
`‖h‖ = 1` and face minimality are formalized in
`Papers.arxiv_2209_02118.WeakSubgradientExamples`.
-/

public section

namespace Papers.arxiv_2209_02118

open VariationalAnalysis Set Filter
open scoped Topology NNReal InnerProductSpace

/-! ### Coincidence of Weak Subdifferentials -/

section WeakSubdiffCoincidence

private lemma nonempty_weakSubdiff_radialEpideriv_zero_of_isLowerLipschitzAt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x₀ : E}
    (hf : IsLowerLipschitzAt f x₀) : (weakSubdiff (radialEpideriv f x₀) 0).Nonempty := by
  rcases hf with ⟨hbot, htop, L, hL_pos, hL⟩
  have h0_ge := neg_mul_norm_le_radialEpideriv_of_isLowerLipschitzAt hbot htop hL 0
  rw [norm_zero, mul_zero, EReal.coe_zero] at h0_ge
  have h0 : radialEpideriv f x₀ 0 = 0 :=
    le_antisymm (radialEpideriv_zero_right_le hbot htop) h0_ge
  refine ⟨((0 : StrongDual ℝ E), L), h0 ▸ EReal.coe_ne_bot 0, h0 ▸ EReal.coe_ne_top 0,
    hL_pos.le, fun h ↦ ?_⟩
  simpa [h0] using neg_mul_norm_le_radialEpideriv_of_isLowerLipschitzAt hbot htop hL h

/-- Exact coincidence of `weakSubdiff (radialEpideriv f x₀) 0` and `weakSubdiff f x₀` on any real
seminormed space. -/
theorem weakSubdiff_radialEpideriv_zero_eq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (x₀ : E) :
    weakSubdiff (radialEpideriv f x₀) 0 = weakSubdiff f x₀ := by
  ext ⟨ξ, c⟩
  constructor
  · rintro ⟨h0_bot, h0_top, hc, hle⟩
    have hbot : f x₀ ≠ ⊥ := fun hb ↦ h0_top (radialEpideriv_of_eq_bot hb 0)
    have htop : f x₀ ≠ ⊤ := fun ht ↦ h0_top (radialEpideriv_of_eq_top ht 0)
    have h0_eq : radialEpideriv f x₀ 0 = 0 := by
      have h2 := radialEpideriv_smul_of_pos f x₀ 0 zero_lt_two
      rw [smul_zero] at h2
      set r : ℝ := (radialEpideriv f x₀ 0).toReal
      have hr : radialEpideriv f x₀ 0 = (r : EReal) := (EReal.coe_toReal h0_top h0_bot).symm
      have hr2 : r = 2 * r := EReal.coe_eq_coe_iff.mp (by simpa [hr, ← EReal.coe_mul] using h2)
      rw [hr, show r = 0 by linarith, EReal.coe_zero]
    refine ⟨hbot, htop, hc, fun x ↦ ?_⟩
    have hdir := hle (x - x₀)
    simp only [h0_eq, EReal.toReal_zero, sub_zero, zero_add] at hdir
    have hadd := add_le_add (le_rfl : ((f x₀).toReal : EReal) ≤ ((f x₀).toReal : EReal)) hdir
    rw [← EReal.coe_add] at hadd
    refine (le_trans (le_of_eq ?_) hadd).trans (coe_toReal_add_radialEpideriv_le hbot htop x)
    congr 1
    ring
  · rintro ⟨hbot, htop, hc, hle⟩
    obtain ⟨_, _, L, _, hL⟩ :=
      nonempty_weakSubdiff_iff_isLowerLipschitzAt.mp ⟨(ξ, c), hbot, htop, hc, hle⟩
    have h0 : radialEpideriv f x₀ 0 = 0 :=
      le_antisymm (radialEpideriv_zero_right_le hbot htop)
        (by simpa using neg_mul_norm_le_radialEpideriv_of_isLowerLipschitzAt hbot htop hL 0)
    refine ⟨h0 ▸ EReal.coe_ne_bot 0, h0 ▸ EReal.coe_ne_top 0, hc, fun h ↦ ?_⟩
    simp only [h0, EReal.toReal_zero, sub_zero, zero_add]
    rw [radialEpideriv_eq_sInf hbot htop]
    refine le_sInf ?_
    rintro z ⟨y, rfl, hy⟩
    rw [EReal.coe_le_coe_iff]
    rw [mem_closedRadialCone_iff_exists_seq] at hy
    rcases hy with ⟨l, p, hl, hp_epi, hlim⟩
    have hp1 : Tendsto (fun n ↦ l n • ((p n).1 - x₀)) atTop (𝓝 h) :=
      ((continuous_fst.tendsto (h, y)).comp hlim).congr fun _ ↦ rfl
    have hp2 : Tendsto (fun n ↦ l n * ((p n).2 - (f x₀).toReal)) atTop (𝓝 y) :=
      ((continuous_snd.tendsto (h, y)).comp hlim).congr fun _ ↦ rfl
    have hbound : ∀ n : ℕ,
        ξ (l n • ((p n).1 - x₀)) - c * ‖l n • ((p n).1 - x₀)‖ ≤
          l n * ((p n).2 - (f x₀).toReal) := fun n ↦ by
      have hfn : (f x₀).toReal + ξ ((p n).1 - x₀) - c * ‖(p n).1 - x₀‖ ≤ (p n).2 :=
        EReal.coe_le_coe_iff.mp ((hle (p n).1).trans (hp_epi n))
      rw [ξ.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg (hl n).le]
      nlinarith [hl n]
    exact le_of_tendsto_of_tendsto'
      ((ξ.continuous.tendsto h).comp hp1 |>.sub (tendsto_const_nhds.mul hp1.norm)) hp2 hbound

/-- In any real seminormed space, if `f` is lower Lipschitz at `x₀`, then both
`weakSubdiff (radialEpideriv f x₀) 0` and `weakSubdiff f x₀` are nonempty and equal. -/
theorem weakSubdiff_radialEpideriv_eq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x₀ : E} (hf : IsLowerLipschitzAt f x₀) :
    (weakSubdiff (radialEpideriv f x₀) 0).Nonempty ∧ (weakSubdiff f x₀).Nonempty ∧
      weakSubdiff (radialEpideriv f x₀) 0 = weakSubdiff f x₀ :=
  ⟨nonempty_weakSubdiff_radialEpideriv_zero_of_isLowerLipschitzAt hf,
    nonempty_weakSubdiff_of_isLowerLipschitzAt hf,
    weakSubdiff_radialEpideriv_zero_eq f x₀⟩

/-- In any finite-dimensional real normed space, if `f` is radially epidifferentiable at `x₀`,
then both `weakSubdiff (radialEpideriv f x₀) 0` and `weakSubdiff f x₀` are nonempty and equal. -/
theorem weakSubdiff_radialEpideriv_eq_of_isRadiallyEpidifferentiableAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {x₀ : E} (hf : IsRadiallyEpidifferentiableAt f x₀) :
    (weakSubdiff (radialEpideriv f x₀) 0).Nonempty ∧ (weakSubdiff f x₀).Nonempty ∧
      weakSubdiff (radialEpideriv f x₀) 0 = weakSubdiff f x₀ :=
  weakSubdiff_radialEpideriv_eq (isLowerLipschitzAt_of_isRadiallyEpidifferentiableAt hf)

/-- On `EuclideanSpace ℝ (Fin n)`, if `f : EuclideanSpace ℝ (Fin n) → ℝ` is radially
epidifferentiable at `x₀`, then both `weakSubdiff (radialEpideriv ... x₀) 0` and
`weakSubdiff ... x₀` are nonempty and equal. -/
theorem weakSubdiff_radialEpideriv_eq_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀) :
    (weakSubdiff (radialEpideriv (fun z ↦ (f z : EReal)) x₀) 0).Nonempty ∧
      (weakSubdiff (fun z ↦ (f z : EReal)) x₀).Nonempty ∧
      weakSubdiff (radialEpideriv (fun z ↦ (f z : EReal)) x₀) 0 =
        weakSubdiff (fun z ↦ (f z : EReal)) x₀ :=
  weakSubdiff_radialEpideriv_eq_of_isRadiallyEpidifferentiableAt hf

private lemma nonempty_innerWeakSubdiff_radialEpideriv_zero_of_isLowerLipschitzAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {x₀ : H}
    (hf : IsLowerLipschitzAt f x₀) :
    (innerWeakSubdiff (radialEpideriv f x₀) 0).Nonempty := by
  rcases hf with ⟨hbot, htop, L, hL_pos, hL⟩
  have h0 : radialEpideriv f x₀ 0 = 0 :=
    le_antisymm (radialEpideriv_zero_right_le hbot htop)
      (by simpa using neg_mul_norm_le_radialEpideriv_of_isLowerLipschitzAt hbot htop hL 0)
  refine ⟨((0 : H), L), h0 ▸ EReal.coe_ne_bot 0, h0 ▸ EReal.coe_ne_top 0, hL_pos.le, fun h ↦ ?_⟩
  simpa [h0] using neg_mul_norm_le_radialEpideriv_of_isLowerLipschitzAt hbot htop hL h

/-- Exact coincidence `innerWeakSubdiff (radialEpideriv f x₀) 0 = innerWeakSubdiff f x₀` on any
real normed inner product space. -/
theorem innerWeakSubdiff_radialEpideriv_zero_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (x₀ : H) :
    innerWeakSubdiff (radialEpideriv f x₀) 0 = innerWeakSubdiff f x₀ := by
  ext ⟨v, c⟩
  simp only [mem_innerWeakSubdiff_iff_toDual, weakSubdiff_radialEpideriv_zero_eq]

/-- In any real normed inner product space `H`, if `f : H → EReal` is lower Lipschitz at `x₀`,
then both `innerWeakSubdiff (radialEpideriv f x₀) 0` and `innerWeakSubdiff f x₀` are nonempty and
equal. -/
theorem innerWeakSubdiff_radialEpideriv_eq_of_isLowerLipschitzAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {x₀ : H}
    (hf : IsLowerLipschitzAt f x₀) :
    (innerWeakSubdiff (radialEpideriv f x₀) 0).Nonempty ∧
      (innerWeakSubdiff f x₀).Nonempty ∧
      innerWeakSubdiff (radialEpideriv f x₀) 0 = innerWeakSubdiff f x₀ :=
  ⟨nonempty_innerWeakSubdiff_radialEpideriv_zero_of_isLowerLipschitzAt hf,
    nonempty_innerWeakSubdiff_of_isLowerLipschitzAt hf,
    innerWeakSubdiff_radialEpideriv_zero_eq f x₀⟩

/-- In any finite-dimensional real inner product space `H`, if `f : H → EReal` is radially
epidifferentiable at `x₀`, then both `innerWeakSubdiff (radialEpideriv f x₀) 0` and
`innerWeakSubdiff f x₀` are nonempty and equal. -/
theorem innerWeakSubdiff_radialEpideriv_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal} {x₀ : H}
    (hf : IsRadiallyEpidifferentiableAt f x₀) :
    (innerWeakSubdiff (radialEpideriv f x₀) 0).Nonempty ∧
      (innerWeakSubdiff f x₀).Nonempty ∧
      innerWeakSubdiff (radialEpideriv f x₀) 0 = innerWeakSubdiff f x₀ :=
  innerWeakSubdiff_radialEpideriv_eq_of_isLowerLipschitzAt
    (isLowerLipschitzAt_of_isRadiallyEpidifferentiableAt hf)

/-- On `EuclideanSpace ℝ (Fin n)`, if `f : EuclideanSpace ℝ (Fin n) → ℝ` is radially
epidifferentiable at `x₀`, then both `innerWeakSubdiff (radialEpideriv ... x₀) 0` and
`innerWeakSubdiff ... x₀` are nonempty and equal. -/
theorem innerWeakSubdiff_radialEpideriv_eq_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀) :
    (innerWeakSubdiff (radialEpideriv (fun z ↦ (f z : EReal)) x₀) 0).Nonempty ∧
      (innerWeakSubdiff (fun z ↦ (f z : EReal)) x₀).Nonempty ∧
      innerWeakSubdiff (radialEpideriv (fun z ↦ (f z : EReal)) x₀) 0 =
        innerWeakSubdiff (fun z ↦ (f z : EReal)) x₀ :=
  innerWeakSubdiff_radialEpideriv_eq hf

end WeakSubdiffCoincidence

/-! ### Constructive Euclidean ($\ell_2$) Computation of Weak Subgradients -/

section L2Computation

private lemma mem_weakSubdiff_radialEpideriv_zero_of_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x₀ : E}
    (hf : IsRadiallyEpidifferentiableAt f x₀) {ξ : StrongDual ℝ E} {c : ℝ} (hc : 0 ≤ c)
    (hsphere : ∀ u ∈ Metric.sphere (0 : E) 1,
      ((ξ u - c * ‖u‖ : ℝ) : EReal) ≤ radialEpideriv f x₀ u) :
    (ξ, c) ∈ weakSubdiff (radialEpideriv f x₀) 0 := by
  have h0 : radialEpideriv f x₀ 0 = 0 := radialEpideriv_zero_right_eq_zero hf
  refine ⟨h0 ▸ EReal.coe_ne_bot 0, h0 ▸ EReal.coe_ne_top 0, hc, fun x ↦ ?_⟩
  simp only [h0, EReal.toReal_zero, sub_zero, zero_add]
  by_cases hx : x = 0
  · subst hx
    simp [h0]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : E := (‖x‖)⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hx_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left
      (hsphere u (by simpa [Metric.mem_sphere, dist_zero_right] using hu_norm))
      (EReal.coe_nonneg.mpr hx_pos.le)
    rw [← EReal.coe_mul, ← radialEpideriv_smul_of_pos f x₀ u hx_pos] at hmul
    have hx_eq : ‖x‖ • u = x := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    rw [hx_eq] at hmul
    have hlhs : ((ξ x - c * ‖x‖ : ℝ) : EReal) = ((‖x‖ * (ξ u - c * ‖u‖) : ℝ) : EReal) := by
      congr 1
      calc ξ x - c * ‖x‖ = ξ (‖x‖ • u) - c * ‖x‖ := by rw [hx_eq]
        _ = ‖x‖ * ξ u - c * ‖x‖ := by rw [ξ.map_smul, smul_eq_mul]
        _ = ‖x‖ * (ξ u - c * ‖u‖) := by rw [hu_norm]; ring
    exact hlhs ▸ hmul

/-- General finite-dimensional face-minimization weak-subgradient construction: if `f` is radially
epidifferentiable at `x₀`, `η : StrongDual ℝ E` satisfies `η x ≤ 1` on the unit sphere, and `h`
minimizes `radialEpideriv f x₀` over `{x : E | ‖x‖ = 1 ∧ η x = 1}`, then for every `ε > 0` there
exists `c ≥ 0` with `((c + (radialEpideriv f x₀ h).toReal - ε) • η, c) ∈ weakSubdiff f x₀`. -/
theorem exists_mem_weakSubdiff_smul_of_face_min {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal} {x₀ h : E}
    (hf : IsRadiallyEpidifferentiableAt f x₀) (η : StrongDual ℝ E)
    (hη_le : ∀ x : E, ‖x‖ = 1 → η x ≤ 1)
    (hmin : ∀ x : E, ‖x‖ = 1 → η x = 1 → radialEpideriv f x₀ h ≤ radialEpideriv f x₀ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ((c + (radialEpideriv f x₀ h).toReal - ε) • η, c) ∈ weakSubdiff f x₀ := by
  let d : ℝ := (radialEpideriv f x₀ h).toReal
  have hd_eq : (d : EReal) = radialEpideriv f x₀ h :=
    EReal.coe_toReal (hf.radialEpideriv_ne_top h) (hf.radialEpideriv_ne_bot h)
  obtain ⟨_, _, L, _, hL⟩ := isLowerLipschitzAt_of_isRadiallyEpidifferentiableAt hf
  have hlow : ∀ x ∈ Metric.sphere (0 : E) 1, ((-L : ℝ) : EReal) ≤ radialEpideriv f x₀ x :=
    fun x hx ↦ by
      have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      simpa [hx_norm] using
        neg_mul_norm_le_radialEpideriv_of_isLowerLipschitzAt hf.ne_bot hf.ne_top hL x
  by_contra hnot
  push Not at hnot
  have hfail : ∀ k : ℕ, ∃ x ∈ Metric.sphere (0 : E) 1,
      radialEpideriv f x₀ x < ((((k + d - ε) • η) x - (k : ℝ) * ‖x‖ : ℝ) : EReal) := by
    intro k
    by_contra hall
    push Not at hall
    have hmem := mem_weakSubdiff_radialEpideriv_zero_of_sphere hf (Nat.cast_nonneg k) hall
    rw [weakSubdiff_radialEpideriv_zero_eq] at hmem
    exact hnot (k : ℝ) (Nat.cast_nonneg k) hmem
  choose x hx_sphere hx_lt using hfail
  obtain ⟨xbar, hxbar_sphere, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hx_sphere
  have hxbar_norm : ‖xbar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hxbar_sphere
  have hη_lim : Tendsto (fun j ↦ η (x (φ j))) atTop (𝓝 (η xbar)) :=
    (η.continuous.tendsto xbar).comp hlim
  rcases (hη_le xbar hxbar_norm).lt_or_eq with hlt | heq
  · have hrhs_lim :
        Tendsto (fun j ↦ (φ j : ℝ) * (η (x (φ j)) - 1) + (d - ε) * η (x (φ j))) atTop atBot :=
      Tendsto.atBot_add
        (Tendsto.atTop_mul_neg (sub_neg.mpr hlt)
          (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
          (hη_lim.sub_const 1)) (tendsto_const_nhds.mul hη_lim)
    obtain ⟨j, hj⟩ := (hrhs_lim.eventually (Iio_mem_atBot (-L))).exists
    have hx_norm : ‖x (φ j)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hx_sphere (φ j)
    have hval_lt := (hlow (x (φ j)) (hx_sphere (φ j))).trans_lt (hx_lt (φ j))
    rw [EReal.coe_lt_coe_iff] at hval_lt
    simp only [smul_apply, smul_eq_mul, hx_norm, mul_one] at hval_lt
    linarith [show (φ j : ℝ) * (η (x (φ j)) - 1) + (d - ε) * η (x (φ j)) < -L from hj]
  · have hgt : ((d - ε / 2 : ℝ) : EReal) < radialEpideriv f x₀ xbar :=
      (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (hd_eq.symm ▸ hmin xbar hxbar_norm heq)
    have hev_lsc : ∀ᶠ j in atTop, ((d - ε / 2 : ℝ) : EReal) < radialEpideriv f x₀ (x (φ j)) :=
      hlim.eventually (lowerSemicontinuous_radialEpideriv f x₀ xbar ((d - ε / 2 : ℝ) : EReal) hgt)
    have hev_rhs : ∀ᶠ j in atTop, (d - ε) * η (x (φ j)) < d - ε / 2 :=
      (by simpa [heq] using tendsto_const_nhds.mul hη_lim :
        Tendsto (fun j ↦ (d - ε) * η (x (φ j))) atTop (𝓝 (d - ε))).eventually
        (Iio_mem_nhds (by linarith))
    obtain ⟨j, hj1, hj2⟩ := (hev_lsc.and hev_rhs).exists
    have hx_norm : ‖x (φ j)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hx_sphere (φ j)
    have hη_le_one : η (x (φ j)) ≤ 1 := hη_le (x (φ j)) hx_norm
    have hval_lt := EReal.coe_lt_coe_iff.mp (lt_trans hj1 (hx_lt (φ j)))
    simp only [smul_apply, smul_eq_mul, hx_norm, mul_one] at hval_lt
    nlinarith [show (0 : ℝ) ≤ (φ j : ℝ) from Nat.cast_nonneg (φ j)]

/-- In any finite-dimensional real inner product space `H`, if `f : H → EReal` is radially
epidifferentiable at `x₀`, `0 < ε`, and `‖h‖ = 1`, then there exists `(v, c) ∈ innerWeakSubdiff f
x₀` satisfying `v = (c + (radialEpideriv f x₀ h).toReal - ε) • h` and
`(radialEpideriv f x₀ h).toReal = ⟪v, h⟫_ℝ - c + ε`. -/
theorem exists_mem_innerWeakSubdiff_unit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal} {x₀ h : H} {ε : ℝ}
    (hf : IsRadiallyEpidifferentiableAt f x₀) (hε : 0 < ε) (hh : ‖h‖ = 1) :
    ∃ (v : H) (c : ℝ),
      (v, c) ∈ innerWeakSubdiff f x₀ ∧
        v = (c + (radialEpideriv f x₀ h).toReal - ε) • h ∧
        (radialEpideriv f x₀ h).toReal = ⟪v, h⟫_ℝ - c + ε := by
  have hη_le : ∀ x : H, ‖x‖ = 1 → innerSL ℝ h x ≤ 1 := fun x hx ↦ by
    have h1 := (le_abs_self ⟪h, x⟫_ℝ).trans (abs_real_inner_le_norm h x)
    simpa [innerSL_apply_apply, hh, hx] using h1
  have hmin : ∀ x : H, ‖x‖ = 1 → innerSL ℝ h x = 1 →
      radialEpideriv f x₀ h ≤ radialEpideriv f x₀ x := fun x hx hinner ↦ by
    have hsq : ‖x - h‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hx, hh, one_pow, show ⟪x, h⟫_ℝ = 1 by
        simpa [innerSL_apply_apply, real_inner_comm] using hinner]
      ring
    rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))]
  obtain ⟨c, _, hc_mem⟩ :=
    exists_mem_weakSubdiff_smul_of_face_min hf (innerSL ℝ h) hη_le hmin hε
  let v : H := (c + (radialEpideriv f x₀ h).toReal - ε) • h
  have hv_mem : (v, c) ∈ innerWeakSubdiff f x₀ := by
    rw [mem_innerWeakSubdiff_iff_toDual]
    simpa [v, map_smul] using hc_mem
  have hv_eq : (radialEpideriv f x₀ h).toReal = ⟪v, h⟫_ℝ - c + ε := by
    dsimp only [v]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hh, one_pow, mul_one]
    ring
  exact ⟨v, c, hv_mem, rfl, hv_eq⟩

/-- Constructive inner-product computation of weak subgradients for real-valued functions on any
finite-dimensional real inner product space `H`. -/
theorem computing_weak_subgradients_l2_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} {x₀ h : H} {ε : ℝ}
    (hf : IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀)
    (hε : 0 < ε) (hh : ‖h‖ = 1) :
    ∃ (v : H) (c : ℝ),
      (v, c) ∈ innerWeakSubdiff (fun z ↦ (f z : EReal)) x₀ ∧
        v = (c + (radialEpideriv (fun z ↦ (f z : EReal)) x₀ h).toReal - ε) • h ∧
        (radialEpideriv (fun z ↦ (f z : EReal)) x₀ h).toReal = ⟪v, h⟫_ℝ - c + ε :=
  exists_mem_innerWeakSubdiff_unit hf hε hh

/-- Constructive Euclidean computation of weak subgradients on `EuclideanSpace ℝ (Fin n)`: for a
real-valued function `f` radially epidifferentiable at `x₀`, `0 < ε`, and a unit direction
`‖h‖ = 1`, there exists `(v, c) ∈ innerWeakSubdiff ... x₀` such that
`v = (c + (radialEpideriv ... x₀ h).toReal - ε) • h` and
`(radialEpideriv ... x₀ h).toReal = ⟪v, h⟫_ℝ - c + ε`. -/
theorem computing_weak_subgradients_l2 {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ h : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hf : IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀)
    (hε : 0 < ε) (hh : ‖h‖ = 1) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      (v, c) ∈ innerWeakSubdiff (fun z ↦ (f z : EReal)) x₀ ∧
        v = (c + (radialEpideriv (fun z ↦ (f z : EReal)) x₀ h).toReal - ε) • h ∧
        (radialEpideriv (fun z ↦ (f z : EReal)) x₀ h).toReal = ⟪v, h⟫_ℝ - c + ε :=
  computing_weak_subgradients_l2_inner hf hε hh

end L2Computation

/-! ### Constructive $\ell_1$-Norm Computation of Weak Subgradients -/

section L1Computation

/-- Coordinatewise sign vector `Sgn(h)` in `PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
noncomputable def sgnVec {n : ℕ} (h : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    PiLp 1 (fun _ : Fin n ↦ ℝ) :=
  WithLp.toLp 1 (fun i ↦ if 0 < h i then 1 else if h i < 0 then -1 else 0)

/-- Unapplied definitional equation for `sgnVec`. -/
theorem sgnVec_def {n : ℕ} (h : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    sgnVec h = WithLp.toLp 1 (fun i ↦ if 0 < h i then 1 else if h i < 0 then -1 else 0) := by
  rfl

/-- Coordinate evaluation formula for `sgnVec`. -/
@[simp, grind =]
theorem sgnVec_apply {n : ℕ} (h : PiLp 1 (fun _ : Fin n ↦ ℝ)) (i : Fin n) :
    sgnVec h i = if 0 < h i then 1 else if h i < 0 then -1 else 0 := by
  rfl

private lemma sgnVec_sq_of_ne_zero {n : ℕ} {h : PiLp 1 (fun _ : Fin n ↦ ℝ)} {i : Fin n}
    (hi : h i ≠ 0) : sgnVec h i * sgnVec h i = 1 := by
  simp only [sgnVec_apply]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · exact absurd (le_antisymm (not_lt.mp h1) (not_lt.mp h2)) hi

/-- Continuous linear functional on `PiLp 1 (fun _ : Fin n ↦ ℝ)` induced by `v : Fin n → ℝ`. -/
noncomputable def l1Dual {n : ℕ} (v : Fin n → ℝ) : StrongDual ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑ i, v i * x i
      map_add' := fun x y ↦ by simp [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp [PiLp.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum] }
    (∑ i, |v i|)
    fun x ↦ by
      rw [Real.norm_eq_abs]
      calc |∑ i, v i * x i| ≤ ∑ i, |v i * x i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |v i| * |x i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
        _ ≤ ∑ i, |v i| * ‖x‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
            (abs_nonneg _)
        _ = (∑ i, |v i|) * ‖x‖ := (Finset.sum_mul _ _ _).symm

/-- Unapplied function-coercion definitional equation for `l1Dual`. -/
theorem l1Dual_def {n : ℕ} (v : Fin n → ℝ) :
    (l1Dual v : PiLp 1 (fun _ : Fin n ↦ ℝ) → ℝ) = fun x ↦ ∑ i, v i * x i := by
  rfl

/-- Pointwise evaluation formula for `l1Dual`. -/
@[simp, grind =]
theorem l1Dual_apply {n : ℕ} (v : Fin n → ℝ) (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    l1Dual v x = ∑ i, v i * x i := by
  rfl

/-- Scalar homogeneity of `l1Dual`. -/
theorem l1Dual_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : c • l1Dual v = l1Dual (c • v) := by
  ext x
  simp [l1Dual_apply, mul_assoc, Finset.mul_sum]

private lemma sum_sgnVec_mul_le_norm {n : ℕ} (h x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    ∑ i, sgnVec h i * x i ≤ ‖x‖ := by
  rw [PiLp.norm_eq_of_L1]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs]
  have habs : |sgnVec h i| ≤ 1 := by simp only [sgnVec_apply]; split_ifs <;> norm_num
  calc sgnVec h i * x i ≤ |sgnVec h i * x i| := le_abs_self _
    _ = |sgnVec h i| * |x i| := abs_mul _ _
    _ ≤ 1 * |x i| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    _ = |x i| := one_mul _

/-- Repaired $\ell_1$-norm weak-subgradient computation for extended-real functionals on
`PiLp 1 (fun _ : Fin n ↦ ℝ)` under unit norm `‖h‖ = 1`, nonvanishing coordinates `∀ i, h i ≠ 0`,
and face minimality of `h` on `{x | ‖x‖ = 1 ∧ ∑ i, sgnVec h i * x i = 1}`. -/
theorem exists_mem_l1WeakSubdiff_of_face_min {n : ℕ}
    {f : PiLp 1 (fun _ : Fin n ↦ ℝ) → EReal} {x₀ h : PiLp 1 (fun _ : Fin n ↦ ℝ)} {ε : ℝ}
    (hf : IsRadiallyEpidifferentiableAt f x₀) (hε : 0 < ε) (hh : ‖h‖ = 1)
    (hh_ne : ∀ i : Fin n, h i ≠ 0)
    (hmin : ∀ x : PiLp 1 (fun _ : Fin n ↦ ℝ),
      ‖x‖ = 1 → (∑ i, sgnVec h i * x i) = 1 → radialEpideriv f x₀ h ≤ radialEpideriv f x₀ x) :
    ∃ (v : Fin n → ℝ) (c : ℝ),
      (l1Dual v, c) ∈ weakSubdiff f x₀ ∧
        v = (c + (radialEpideriv f x₀ h).toReal - ε) • (WithLp.ofLp (sgnVec h)) ∧
        (radialEpideriv f x₀ h).toReal = (1 / (n : ℝ)) * (∑ i, v i * sgnVec h i) - c + ε := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by
    subst hn
    simp [PiLp.norm_eq_of_L1] at hh
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let s : Fin n → ℝ := WithLp.ofLp (sgnVec h)
  have hη_le : ∀ x : PiLp 1 (fun _ : Fin n ↦ ℝ), ‖x‖ = 1 → l1Dual s x ≤ 1 := fun x hx ↦ by
    simpa [l1Dual_apply, s, hx] using sum_sgnVec_mul_le_norm h x
  have hmin' : ∀ x : PiLp 1 (fun _ : Fin n ↦ ℝ),
      ‖x‖ = 1 → l1Dual s x = 1 → radialEpideriv f x₀ h ≤ radialEpideriv f x₀ x :=
    fun x hx hsum ↦ hmin x hx (by simpa [l1Dual_apply, s] using hsum)
  obtain ⟨c, _, hc_mem⟩ := exists_mem_weakSubdiff_smul_of_face_min hf (l1Dual s) hη_le hmin' hε
  let v : Fin n → ℝ := (c + (radialEpideriv f x₀ h).toReal - ε) • s
  have hv_mem : (l1Dual v, c) ∈ weakSubdiff f x₀ := by simpa [v, l1Dual_smul] using hc_mem
  have hsum_sq : ∑ i : Fin n, sgnVec h i * sgnVec h i = (n : ℝ) := by
    calc ∑ i : Fin n, sgnVec h i * sgnVec h i = ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ sgnVec_sq_of_ne_zero (hh_ne i)
      _ = (n : ℝ) := by simp
  have hv_sum : ∑ i : Fin n, v i * sgnVec h i =
      (c + (radialEpideriv f x₀ h).toReal - ε) * (n : ℝ) := by
    calc ∑ i : Fin n, v i * sgnVec h i
          = ∑ i : Fin n, (c + (radialEpideriv f x₀ h).toReal - ε) * (sgnVec h i * sgnVec h i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            change ((c + (radialEpideriv f x₀ h).toReal - ε) * sgnVec h i) * sgnVec h i = _
            ring
      _ = (c + (radialEpideriv f x₀ h).toReal - ε) * ∑ i : Fin n, sgnVec h i * sgnVec h i :=
          (Finset.mul_sum _ _ _).symm
      _ = (c + (radialEpideriv f x₀ h).toReal - ε) * (n : ℝ) := by rw [hsum_sq]
  exact ⟨v, c, hv_mem, rfl, by rw [hv_sum]; field_simp [hn_ne]; ring⟩

/-- Repaired $n$-dimensional $\ell_1$-norm weak-subgradient computation for real-valued functions
on `PiLp 1 (fun _ : Fin n ↦ ℝ)`: under radial epidifferentiability at `x₀`, `0 < ε`, `‖h‖ = 1`,
nonvanishing coordinates `∀ i, h i ≠ 0`, and face minimality of `h` for `radialEpideriv ... x₀` on
`{x | ‖x‖ = 1 ∧ ∑ i, sgnVec h i * x i = 1}`, there exist `v : Fin n → ℝ` and `c : ℝ` with
`(l1Dual v, c) ∈ weakSubdiff ... x₀` satisfying both formulas. -/
theorem computing_weak_subgradients_l1_face_min {n : ℕ}
    {f : PiLp 1 (fun _ : Fin n ↦ ℝ) → ℝ} {x₀ h : PiLp 1 (fun _ : Fin n ↦ ℝ)} {ε : ℝ}
    (hf : IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀)
    (hε : 0 < ε) (hh : ‖h‖ = 1) (hh_ne : ∀ i : Fin n, h i ≠ 0)
    (hmin : ∀ x : PiLp 1 (fun _ : Fin n ↦ ℝ),
      ‖x‖ = 1 → (∑ i, sgnVec h i * x i) = 1 →
        radialEpideriv (fun z ↦ (f z : EReal)) x₀ h ≤
          radialEpideriv (fun z ↦ (f z : EReal)) x₀ x) :
    ∃ (v : Fin n → ℝ) (c : ℝ),
      (l1Dual v, c) ∈ weakSubdiff (fun z ↦ (f z : EReal)) x₀ ∧
        v = (c + (radialEpideriv (fun z ↦ (f z : EReal)) x₀ h).toReal - ε) •
          (WithLp.ofLp (sgnVec h)) ∧
        (radialEpideriv (fun z ↦ (f z : EReal)) x₀ h).toReal =
          (1 / (n : ℝ)) * (∑ i, v i * sgnVec h i) - c + ε :=
  exists_mem_l1WeakSubdiff_of_face_min hf hε hh hh_ne hmin

/-- Unconditional one-dimensional $\ell_1$-norm weak-subgradient computation for extended-real
functionals on `PiLp 1 (fun _ : Fin 1 ↦ ℝ)`. -/
theorem exists_mem_l1WeakSubdiff_fin_one
    {f : PiLp 1 (fun _ : Fin 1 ↦ ℝ) → EReal} {x₀ h : PiLp 1 (fun _ : Fin 1 ↦ ℝ)} {ε : ℝ}
    (hf : IsRadiallyEpidifferentiableAt f x₀) (hε : 0 < ε) (hh : ‖h‖ = 1) :
    ∃ (v : Fin 1 → ℝ) (c : ℝ),
      (l1Dual v, c) ∈ weakSubdiff f x₀ ∧
        v = (c + (radialEpideriv f x₀ h).toReal - ε) • (WithLp.ofLp (sgnVec h)) ∧
        (radialEpideriv f x₀ h).toReal = (∑ i, v i * sgnVec h i) - c + ε := by
  have hh0_abs : |h 0| = 1 := by simpa [PiLp.norm_eq_of_L1, Real.norm_eq_abs] using hh
  have hh_ne : ∀ i : Fin 1, h i ≠ 0 := fun i h0 ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [h0, abs_zero] at hh0_abs
    norm_num at hh0_abs
  have hmin : ∀ x : PiLp 1 (fun _ : Fin 1 ↦ ℝ),
      ‖x‖ = 1 → (∑ i, sgnVec h i * x i) = 1 → radialEpideriv f x₀ h ≤ radialEpideriv f x₀ x := by
    intro x _ hsum
    have hmul : sgnVec h 0 * x 0 = 1 := by simpa using hsum
    have hxh : x = h := by
      ext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rcases abs_eq zero_le_one |>.mp hh0_abs with hpos | hneg
      · have hs : sgnVec h 0 = 1 := by simp [sgnVec_apply, hpos]
        rw [hs, one_mul] at hmul
        rw [hmul, hpos]
      · have hs : sgnVec h 0 = -1 := by
          simp only [sgnVec_apply, hneg]
          split_ifs <;> norm_num at *
        rw [hs, neg_one_mul] at hmul
        linarith
    rw [hxh]
  obtain ⟨v, c, hv_mem, hv_def, hv_eq⟩ := exists_mem_l1WeakSubdiff_of_face_min hf hε hh hh_ne hmin
  refine ⟨v, c, hv_mem, hv_def, ?_⟩
  simpa using hv_eq

/-- Unconditional one-dimensional $\ell_1$-norm weak-subgradient computation for real-valued
functions on `PiLp 1 (fun _ : Fin 1 ↦ ℝ)`: whenever `f` is radially epidifferentiable at `x₀`,
`0 < ε`, and `‖h‖ = 1`, there exist `v : Fin 1 → ℝ` and `c : ℝ` with `(l1Dual v, c) ∈
weakSubdiff ... x₀` satisfying both formulas. -/
theorem computing_weak_subgradients_l1_fin_one
    {f : PiLp 1 (fun _ : Fin 1 ↦ ℝ) → ℝ} {x₀ h : PiLp 1 (fun _ : Fin 1 ↦ ℝ)} {ε : ℝ}
    (hf : IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀)
    (hε : 0 < ε) (hh : ‖h‖ = 1) :
    ∃ (v : Fin 1 → ℝ) (c : ℝ),
      (l1Dual v, c) ∈ weakSubdiff (fun z ↦ (f z : EReal)) x₀ ∧
        v = (c + (radialEpideriv (fun z ↦ (f z : EReal)) x₀ h).toReal - ε) •
          (WithLp.ofLp (sgnVec h)) ∧
        (radialEpideriv (fun z ↦ (f z : EReal)) x₀ h).toReal =
          (∑ i, v i * sgnVec h i) - c + ε :=
  exists_mem_l1WeakSubdiff_fin_one hf hε hh

end L1Computation

end Papers.arxiv_2209_02118
