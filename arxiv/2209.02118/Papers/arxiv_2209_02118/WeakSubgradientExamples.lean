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

public import Papers.arxiv_2209_02118.WeakSubgradients
public import Papers.arxiv_2209_02118.RadialExample3

/-!
# Weak Subgradient Sharpness Counterexamples and Worked Example (`arXiv:2209.02118v1`, Section 5)

Formalization of the intended-domain witness, sharpness counterexamples, and worked piecewise
example in Section 5 of Gulcin Dinc Yalcin and Refail Kasimbeyli,
*On radially epidifferentiable functions and regularity conditions in nonconvex optimization*
(`arXiv:2209.02118v1`,
`gdy_rk_radial_epiderivatives_05_09_2022.tex`), covering:

1. **Intended-domain witness and sharpness counterexamples for **:
   - Joint non-vacuity witness `computing_weak_subgradients_l1_face_min_norm_witness` on
     `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` (`f x = ‖x‖`, `x₀ = 0`, `h = (1 / 2, 1 / 2)`).
   - Planar linear counterexample `disproof_computing_weak_subgradients_l1_fin_two` (`f x = 4 * x 1`
     on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` at `x₀ = 0`, `h = (1 / 4, 3 / 4)`, `ε = 1 / 2`) showing that
     face minimality cannot be dropped in dimension `n ≥ 2`.
   - One-dimensional counterexample `disproof_computing_weak_subgradients_l1_unnormalized_fin_one`
     (`f x = x 0` on `PiLp 1 (fun _ : Fin 1 ↦ ℝ)` at `x₀ = 0`, `h = 2`, `ε = 1 / 2`) showing that
     the unit-sphere normalization `‖h‖ = 1` cannot be dropped even for `n = 1`.
2. **Worked piecewise example (, `\eqref{wsubdiff3at1}`)**:
   - Exact value and radial epiderivative formula `ex3Fun_at_one_formula` at `x₀ = 1`.
   - Exact weak subdifferential `innerWeakSubdiff_ex3Fun_one` (`-c + 3 / 2 ≤ v ≤ c + 1`, `0 ≤ c`).
   - Counterexample `ex3Fun_weakSubdiff_discrepancy_zero` to the `-c - 3 / 2` sign discrepancy in
     `\eqref{wsubdiff3at1}` via `(0, 0)`.
   - Constructive weak-subgradient family `(-c + 2, c)` for `1 / 2 ≤ c` obtained from `h = -1` and
     `ε = 1 / 2` (`ex3Fun_weakSubdiff_neg_one_half`, `ex3Fun_weakSubdiff_neg_one_half_formula`).

All declarations are proved under standard Lean axioms.

## Main declarations

- **$\ell_1$-norm intended-domain witness and sharpness counterexamples**:
  `computing_weak_subgradients_l1_face_min_norm_witness`,
  `disproof_computing_weak_subgradients_l1_fin_two`,
  `disproof_computing_weak_subgradients_l1_unnormalized_fin_one`.
- **Worked piecewise example at `x₀ = 1`**:
  `ex3Fun_at_one_formula`, `innerWeakSubdiff_ex3Fun_one`,
  `ex3Fun_weakSubdiff_discrepancy_zero`, `ex3Fun_weakSubdiff_neg_one_half`,
  `ex3Fun_weakSubdiff_neg_one_half_formula`.

## Source correspondence

Anchored to `gdy_rk_radial_epiderivatives_05_09_2022.tex`
(`arXiv:2209.02118v1`, Section 5, , lines 1298–1346):

- Theorem , `\eqref{weaksubdircomp1}`, and `\eqref{radialepidercomp1}`:
  `computing_weak_subgradients_l1_face_min_norm_witness`,
  `disproof_computing_weak_subgradients_l1_fin_two`,
  `disproof_computing_weak_subgradients_l1_unnormalized_fin_one`.
- Example  and `\eqref{wsubdiff3at1}`:
  `ex3Fun_at_one_formula`, `innerWeakSubdiff_ex3Fun_one`,
  `ex3Fun_weakSubdiff_discrepancy_zero`, `ex3Fun_weakSubdiff_neg_one_half`,
  `ex3Fun_weakSubdiff_neg_one_half_formula`.

## Formalization Notes

Two statement discrepancies in Section 5 of `arXiv:2209.02118v1`:

1. **Theorem  (`\eqref{weaksubdircomp1}`, `\eqref{radialepidercomp1}`)**:
   Even in dimension one, unnormalized directions can fail: for `f x = x 0` and `h = 2` on
   `PiLp 1 (fun _ : Fin 1 ↦ ℝ)`, no weak subgradient satisfies either formula for `ε = 1 / 2`
   (`disproof_computing_weak_subgradients_l1_unnormalized_fin_one`). Moreover, because the $\ell_1$
   unit sphere is not strictly convex in dimensions `n ≥ 2`, without face minimality on
   `{x | ‖x‖ = 1 ∧ ∑ i, sgnVec h i * x i = 1}` both `\eqref{weaksubdircomp1}` and
   `\eqref{radialepidercomp1}` fail for the linear functional `f x = 4 * x 1` on
   `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` at `x₀ = 0` with `h = (1 / 4, 3 / 4)` and `ε = 1 / 2`
   (`disproof_computing_weak_subgradients_l1_fin_two`).
2. **Example  (`\eqref{wsubdiff3at1}`)**:
   At `x₀ = 1`, `f₃ʳ(1; h) = 3h / 2` for `h < 0` and `h` for `h > 0`. Solving
   `f₃ʳ(1; h) ≥ v * h - c * |h|` on `h < 0` gives `v + c ≥ 3 / 2`, so the exact weak
   subdifferential is `{(v, c) | 0 ≤ c ∧ -c + 3 / 2 ≤ v ≤ c + 1}` (`innerWeakSubdiff_ex3Fun_one`),
   rather than `{(v, c) | 0 ≤ c ∧ -c - 3 / 2 ≤ v ≤ c + 1}` displayed in `\eqref{wsubdiff3at1}`.
   In particular, `(0, 0)` satisfies `-0 - 3 / 2 ≤ 0 ≤ 0 + 1` yet `(0, 0) ∉ innerWeakSubdiff ... 1`
   since `ex3Fun (-1) = 0 < 3 = ex3Fun 1` (`ex3Fun_weakSubdiff_discrepancy_zero`). The constructive
   family `(-c + 2, c)` obtained from `h = -1`, `ε = 1 / 2` lies in `innerWeakSubdiff ... 1` if and
   only if `1 / 2 ≤ c` (`ex3Fun_weakSubdiff_neg_one_half`).
-/

public section

namespace Papers.arxiv_2209_02118

open VariationalAnalysis Set Filter
open scoped Topology NNReal InnerProductSpace

/-! ### $\ell_1$-Norm Intended-Domain Witness and Sharpness Counterexamples -/

section L1Sharpness

/-- Joint non-vacuity witness in dimension `2` for `computing_weak_subgradients_l1_face_min`: the
$\ell_1$ norm `x ↦ ‖x‖` on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` satisfies all hypotheses at `x₀ = 0` and
`h = (1 / 2, 1 / 2)`. -/
theorem computing_weak_subgradients_l1_face_min_norm_witness :
    let f : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun x ↦ ‖x‖
    let h : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) 0 ∧
      ‖h‖ = 1 ∧ (∀ i : Fin 2, h i ≠ 0) ∧
      (∀ x : PiLp 1 (fun _ : Fin 2 ↦ ℝ),
        ‖x‖ = 1 → (∑ i, sgnVec h i * x i) = 1 →
          radialEpideriv (fun z ↦ (f z : EReal)) 0 h ≤
            radialEpideriv (fun z ↦ (f z : EReal)) 0 x) := by
  intro f h
  have hlip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [f, Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  have hderiv : ∀ w : PiLp 1 (fun _ : Fin 2 ↦ ℝ),
      radialEpideriv (fun z ↦ (f z : EReal)) 0 w = ((‖w‖ : ℝ) : EReal) := fun w ↦ by
    rw [radialEpideriv_eq_iInf_of_lipschitz hlip 0 w]
    have hterm : ∀ t : {t : ℝ // 0 < t},
        (((f (0 + t.1 • w) - f 0) / t.1 : ℝ) : EReal) = ((‖w‖ : ℝ) : EReal) := fun ⟨t, ht⟩ ↦ by
      congr 1
      dsimp only [f]
      rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht.le]
      field_simp [ht.ne']
    simp only [hterm, iInf_const]
  have hf_rad : IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) 0 :=
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun w ↦ by
      rw [hderiv w]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩
  have hh_norm : ‖h‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, Real.norm_eq_abs]
    change |h 0| + |h 1| = 1
    dsimp only [h]
    norm_num
  have hh_ne : ∀ i : Fin 2, h i ≠ 0 := fun _ ↦ by norm_num [h]
  refine ⟨hf_rad, hh_norm, hh_ne, fun x hx _ ↦ ?_⟩
  rw [hderiv h, hderiv x, hh_norm, hx]

private lemma not_exists_mem_l1WeakSubdiff_linear_fin2 :
    let f : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → EReal := fun x ↦ ((4 * x 1 : ℝ) : EReal)
    let h : PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
      WithLp.toLp 1 (fun i : Fin 2 ↦ if i = 0 then (1 / 4 : ℝ) else 3 / 4)
    IsRadiallyEpidifferentiableAt f 0 ∧ ‖h‖ = 1 ∧ (∀ i : Fin 2, h i ≠ 0) ∧
      radialEpideriv f 0 h = (3 : EReal) ∧
      ¬ ∃ (v : Fin 2 → ℝ) (c : ℝ), (l1Dual v, c) ∈ weakSubdiff f 0 ∧
        (v = (c + (radialEpideriv f 0 h).toReal - (1 / 2 : ℝ)) • (WithLp.ofLp (sgnVec h)) ∨
          (radialEpideriv f 0 h).toReal =
            (1 / (2 : ℝ)) * (∑ i : Fin 2, v i * sgnVec h i) - c + (1 / 2 : ℝ)) := by
  intro f h
  let g : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun x ↦ 4 * x 1
  have hglip : LipschitzWith 4 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    dsimp only [g]
    rw [Real.dist_eq, dist_eq_norm, show 4 * x 1 - 4 * y 1 = 4 * (x - y) 1 by
      simp [PiLp.sub_apply]; ring, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 1) (x - y) 1) (by norm_num)
  have hderiv : ∀ w : PiLp 1 (fun _ : Fin 2 ↦ ℝ),
      radialEpideriv f 0 w = ((g w : ℝ) : EReal) := by
    intro w
    have hq := radialEpideriv_eq_iInf_of_lipschitz hglip 0 w
    have hterm : ∀ t : {t : ℝ // 0 < t},
        (((g (0 + t.1 • w) - g 0) / t.1 : ℝ) : EReal) = ((g w : ℝ) : EReal) := fun ⟨t, ht⟩ ↦ by
      congr 1
      dsimp only [g]
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_zero, sub_zero]
      field_simp [ht.ne']
    simpa only [f, g, hterm, iInf_const] using hq
  have hf_rad : IsRadiallyEpidifferentiableAt f 0 :=
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun w ↦ by
      rw [hderiv w]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩
  have hh_norm : ‖h‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have h0 : h 0 = 1 / 4 := rfl
    have h1 : h 1 = 3 / 4 := by dsimp only [h]; simp
    rw [h0, h1]
    norm_num
  have hh_ne : ∀ i : Fin 2, h i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [h]
  have hh_val : radialEpideriv f 0 h = (3 : EReal) := by
    rw [hderiv h]
    congr 1
    dsimp only [g, h]
    simp
    norm_num
  refine ⟨hf_rad, hh_norm, hh_ne, hh_val, ?_⟩
  rintro ⟨v, c, hv_mem, hv_eq⟩
  rw [mem_weakSubdiff_coe_iff] at hv_mem
  have hv0 : v 0 ≤ c := by
    let e₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := PiLp.single 1 0 1
    have hpt := hv_mem.2 e₀
    have h0 : e₀ 0 = 1 := PiLp.single_eq_same 1 0 1
    have h1 : e₀ 1 = 0 := PiLp.single_eq_of_ne 1 (by decide) 1
    have hn : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp [h0, h1]
    simp only [l1Dual_apply, Fin.sum_univ_two, PiLp.zero_apply, mul_zero, sub_zero, zero_add] at hpt
    rw [h0, h1, hn] at hpt
    linarith
  have hv1 : v 1 ≤ c + 4 := by
    let e₁ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := PiLp.single 1 1 1
    have hpt := hv_mem.2 e₁
    have h0 : e₁ 0 = 0 := PiLp.single_eq_of_ne 1 (by decide) 1
    have h1 : e₁ 1 = 1 := PiLp.single_eq_same 1 1 1
    have hn : ‖e₁‖ = 1 := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp [h0, h1]
    simp only [l1Dual_apply, Fin.sum_univ_two, PiLp.zero_apply, mul_zero, sub_zero, zero_add] at hpt
    rw [h0, h1, hn] at hpt
    linarith
  have hs0 : sgnVec h 0 = 1 := by simp [sgnVec_apply, h]
  have hs1 : sgnVec h 1 = 1 := by simp only [sgnVec_apply, h]; split_ifs <;> norm_num at *
  rw [hh_val] at hv_eq
  change v = (c + 3 - 1 / 2) • WithLp.ofLp (sgnVec h) ∨
    3 = 1 / 2 * ∑ i, v i * sgnVec h i - c + 1 / 2 at hv_eq
  rcases hv_eq with hvec | hval
  · have hv0_eq : v 0 = c + 3 - 1 / 2 := by
      have h0 := congrFun hvec 0
      change v 0 = (c + 3 - 1 / 2) * sgnVec h 0 at h0
      simpa only [hs0, mul_one] using h0
    have hv1_eq : v 1 = c + 3 - 1 / 2 := by
      have h1 := congrFun hvec 1
      change v 1 = (c + 3 - 1 / 2) * sgnVec h 1 at h1
      simpa only [hs1, mul_one] using h1
    linarith
  · rw [Fin.sum_univ_two, hs0, hs1, mul_one, mul_one] at hval
    linarith

/-- Counterexample in dimension `2` showing that face minimality cannot be omitted from the
$\ell_1$-norm computation formula: on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, the linear functional
`f x = 4 * x 1` is radially epidifferentiable at `0`, `h = (1 / 4, 3 / 4)` satisfies `h ≠ 0`,
`‖h‖ = 1`, and `∀ i, h i ≠ 0`, with `radialEpideriv ... 0 h = 3`, yet for `ε = 1 / 2` no weak
subgradient `(l1Dual v, c) ∈ weakSubdiff ... 0` satisfies either $\ell_1$ formula. -/
theorem disproof_computing_weak_subgradients_l1_fin_two :
    let f : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun x ↦ 4 * x 1
    let h : PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
      WithLp.toLp 1 (fun i : Fin 2 ↦ if i = 0 then (1 / 4 : ℝ) else 3 / 4)
    IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) 0 ∧
      h ≠ 0 ∧ ‖h‖ = 1 ∧ (∀ i : Fin 2, h i ≠ 0) ∧
      radialEpideriv (fun z ↦ (f z : EReal)) 0 h = (3 : EReal) ∧
      ¬ ∃ (v : Fin 2 → ℝ) (c : ℝ),
        (l1Dual v, c) ∈ weakSubdiff (fun z ↦ (f z : EReal)) 0 ∧
        (v = (c + (radialEpideriv (fun z ↦ (f z : EReal)) 0 h).toReal - (1 / 2 : ℝ)) •
            (WithLp.ofLp (sgnVec h)) ∨
          (radialEpideriv (fun z ↦ (f z : EReal)) 0 h).toReal =
            (1 / (2 : ℝ)) * (∑ i : Fin 2, v i * sgnVec h i) - c + (1 / 2 : ℝ)) := by
  intro f h
  rcases not_exists_mem_l1WeakSubdiff_linear_fin2 with
    ⟨hf_rad, hh_norm, hh_ne, hh_val, hnot⟩
  exact ⟨hf_rad, norm_ne_zero_iff.mp (by rw [hh_norm]; exact one_ne_zero),
    hh_norm, hh_ne, hh_val, hnot⟩

/-- Counterexample in dimension `1` showing that the unit-norm hypothesis `‖h‖ = 1` cannot be
dropped from the $\ell_1$-norm computation formula: for `f x = x 0` on
`PiLp 1 (fun _ : Fin 1 ↦ ℝ)` at `x₀ = 0`, `h = 2` satisfies `h ≠ 0` and `∀ i, h i ≠ 0`, yet for
`ε = 1 / 2` no weak subgradient `(l1Dual v, c) ∈ weakSubdiff ... 0` satisfies either $\ell_1$
formula. -/
theorem disproof_computing_weak_subgradients_l1_unnormalized_fin_one :
    let f : PiLp 1 (fun _ : Fin 1 ↦ ℝ) → ℝ := fun x ↦ x 0
    let h : PiLp 1 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 1 (fun _ : Fin 1 ↦ (2 : ℝ))
    IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) 0 ∧
      h ≠ 0 ∧ (∀ i : Fin 1, h i ≠ 0) ∧
      radialEpideriv (fun z ↦ (f z : EReal)) 0 h = (2 : EReal) ∧
      ¬ ∃ (v : Fin 1 → ℝ) (c : ℝ),
        (l1Dual v, c) ∈ weakSubdiff (fun z ↦ (f z : EReal)) 0 ∧
        (v = (c + (radialEpideriv (fun z ↦ (f z : EReal)) 0 h).toReal - (1 / 2 : ℝ)) •
            (WithLp.ofLp (sgnVec h)) ∨
          (radialEpideriv (fun z ↦ (f z : EReal)) 0 h).toReal =
            (∑ i : Fin 1, v i * sgnVec h i) - c + (1 / 2 : ℝ)) := by
  intro f h
  have hlip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [f, Real.dist_eq, dist_eq_norm, PiLp.sub_apply] using
      PiLp.norm_apply_le (p := 1) (x - y) 0
  have hderiv : ∀ w : PiLp 1 (fun _ : Fin 1 ↦ ℝ),
      radialEpideriv (fun z ↦ (f z : EReal)) 0 w = ((f w : ℝ) : EReal) := fun w ↦ by
    rw [radialEpideriv_eq_iInf_of_lipschitz hlip 0 w]
    have hterm : ∀ t : {t : ℝ // 0 < t},
        (((f (0 + t.1 • w) - f 0) / t.1 : ℝ) : EReal) = ((f w : ℝ) : EReal) := fun ⟨t, ht⟩ ↦ by
      congr 1
      dsimp only [f]
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero]
      field_simp [ht.ne']
    simp only [hterm, iInf_const]
  have hf_rad : IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) 0 :=
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun w ↦ by
      rw [hderiv w]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩
  have hh_val : radialEpideriv (fun z ↦ (f z : EReal)) 0 h = (2 : EReal) := by
    rw [hderiv h]
    rfl
  have hh_ne : ∀ i : Fin 1, h i ≠ 0 := fun _ ↦ by norm_num [h]
  have hh_nz : h ≠ 0 := fun hz ↦ hh_ne 0 (by rw [hz]; rfl)
  refine ⟨hf_rad, hh_nz, hh_ne, hh_val, ?_⟩
  rintro ⟨v, c, hv_mem, hv_eq⟩
  rw [mem_weakSubdiff_coe_iff] at hv_mem
  have hv0 : v 0 ≤ c + 1 := by
    let e₀ : PiLp 1 (fun _ : Fin 1 ↦ ℝ) := PiLp.single 1 0 1
    have hpt := hv_mem.2 e₀
    have he0 : e₀ 0 = 1 := PiLp.single_eq_same 1 0 1
    have hne0 : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L1]; simp [e₀]
    simp only [f, l1Dual_apply, Fin.sum_univ_one, PiLp.zero_apply, sub_zero, zero_add] at hpt
    rw [he0, hne0] at hpt
    linarith
  have hs0 : sgnVec h 0 = 1 := by
    simp only [sgnVec_apply, h]
    norm_num
  rw [hh_val] at hv_eq
  change v = (c + 2 - 1 / 2) • WithLp.ofLp (sgnVec h) ∨
    2 = (∑ i : Fin 1, v i * sgnVec h i) - c + 1 / 2 at hv_eq
  rcases hv_eq with hvec | hval
  · have hv0_eq : v 0 = c + 2 - 1 / 2 := by
      have h0 := congrFun hvec 0
      change v 0 = (c + 2 - 1 / 2) * sgnVec h 0 at h0
      simpa only [hs0, mul_one] using h0
    linarith
  · rw [Fin.sum_univ_one, hs0, mul_one] at hval
    linarith

end L1Sharpness

/-! ### Worked Piecewise Example at `x₀ = 1` -/

section Example3Weak

/-- Value and radial epiderivative formula for `ex3Fun` at `x₀ = 1`. -/
theorem ex3Fun_at_one_formula (h : ℝ) :
    ex3Fun 1 = 3 ∧
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 1 h =
        if 0 < h then (h : EReal) else if h < 0 then ((3 * h / 2 : ℝ) : EReal) else 0 := by
  refine ⟨by rw [ex3Fun_gt_zero zero_lt_one]; norm_num, ?_⟩
  rcases radialEpideriv_ex3Fun 1 h with
    ⟨_, _, _, _, _, _, _, _, _, _, hpos, hneg, _, _, hzero⟩
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · have hnot : ¬ (0 < h) := not_lt.mpr hh.le
    simp only [hnot, ↓reduceIte, hh]
    exact hneg ⟨rfl, hh⟩
  · simp only [lt_irrefl, ↓reduceIte]
    exact hzero rfl
  · simp only [hh, ↓reduceIte]
    exact hpos ⟨rfl, hh⟩

private lemma radialEpideriv_ex3Fun_one_neg_one :
    radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 1 (-1) = ((-3 / 2 : ℝ) : EReal) := by
  rw [(ex3Fun_at_one_formula (-1)).2]
  have hnot : ¬ (0 < (-1 : ℝ)) := by norm_num
  have hneg : (-1 : ℝ) < 0 := by norm_num
  simp only [hnot, ↓reduceIte, hneg]
  congr 1
  norm_num

/-- Exact characterization of the weak subdifferential of `ex3Fun` at `x₀ = 1` via
`innerWeakSubdiff_radialEpideriv_zero_eq` and `radialEpideriv_ex3Fun`. -/
theorem innerWeakSubdiff_ex3Fun_one :
    innerWeakSubdiff (fun z ↦ (ex3Fun z : EReal)) 1 =
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ -p.2 + 3 / 2 ≤ p.1 ∧ p.1 ≤ p.2 + 1} := by
  rw [← innerWeakSubdiff_radialEpideriv_zero_eq]
  ext ⟨v, c⟩
  have h0 : radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 1 0 = 0 := by
    simpa using (ex3Fun_at_one_formula 0).2
  rw [mem_innerWeakSubdiff_iff, mem_ofPred_eq]
  simp only [h0, ne_eq, EReal.zero_ne_bot, EReal.zero_ne_top, not_false_eq_true, true_and,
    EReal.toReal_zero, zero_add, sub_zero]
  constructor
  · rintro ⟨hc, hle⟩
    refine ⟨hc, ?_, ?_⟩
    · have hm := hle (-1)
      rw [radialEpideriv_ex3Fun_one_neg_one, EReal.coe_le_coe_iff, RCLike.inner_apply,
        conj_trivial, Real.norm_eq_abs, abs_neg, abs_one, mul_one] at hm
      linarith
    · have hp := hle 1
      have hrad := (ex3Fun_at_one_formula 1).2
      norm_num at hrad
      rw [hrad, ← EReal.coe_one, EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, abs_one, mul_one] at hp
      linarith
  · rintro ⟨hc, hlow, hhigh⟩
    refine ⟨hc, fun h ↦ ?_⟩
    rw [(ex3Fun_at_one_formula h).2]
    rcases lt_trichotomy h 0 with hh | rfl | hh
    · have hnot : ¬ (0 < h) := not_lt.mpr hh.le
      simp only [hnot, ↓reduceIte, hh]
      rw [EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, abs_of_neg hh]
      nlinarith
    · simp
    · simp only [hh, ↓reduceIte]
      rw [EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, abs_of_pos hh]
      nlinarith

/-- Disproof of the `-c - 3 / 2` sign discrepancy for `ex3Fun` at `x₀ = 1`: `(0, 0)` satisfies
`0 ≤ c` and `-c - 3 / 2 ≤ v ≤ c + 1`, yet `ex3Fun (-1) = 0 < 3 = ex3Fun 1` and
`(0, 0) ∉ innerWeakSubdiff (fun z ↦ (ex3Fun z : EReal)) 1`. -/
theorem ex3Fun_weakSubdiff_discrepancy_zero :
    (0 : ℝ) ≤ 0 ∧ (-(0 : ℝ) - 3 / 2 ≤ 0 ∧ (0 : ℝ) ≤ 0 + 1) ∧
      ex3Fun (-1) = 0 ∧ ex3Fun 1 = 3 ∧
      ((0 : ℝ), (0 : ℝ)) ∉ innerWeakSubdiff (fun z ↦ (ex3Fun z : EReal)) 1 := by
  refine ⟨le_rfl, ⟨by norm_num, by norm_num⟩, ?_, (ex3Fun_at_one_formula 0).1, ?_⟩
  · rw [ex3Fun_le_zero (by norm_num)]
    norm_num
  · rw [innerWeakSubdiff_ex3Fun_one]
    norm_num

/-- Constructive weak-subgradient family for `ex3Fun` at `x₀ = 1` obtained from `h = -1` and
`ε = 1 / 2`: `(-c + 2, c) ∈ innerWeakSubdiff (fun z ↦ (ex3Fun z : EReal)) 1` iff `1 / 2 ≤ c`. -/
theorem ex3Fun_weakSubdiff_neg_one_half (c : ℝ) :
    ((-c + 2 : ℝ), c) ∈ innerWeakSubdiff (fun z ↦ (ex3Fun z : EReal)) 1 ↔ 1 / 2 ≤ c := by
  rw [innerWeakSubdiff_ex3Fun_one, mem_ofPred_eq]
  constructor
  · intro ⟨_, _, hle⟩
    linarith
  · intro hc
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Explicit computation at `x₀ = 1`, `h = -1`, `ε = 1 / 2`:
`radialEpideriv ... 1 (-1) = -3 / 2`, the multiplier formula evaluates to `-c + 2`, and
`(-c + 2, c)` belongs to `innerWeakSubdiff ... 1` whenever `1 / 2 ≤ c`. -/
theorem ex3Fun_weakSubdiff_neg_one_half_formula (c : ℝ) :
    radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 1 (-1) = ((-3 / 2 : ℝ) : EReal) ∧
      (c + (radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 1 (-1)).toReal - (1 / 2 : ℝ)) •
          (-1 : ℝ) = -c + 2 ∧
      (1 / 2 ≤ c → ((-c + 2 : ℝ), c) ∈ innerWeakSubdiff (fun z ↦ (ex3Fun z : EReal)) 1) := by
  refine ⟨radialEpideriv_ex3Fun_one_neg_one, ?_, (ex3Fun_weakSubdiff_neg_one_half c).mpr⟩
  rw [radialEpideriv_ex3Fun_one_neg_one, EReal.toReal_coe, smul_eq_mul]
  ring

end Example3Weak

end Papers.arxiv_2209_02118
