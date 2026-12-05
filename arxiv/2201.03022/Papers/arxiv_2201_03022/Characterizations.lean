module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subaru Nomoto, Hiraku Nozawa, "Generalized
   Bishop frames on curves on E^4", arXiv:2201.03022 (v1), https://arxiv.org/abs/2201.03022.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03022.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Characterizations of Types C and D and Separating Regular Curve Examples

Geometric characterizations and separating regular curve examples for generalized Bishop frames of
Types C and D in $\mathbb{R}^4$ from Section 2 of Nomoto–Nozawa (`arXiv:2201.03022v1`):

1. Characterization of Type D frames via smooth unit normal fields parallel to $T'_\gamma$
   (Proposition 2.1) and immediate consequences for Type F and $2$-regular curves
   (Corollaries 2.3 and 2.4).
2. Explicit regular and unit-speed curves admitting a Type C frame (via hyperplane containment)
   but no Type D frame (Example 2.2, establishing the first half of Theorem 1.2).
3. Characterization of Type C frames via associated curves admitting Type F frames
   (Proposition 2.5), the affine hyperplane corollary, and the explicit constant-curvature
   Type C curve $\gamma(s)$ with coefficient matrix `typeCMatrix 2 1 1` (whose tangent vector is
   row `0`, not column `0`, of $\exp(s X)$).

## Main declarations

- `Papers.arxiv_2201_03022.admitsTypeDFrameOn_iff_exists_unitNormal`,
  `Papers.arxiv_2201_03022.admitsTypeDFrame_iff_exists_unitNormal`,
  `Papers.arxiv_2201_03022.AdmitsTypeFFrameOn.admitsTypeDFrameOn`,
  `Papers.arxiv_2201_03022.IsTwoRegularCurveOn.admitsTypeDFrameOn`.
- `Papers.arxiv_2201_03022.nonTypeDExampleCurve`,
  `Papers.arxiv_2201_03022.isRegularCurve_nonTypeDExampleCurve`,
  `Papers.arxiv_2201_03022.admitsTypeCFrame_nonTypeDExampleCurve`,
  `Papers.arxiv_2201_03022.not_admitsTypeDFrame_nonTypeDExampleCurve`,
  `Papers.arxiv_2201_03022.exists_regularCurve_admitsTypeC_not_admitsTypeD`,
  `Papers.arxiv_2201_03022.exists_arcLengthCurve_admitsTypeC_not_admitsTypeD`.
- `Papers.arxiv_2201_03022.admitsTypeCFrameOn_iff_exists_unitNormal_typeFFrame`,
  `Papers.arxiv_2201_03022.admitsTypeCFrameOn_of_mem_hyperplane`,
  `Papers.arxiv_2201_03022.constCurvTypeCCurve`,
  `Papers.arxiv_2201_03022.frameRow_exp_constCurvTypeC_zero`,
  `Papers.arxiv_2201_03022.col_zero_exp_constCurvTypeC_ne_deriv`,
  `Papers.arxiv_2201_03022.admitsTypeCFrame_constCurvTypeCCurve`.

## Source correspondence

- Proposition 2.1, Corollaries 2.3–2.4:
  `admitsTypeDFrameOn_iff_exists_unitNormal`, `AdmitsTypeFFrameOn.admitsTypeDFrameOn`,
  `IsTwoRegularCurveOn.admitsTypeDFrameOn`.
- Example 2.2 & Theorem 1.2 (, first half):
  `nonTypeDExampleCurve`, `admitsTypeCFrame_nonTypeDExampleCurve`,
  `not_admitsTypeDFrame_nonTypeDExampleCurve`, `exists_regularCurve_admitsTypeC_not_admitsTypeD`,
  `exists_arcLengthCurve_admitsTypeC_not_admitsTypeD`.
- Proposition 2.5, hyperplane corollary, constant-curvature Type C curve:
  `admitsTypeCFrameOn_iff_exists_unitNormal_typeFFrame`, `admitsTypeCFrameOn_of_mem_hyperplane`,
  `constCurvTypeCCurve`, `admitsTypeCFrame_constCurvTypeCCurve`, `frameRow_exp_constCurvTypeC_zero`,
  `col_zero_exp_constCurvTypeC_ne_deriv`.

## Formalization Notes

- Section 2 (`main.tex`, line 555): the prose states that the
  tangent vector of the constant-curvature Type C curve $\gamma(s)$ is the first column vector of
  $\exp(s X)$, whereas under the row-frame convention $Z' = X Z$ it is row `0`
  (`frameRow_exp_constCurvTypeC_zero`) and not column `0` (`col_zero_exp_constCurvTypeC_ne_deriv`).
-/

public section

namespace Papers.arxiv_2201_03022

open InnerProductGeometry Matrix Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

/-! ### Shared $4 \times 4$ permutation and Bishop-matrix helpers -/

section InternalMatrixHelpers

private def permMat4 (π : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if j = π i then 1 else 0

private lemma permMat4_mul_apply (π : Equiv.Perm (Fin 4)) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (i j : Fin 4) : (permMat4 π * A) i j = A (π i) j := by simp [permMat4, Matrix.mul_apply]

private lemma permMat4_mem_orthogonalGroup (π : Equiv.Perm (Fin 4)) :
    permMat4 π ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat4, Matrix.of_apply,
    Matrix.one_apply]
  have hsing : ∀ k : Fin 4,
      (if k = π i then (1 : ℝ) else 0) * (if k = π j then 1 else 0) =
        if k = π i ∧ i = j then 1 else 0 := fun k ↦ by
    by_cases hki : k = π i <;> by_cases hkj : k = π j
    · subst hki; have hij : i = j := π.injective hkj; simp [hij]
    · simp [hki, show i ≠ j from fun h ↦ hkj (h ▸ hki)]
    · simp [hki]
    · simp [hki]
  simp_rw [hsing]; by_cases hij : i = j <;> simp [hij]

private lemma permMat4_transpose_mul_self (π : Equiv.Perm (Fin 4)) :
    (permMat4 π)ᵀ * permMat4 π = 1 := by
  have h := permMat4_mem_orthogonalGroup π; rwa [Matrix.mem_orthogonalGroup_iff'] at h

private lemma permMat4_mul_transpose_conj (π : Equiv.Perm (Fin 4))
    (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (permMat4 π * A * (permMat4 π)ᵀ) i j = A (π i) (π j) := by
  rw [Matrix.mul_assoc, permMat4_mul_apply]
  have htr : (A * (permMat4 π)ᵀ) (π i) j = (permMat4 π * Aᵀ) j (π i) := by
    change ((A * (permMat4 π)ᵀ)ᵀ) j (π i) = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr, permMat4_mul_apply, Matrix.transpose_apply]

private lemma hasFrameCoeffMatrixOn_permMat4_mul {Z X : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {I : Set ℝ} (π : Equiv.Perm (Fin 4)) (hX : HasFrameCoeffMatrixOn Z X I) :
    HasFrameCoeffMatrixOn (fun s ↦ permMat4 π * Z s)
      (fun s ↦ permMat4 π * X s * (permMat4 π)ᵀ) I := by
  refine ⟨(contDiffOn_const.mul hX.1).mul contDiffOn_const, fun s hs ↦ ?_⟩
  refine ((hasDerivAt_const s (permMat4 π)).mul (hX.2 s hs)).congr_deriv ?_
  simp only [zero_mul, zero_add]
  calc permMat4 π * (X s * Z s)
      = (permMat4 π * X s * (permMat4 π)ᵀ) * (permMat4 π * Z s) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (permMat4 π)ᵀ, permMat4_transpose_mul_self, Matrix.one_mul]

private lemma bishopMatrix_mul_row_succ (b : Fin 3 → ℝ) (B : Matrix (Fin 4) (Fin 4) ℝ)
    (i : Fin 3) : frameRow (bishopMatrix b * B) i.succ = -b i • frameRow B 0 := by
  ext j; simp [frameRow_apply, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma bishopMatrix4_eq (b : Fin 3 → ℝ) :
    bishopMatrix b =
      Matrix.of ![![0, b 0, b 1, b 2], ![-b 0, 0, 0, 0], ![-b 1, 0, 0, 0], ![-b 2, 0, 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bishopMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> rfl

private lemma swap01_apply : ∀ i : Fin 4, Equiv.swap (0 : Fin 4) 1 i = ![1, 0, 2, 3] i := by
  decide
private lemma swap02_apply : ∀ i : Fin 4, Equiv.swap (0 : Fin 4) 2 i = ![2, 1, 0, 3] i := by
  decide
private lemma liftSwap01_apply :
    ∀ i : Fin 4, liftNormalPerm (Equiv.swap (0 : Fin 3) 1) i = ![0, 2, 1, 3] i := by
  decide
private lemma liftSwap12_apply :
    ∀ i : Fin 4, liftNormalPerm (Equiv.swap (1 : Fin 3) 2) i = ![0, 1, 3, 2] i := by
  decide

private lemma hasDerivAt_euclidean_coord {f : ℝ → EuclideanSpace ℝ (Fin 4)}
    {v : EuclideanSpace ℝ (Fin 4)} {s : ℝ} :
    HasDerivAt f v s ↔ ∀ j : Fin 4, HasDerivAt (fun t ↦ (f t).ofLp j) (v.ofLp j) s := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun j ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) j ∘L
      ContinuousLinearMap.toSpanSingleton ℝ v =
      ContinuousLinearMap.toSpanSingleton ℝ (v.ofLp j) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

end InternalMatrixHelpers

/-! ### Characterization of Type D frames and consequences -/

section TypeDCharacterization

/-- A regular curve `γ` on a nonempty open connected interval `I ⊆ ℝ` admits a frame of Type D on
`I` if and only if there exist a smooth unit normal vector field `D₁` and a smooth function `d₁`
on `I` such that `deriv (curveTangent γ) s = d₁ s • D₁ s` for all `s ∈ I`. -/
theorem admitsTypeDFrameOn_iff_exists_unitNormal {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {γ : ℝ → EuclideanSpace ℝ (Fin 4)} (hγ : IsRegularCurveOn γ I) :
    AdmitsTypeDFrameOn γ I ↔
      ∃ (D₁ : ℝ → EuclideanSpace ℝ (Fin 4)) (d₁ : ℝ → ℝ),
        ContDiffOn ℝ ∞ D₁ I ∧ ContDiffOn ℝ ∞ d₁ I ∧
        (∀ s ∈ I, ‖D₁ s‖ = 1) ∧ (∀ s ∈ I, ⟪curveTangent γ s, D₁ s⟫ = 0) ∧
        ∀ s ∈ I, deriv (curveTangent γ) s = d₁ s • D₁ s := by
  constructor
  · intro hD
    obtain ⟨Z, x₁, x₂, x₃, hStd⟩ := admitsTypeDFrameOn_iff_exists_isStdTypeDFrameOn.mp hD
    refine ⟨fun s ↦ frameRow (Z s) 1, x₁, contDiffOn_frameRow hStd.1.1 1, hStd.2.1,
      fun s hs ↦ norm_frameRow_eq_one (hStd.1.2.1 s hs) 1, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rw [← hStd.1.2.2 s hs]
      simpa using inner_frameRow_eq_ite (hStd.1.2.1 s hs) 0 1
    · rw [deriv_curveTangent_eq_frameRow_mul hI_open hStd.1 hStd.2.2.2.2 hs]
      ext j; simp [Matrix.mul_apply, Fin.sum_univ_four]
  · rintro ⟨D₁, d₁, hD₁_smooth, _, hD₁_unit, hD₁_orth, hT'_eq⟩
    obtain ⟨s₀, hs₀⟩ := hI_conn.nonempty
    obtain ⟨δ, hδ_arc, hδ_tan⟩ :=
      exists_arcLength_curve_with_tangent hI_open hI_conn hD₁_smooth hD₁_unit
    obtain ⟨B₀, hB₀_orth, hB₀_row0, hB₀_row1⟩ :=
      exists_orthogonal_with_two_rows 1 (by decide) (hD₁_unit s₀ hs₀)
        (norm_curveTangent (hγ.2 s₀ hs₀)) (by rw [real_inner_comm]; exact hD₁_orth s₀ hs₀)
    obtain ⟨B, b, hB, hBs₀⟩ :=
      exists_isBishopFrameOn_with_init hI_open hI_conn hδ_arc.isRegularCurveOn hs₀ hB₀_orth
        (by rw [hδ_tan s₀ hs₀, hB₀_row0])
    have hT_smooth : ContDiffOn ℝ ∞ (curveTangent γ) I := contDiffOn_curveTangent4 hI_open hγ
    let c₁ : ℝ → ℝ := fun s ↦ ⟪curveTangent γ s, frameRow (B s) 1⟫
    have hc₁_deriv : ∀ s ∈ I, HasDerivAt c₁ 0 s := fun s hs ↦ by
      have hTd := ((hT_smooth.contDiffAt (hI_open.mem_nhds hs)).differentiableAt
        (by simp)).hasDerivAt
      have hBd : HasDerivAt (fun r ↦ frameRow (B r) 1) (frameRow (bishopMatrix (b s) * B s) 1) s :=
        hasDerivAt_frameRow_iff.mpr fun j ↦ hasDerivAt_matrix_iff_entrywise.mp (hB.2.2.2 s hs) 1 j
      refine (hTd.inner ℝ hBd).congr_deriv ?_
      have hB1' : frameRow (bishopMatrix (b s) * B s) 1 = -b s 0 • D₁ s := by
        rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, bishopMatrix_mul_row_succ,
          hB.1.2.2 s hs, hδ_tan s hs]
      rw [hT'_eq s hs, hB1', real_inner_smul_left, real_inner_smul_right]
      have horth_B1 : ⟪D₁ s, frameRow (B s) 1⟫ = 0 := by
        rw [← hδ_tan s hs, ← hB.1.2.2 s hs]
        simpa using inner_frameRow_eq_ite (hB.1.2.1 s hs) 0 1
      rw [horth_B1, hD₁_orth s hs, mul_zero, mul_zero, add_zero]
    have hB1_eq_T : ∀ s ∈ I, frameRow (B s) 1 = curveTangent γ s := fun s hs ↦ by
      have hc₁_const := hasDerivAt_const_from_zero hI_open hI_conn hc₁_deriv hs₀ hs
      have hc₁_0 : c₁ s₀ = 1 := by
        dsimp only [c₁]; rw [hBs₀, hB₀_row1, real_inner_self_eq_norm_sq,
          norm_curveTangent (hγ.2 s₀ hs₀), one_pow]
      have hcomm : ⟪frameRow (B s) 1, curveTangent γ s⟫ = c₁ s := real_inner_comm _ _
      have hsq : ‖frameRow (B s) 1 - curveTangent γ s‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_frameRow_eq_one (hB.1.2.1 s hs) 1,
          norm_curveTangent (hγ.2 s hs), hcomm, hc₁_const, hc₁_0]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    let π : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have hZ_frame : IsCurveFrameOn γ (fun s ↦ permMat4 π * B s) I := by
      refine ⟨contDiffOn_const.mul hB.1.1, fun s hs ↦
        Submonoid.mul_mem _ (permMat4_mem_orthogonalGroup π) (hB.1.2.1 s hs), fun s hs ↦ ?_⟩
      rw [← hB1_eq_T s hs]; ext j; dsimp only
      rw [frameRow_apply, permMat4_mul_apply, Equiv.swap_apply_left, frameRow_apply]
    have hconj : (fun s ↦ permMat4 π * bishopMatrix (b s) * (permMat4 π)ᵀ) =
        fun s ↦ typeDMatrix (-b s 0) (b s 1) (b s 2) := funext fun s ↦ by
      ext i j; rw [permMat4_mul_transpose_conj π, swap01_apply i, swap01_apply j, bishopMatrix4_eq]
      fin_cases i <;> fin_cases j <;> simp
    exact admitsTypeDFrameOn_iff_exists_isStdTypeDFrameOn.mpr
      ⟨_, fun s ↦ -b s 0, fun s ↦ b s 1, fun s ↦ b s 2, hZ_frame,
        (contDiffOn_pi.mp hB.2.1 0).neg, contDiffOn_pi.mp hB.2.1 1, contDiffOn_pi.mp hB.2.1 2,
        hconj ▸ hasFrameCoeffMatrixOn_permMat4_mul π hB.2.2⟩

/-- A global regular curve `γ` on `ℝ` admits a frame of Type D if and only if there exist a
smooth unit normal vector field `D₁` and a smooth function `d₁` on `ℝ` such that
`deriv (curveTangent γ) s = d₁ s • D₁ s` for all `s`. -/
theorem admitsTypeDFrame_iff_exists_unitNormal {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : IsRegularCurve γ) :
    AdmitsTypeDFrame γ ↔
      ∃ (D₁ : ℝ → EuclideanSpace ℝ (Fin 4)) (d₁ : ℝ → ℝ),
        ContDiff ℝ ∞ D₁ ∧ ContDiff ℝ ∞ d₁ ∧
        (∀ s, ‖D₁ s‖ = 1) ∧ (∀ s, ⟪curveTangent γ s, D₁ s⟫ = 0) ∧
        ∀ s, deriv (curveTangent γ) s = d₁ s • D₁ s := by
  rw [admitsTypeDFrame_iff]
  simpa [contDiffOn_univ] using
    admitsTypeDFrameOn_iff_exists_unitNormal isOpen_univ isConnected_univ hγ

/-- If a regular curve on a nonempty open connected interval `I` admits a frame of Type F, then it
admits a frame of Type D on `I`. -/
theorem AdmitsTypeFFrameOn.admitsTypeDFrameOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : IsRegularCurveOn γ I) (hF : AdmitsTypeFFrameOn γ I) :
    AdmitsTypeDFrameOn γ I := by
  obtain ⟨Z, f₁, f₂, f₃, hStd⟩ := admitsTypeFFrameOn_iff_exists_isStdTypeFFrameOn.mp hF
  refine (admitsTypeDFrameOn_iff_exists_unitNormal hI_open hI_conn hγ).mpr
    ⟨fun s ↦ frameRow (Z s) 1, f₁, contDiffOn_frameRow hStd.1.1 1, hStd.2.1,
      fun s hs ↦ norm_frameRow_eq_one (hStd.1.2.1 s hs) 1, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [← hStd.1.2.2 s hs]
    simpa using inner_frameRow_eq_ite (hStd.1.2.1 s hs) 0 1
  · rw [deriv_curveTangent_eq_frameRow_mul hI_open hStd.1 hStd.2.2.2.2 hs]
    ext j; simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- If a global regular curve on `ℝ` admits a frame of Type F, then it admits a frame of
Type D. -/
theorem AdmitsTypeFFrame.admitsTypeDFrame {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : IsRegularCurve γ) (hF : AdmitsTypeFFrame γ) : AdmitsTypeDFrame γ :=
  AdmitsTypeFFrameOn.admitsTypeDFrameOn isOpen_univ isConnected_univ hγ hF

/-- Every $2$-regular curve on a nonempty open connected interval `I` admits a frame of Type D on
`I`. -/
theorem IsTwoRegularCurveOn.admitsTypeDFrameOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : IsTwoRegularCurveOn γ I) : AdmitsTypeDFrameOn γ I := by
  have hT_smooth : ContDiffOn ℝ ∞ (curveTangent γ) I := contDiffOn_curveTangent4 hI_open hγ.1
  have hT'_smooth : ContDiffOn ℝ ∞ (deriv (curveTangent γ)) I :=
    hT_smooth.deriv_of_isOpen hI_open (by simp)
  have hnorm_smooth : ContDiffOn ℝ ∞ (fun s ↦ ‖deriv (curveTangent γ) s‖) I := fun s hs ↦
    (hT'_smooth s hs).norm ℝ (hγ.2 s hs)
  let D₁ : ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun s ↦ ‖deriv (curveTangent γ) s‖⁻¹ • deriv (curveTangent γ) s
  have hD₁_smooth : ContDiffOn ℝ ∞ D₁ I :=
    (hnorm_smooth.inv fun s hs ↦ norm_ne_zero_iff.mpr (hγ.2 s hs)).smul hT'_smooth
  have hT_orth : ∀ s ∈ I, ⟪curveTangent γ s, deriv (curveTangent γ) s⟫ = 0 := fun s hs ↦ by
    have hTd := ((hT_smooth.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hev : (fun r ↦ ‖curveTangent γ r‖ ^ 2) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (hI_open.mem_nhds hs) fun r hr ↦ by
        dsimp only; rw [norm_curveTangent (hγ.1.2 r hr), one_pow]
    linarith [hTd.norm_sq.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)]
  refine (admitsTypeDFrameOn_iff_exists_unitNormal hI_open hI_conn hγ.1).mpr
    ⟨D₁, fun s ↦ ‖deriv (curveTangent γ) s‖, hD₁_smooth, hnorm_smooth,
      fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hγ.2 s hs))
  · rw [real_inner_smul_right, hT_orth s hs, mul_zero]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hγ.2 s hs)), one_smul]

/-- Every global $2$-regular curve on `ℝ` admits a frame of Type D. -/
theorem IsTwoRegularCurve.admitsTypeDFrame {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : IsTwoRegularCurve γ) : AdmitsTypeDFrame γ :=
  IsTwoRegularCurveOn.admitsTypeDFrameOn isOpen_univ isConnected_univ hγ

end TypeDCharacterization

/-! ### Characterization of Type C frames, hyperplane corollary, and constant-curvature curve -/

section TypeCCharacterization

private lemma admitsTypeCFrameOn_of_perm_typeF {γ δ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {I : Set ℝ} {W : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (hStd : IsStdTypeFFrameOn δ W f₁ f₂ f₃ I) (π : Equiv.Perm (Fin 4))
    (hrow0 : ∀ s ∈ I, frameRow (permMat4 π * W s) 0 = curveTangent γ s)
    (σ : Equiv.Perm (Fin 3)) (g₁ g₂ g₃ : ℝ → ℝ)
    (hg₁ : ContDiffOn ℝ ∞ g₁ I) (hg₂ : ContDiffOn ℝ ∞ g₂ I) (hg₃ : ContDiffOn ℝ ∞ g₃ I)
    (hconj : ∀ s, normalPermMatrix σ * (permMat4 π * typeFMatrix (f₁ s) (f₂ s) (f₃ s) *
      (permMat4 π)ᵀ) * (normalPermMatrix σ)⁻¹ = typeCMatrix (g₁ s) (g₂ s) (g₃ s)) :
    AdmitsTypeCFrameOn γ I := by
  have hZ_frame : IsCurveFrameOn γ (fun s ↦ permMat4 π * W s) I :=
    ⟨contDiffOn_const.mul hStd.1.1, fun s hs ↦
      Submonoid.mul_mem _ (permMat4_mem_orthogonalGroup π) (hStd.1.2.1 s hs), hrow0⟩
  have hperm_eq := funext hconj
  exact ⟨_, σ, g₁, g₂, g₃, isCurveFrameOn_normalPermMatrix_mul σ hZ_frame, hg₁, hg₂, hg₃,
    hperm_eq ▸ hasFrameCoeffMatrixOn_normalPermMatrix_mul σ
      (hasFrameCoeffMatrixOn_permMat4_mul π hStd.2.2.2.2)⟩

/-- A regular curve `γ` on a nonempty open connected interval `I ⊆ ℝ` admits a frame of Type C on
`I` if and only if there exist a smooth unit normal vector field `Z₀` along `γ` and a regular
curve `δ` on `I` with unit tangent `Z₀` admitting a standard Type F frame on `I` whose rows have
the form `(Z₀, Z₁, T_\gamma, Z₃)` or `(Z₀, T_\gamma, Z₁, Z₃)`. -/
theorem admitsTypeCFrameOn_iff_exists_unitNormal_typeFFrame {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {γ : ℝ → EuclideanSpace ℝ (Fin 4)} (hγ : IsRegularCurveOn γ I) :
    AdmitsTypeCFrameOn γ I ↔
      ∃ Z₀ : ℝ → EuclideanSpace ℝ (Fin 4),
        ContDiffOn ℝ ∞ Z₀ I ∧ (∀ s ∈ I, ‖Z₀ s‖ = 1) ∧
        (∀ s ∈ I, ⟪curveTangent γ s, Z₀ s⟫ = 0) ∧
        ∃ δ : ℝ → EuclideanSpace ℝ (Fin 4),
          IsRegularCurveOn δ I ∧ (∀ s ∈ I, curveTangent δ s = Z₀ s) ∧
          ∃ Z₁ Z₃ : ℝ → EuclideanSpace ℝ (Fin 4), ∃ f₁ f₂ f₃ : ℝ → ℝ,
            IsStdTypeFFrameOn δ (frameOfRows4 Z₀ Z₁ (curveTangent γ) Z₃) f₁ f₂ f₃ I ∨
            IsStdTypeFFrameOn δ (frameOfRows4 Z₀ (curveTangent γ) Z₁ Z₃) f₁ f₂ f₃ I := by
  constructor
  · intro hC
    obtain ⟨Z, x₁, x₂, x₃, hStd⟩ := admitsTypeCFrameOn_iff_exists_isStdTypeCFrameOn.mp hC
    let Z₀ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ frameRow (Z s) 2
    let Z₁ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ frameRow (Z s) 1
    let Z₃ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ frameRow (Z s) 3
    have hZ₀_smooth : ContDiffOn ℝ ∞ Z₀ I := contDiffOn_frameRow hStd.1.1 2
    have hZ₀_unit : ∀ s ∈ I, ‖Z₀ s‖ = 1 := fun s hs ↦ norm_frameRow_eq_one (hStd.1.2.1 s hs) 2
    have hZ₀_orth : ∀ s ∈ I, ⟪curveTangent γ s, Z₀ s⟫ = 0 := fun s hs ↦ by
      rw [← hStd.1.2.2 s hs]; simpa using inner_frameRow_eq_ite (hStd.1.2.1 s hs) 0 2
    obtain ⟨δ, hδ_arc, hδ_tan⟩ :=
      exists_arcLength_curve_with_tangent hI_open hI_conn hZ₀_smooth hZ₀_unit
    let W : ℝ → Matrix (Fin 4) (Fin 4) ℝ := frameOfRows4 Z₀ (curveTangent γ) Z₁ Z₃
    let π : Equiv.Perm (Fin 4) := ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩
    have hπ : ∀ i : Fin 4, π i = ![2, 0, 1, 3] i := fun _ ↦ rfl
    have hW_eq : ∀ s ∈ I, W s = permMat4 π * Z s := fun s hs ↦ by
      ext i j; rw [permMat4_mul_apply, hπ i]
      fin_cases i <;> first | rfl | exact congrFun (congrArg ofLp (hStd.1.2.2 s hs).symm) j
    have hW_smooth : ContDiffOn ℝ ∞ W I :=
      contDiffOn_frameOfRows4 hZ₀_smooth (contDiffOn_curveTangent4 hI_open hγ)
        (contDiffOn_frameRow hStd.1.1 1) (contDiffOn_frameRow hStd.1.1 3)
    have hW_orth : ∀ s ∈ I, W s ∈ Matrix.orthogonalGroup (Fin 4) ℝ := fun s hs ↦
      hW_eq s hs ▸ Submonoid.mul_mem _ (permMat4_mem_orthogonalGroup π) (hStd.1.2.1 s hs)
    have hconj : (fun s ↦ permMat4 π * typeCMatrix (x₁ s) (x₂ s) (x₃ s) * (permMat4 π)ᵀ) =
        fun s ↦ typeFMatrix (-x₂ s) (x₁ s) (x₃ s) := funext fun s ↦ by
      ext i j; rw [permMat4_mul_transpose_conj π, hπ i, hπ j]; fin_cases i <;> fin_cases j <;> simp
    have hPZ_coeff : HasFrameCoeffMatrixOn (fun s ↦ permMat4 π * Z s)
        (fun s ↦ typeFMatrix (-x₂ s) (x₁ s) (x₃ s)) I :=
      hconj ▸ hasFrameCoeffMatrixOn_permMat4_mul π hStd.2.2.2.2
    have hW_coeff : HasFrameCoeffMatrixOn W (fun s ↦ typeFMatrix (-x₂ s) (x₁ s) (x₃ s)) I :=
      ⟨hPZ_coeff.1, fun s hs ↦ ((hPZ_coeff.2 s hs).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hI_open.mem_nhds hs) hW_eq)).congr_deriv
        (by dsimp only; rw [hW_eq s hs])⟩
    exact ⟨Z₀, hZ₀_smooth, hZ₀_unit, hZ₀_orth, δ, hδ_arc.isRegularCurveOn, hδ_tan, Z₁, Z₃,
      fun s ↦ -x₂ s, x₁, x₃, Or.inr ⟨⟨hW_smooth, hW_orth,
        fun s hs ↦ by rw [frameRow_frameOfRows4_zero, hδ_tan s hs]⟩,
        hStd.2.2.1.neg, hStd.2.1, hStd.2.2.2.1, hW_coeff⟩⟩
  · rintro ⟨Z₀, _, _, _, δ, _, _, Z₁, Z₃, f₁, f₂, f₃, hStd | hStd⟩
    · refine admitsTypeCFrameOn_of_perm_typeF hStd (Equiv.swap 0 2)
        (fun s _ ↦ by ext j; rw [frameRow_apply, permMat4_mul_apply]; rfl) (Equiv.swap 1 2)
        (fun s ↦ -f₂ s) f₃ (fun s ↦ -f₁ s) hStd.2.2.1.neg hStd.2.2.2.1 hStd.2.1.neg fun s ↦ by
          ext i j
          rw [normalPermMatrix_conj_apply, permMat4_mul_transpose_conj,
            liftSwap12_apply i, liftSwap12_apply j, swap02_apply, swap02_apply]
          fin_cases i <;> fin_cases j <;> simp
    · refine admitsTypeCFrameOn_of_perm_typeF hStd (Equiv.swap 0 1)
        (fun s _ ↦ by ext j; rw [frameRow_apply, permMat4_mul_apply]; rfl) (Equiv.swap 0 1)
        f₂ (fun s ↦ -f₁ s) f₃ hStd.2.2.1 hStd.2.1.neg hStd.2.2.2.1 fun s ↦ by
          ext i j
          rw [normalPermMatrix_conj_apply, permMat4_mul_transpose_conj,
            liftSwap01_apply i, liftSwap01_apply j, swap01_apply, swap01_apply]
          fin_cases i <;> fin_cases j <;> simp

/-- A global regular curve `γ` on `ℝ` admits a frame of Type C if and only if there exist a smooth
unit normal vector field `Z₀` along `γ` and a regular curve `δ` on `ℝ` with unit tangent `Z₀`
admitting a standard Type F frame whose rows have the form `(Z₀, Z₁, T_\gamma, Z₃)` or
`(Z₀, T_\gamma, Z₁, Z₃)`. -/
theorem admitsTypeCFrame_iff_exists_unitNormal_typeFFrame {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : IsRegularCurve γ) :
    AdmitsTypeCFrame γ ↔
      ∃ Z₀ : ℝ → EuclideanSpace ℝ (Fin 4),
        ContDiff ℝ ∞ Z₀ ∧ (∀ s, ‖Z₀ s‖ = 1) ∧ (∀ s, ⟪curveTangent γ s, Z₀ s⟫ = 0) ∧
        ∃ δ : ℝ → EuclideanSpace ℝ (Fin 4),
          IsRegularCurve δ ∧ (∀ s, curveTangent δ s = Z₀ s) ∧
          ∃ Z₁ Z₃ : ℝ → EuclideanSpace ℝ (Fin 4), ∃ f₁ f₂ f₃ : ℝ → ℝ,
            IsStdTypeFFrame δ (frameOfRows4 Z₀ Z₁ (curveTangent γ) Z₃) f₁ f₂ f₃ ∨
            IsStdTypeFFrame δ (frameOfRows4 Z₀ (curveTangent γ) Z₁ Z₃) f₁ f₂ f₃ := by
  rw [admitsTypeCFrame_iff]
  simpa [contDiffOn_univ] using
    admitsTypeCFrameOn_iff_exists_unitNormal_typeFFrame isOpen_univ isConnected_univ hγ

/-- **Hyperplane corollary**: every regular curve on a nonempty open connected interval `I ⊆ ℝ`
contained in an affine hyperplane of $\mathbb{R}^4$ admits a frame of Type C on `I`. -/
theorem admitsTypeCFrameOn_of_mem_hyperplane {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {γ : ℝ → EuclideanSpace ℝ (Fin 4)} (hγ : IsRegularCurveOn γ I)
    (hhyp : ∃ (n₀ : EuclideanSpace ℝ (Fin 4)) (c : ℝ), ‖n₀‖ = 1 ∧ ∀ s ∈ I, ⟪γ s, n₀⟫ = c) :
    AdmitsTypeCFrameOn γ I := by
  obtain ⟨n₀, c, hn₀_unit, hhyp_eq⟩ := hhyp
  obtain ⟨s₀, hs₀⟩ := hI_conn.nonempty
  have hT_orth : ∀ s ∈ I, ⟪curveTangent γ s, n₀⟫ = 0 := fun s hs ↦ by
    have hγd := ((hγ.1.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hev : (fun r ↦ ⟪γ r, n₀⟫) =ᶠ[𝓝 s] fun _ ↦ c :=
      Filter.eventually_of_mem (hI_open.mem_nhds hs) hhyp_eq
    have h0 := (hγd.inner ℝ (hasDerivAt_const s n₀)).unique
      ((hasDerivAt_const s c).congr_of_eventuallyEq hev)
    simp only [inner_zero_right] at h0
    have h0' : ⟪deriv γ s, n₀⟫ = 0 := by linarith
    rw [curveTangent_def, real_inner_smul_left, h0', mul_zero]
  obtain ⟨B₀, hB₀_orth, hB₀_row0, hB₀_row3⟩ :=
    exists_orthogonal_with_two_rows 3 (by decide) (norm_curveTangent (hγ.2 s₀ hs₀)) hn₀_unit
      (hT_orth s₀ hs₀)
  obtain ⟨B, b, hB, hBs₀⟩ :=
    exists_isBishopFrameOn_with_init hI_open hI_conn hγ hs₀ hB₀_orth hB₀_row0
  have hrow3' : ∀ s ∈ I, frameRow (bishopMatrix (b s) * B s) 3 = -b s 2 • curveTangent γ s :=
    fun s hs ↦ by
      rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, bishopMatrix_mul_row_succ, hB.1.2.2 s hs]
  let g : ℝ → ℝ := fun s ↦ ⟪frameRow (B s) 3, n₀⟫
  have hg_deriv : ∀ s ∈ I, HasDerivAt g 0 s := fun s hs ↦ by
    have hBd : HasDerivAt (fun r ↦ frameRow (B r) 3) (frameRow (bishopMatrix (b s) * B s) 3) s :=
      hasDerivAt_frameRow_iff.mpr fun j ↦ hasDerivAt_matrix_iff_entrywise.mp (hB.2.2.2 s hs) 3 j
    refine (hBd.inner ℝ (hasDerivAt_const s n₀)).congr_deriv ?_
    rw [inner_zero_right, zero_add, hrow3' s hs, real_inner_smul_left, hT_orth s hs, mul_zero]
  have hB3_eq : ∀ s ∈ I, frameRow (B s) 3 = n₀ := fun s hs ↦ by
    have hg_const := hasDerivAt_const_from_zero hI_open hI_conn hg_deriv hs₀ hs
    have hg_0 : g s₀ = 1 := by
      dsimp only [g]; rw [hBs₀, hB₀_row3, real_inner_self_eq_norm_sq, hn₀_unit, one_pow]
    have hsq : ‖frameRow (B s) 3 - n₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_frameRow_eq_one (hB.1.2.1 s hs) 3, hn₀_unit]
      change 1 ^ 2 - 2 * g s + 1 ^ 2 = 0
      rw [hg_const, hg_0]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hb2_zero : ∀ s ∈ I, b s 2 = 0 := fun s hs ↦ by
    have hBd : HasDerivAt (fun r ↦ frameRow (B r) 3) (frameRow (bishopMatrix (b s) * B s) 3) s :=
      hasDerivAt_frameRow_iff.mpr fun j ↦ hasDerivAt_matrix_iff_entrywise.mp (hB.2.2.2 s hs) 3 j
    have hev : (fun r ↦ frameRow (B r) 3) =ᶠ[𝓝 s] fun _ ↦ n₀ :=
      Filter.eventually_of_mem (hI_open.mem_nhds hs) hB3_eq
    have h0 := hBd.unique ((hasDerivAt_const s n₀).congr_of_eventuallyEq hev)
    rw [hrow3' s hs] at h0
    have hn : ‖-b s 2 • curveTangent γ s‖ = 0 := by simp [h0]
    rw [norm_smul, norm_curveTangent (hγ.2 s hs), mul_one, norm_neg, Real.norm_eq_abs,
      abs_eq_zero] at hn
    exact hn
  have hmat_eq : EqOn (fun s ↦ bishopMatrix (b s))
      (fun s ↦ typeCMatrix (b s 0) (b s 1) 0) I := fun s hs ↦ by
    dsimp only; rw [bishopMatrix4_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb2_zero s hs]
  exact admitsTypeCFrameOn_iff_exists_isStdTypeCFrameOn.mpr
    ⟨B, fun s ↦ b s 0, fun s ↦ b s 1, fun _ ↦ 0, hB.1, contDiffOn_pi.mp hB.2.1 0,
      contDiffOn_pi.mp hB.2.1 1, contDiffOn_const, hB.2.2.1.congr fun s hs ↦ (hmat_eq hs).symm,
      fun s hs ↦ by have h := hB.2.2.2 s hs; rwa [hmat_eq hs] at h⟩

/-- Global hyperplane corollary on `ℝ`. -/
theorem admitsTypeCFrame_of_mem_hyperplane {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : IsRegularCurve γ)
    (hhyp : ∃ (n₀ : EuclideanSpace ℝ (Fin 4)) (c : ℝ), ‖n₀‖ = 1 ∧ ∀ s, ⟪γ s, n₀⟫ = c) :
    AdmitsTypeCFrame γ :=
  admitsTypeCFrameOn_of_mem_hyperplane isOpen_univ isConnected_univ hγ (by simpa using hhyp)

/-- Explicit unit-speed curve in $\mathbb{R}^4$ admitting a frame of Type C with constant
coefficient matrix `typeCMatrix 2 1 1`. -/
noncomputable def constCurvTypeCCurve (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![(Real.sin (Real.sqrt 2 * s) * Real.cos s) / Real.sqrt 2,
    (Real.sin s * Real.sin (Real.sqrt 2 * s)) / Real.sqrt 2,
    (-Real.sin s * Real.sin (Real.sqrt 2 * s) -
      Real.sqrt 2 * Real.cos s * Real.cos (Real.sqrt 2 * s)) / Real.sqrt 2,
    (Real.sin (Real.sqrt 2 * s) * Real.cos s -
      Real.sqrt 2 * Real.sin s * Real.cos (Real.sqrt 2 * s)) / Real.sqrt 2]

lemma constCurvTypeCCurve_def (s : ℝ) :
    constCurvTypeCCurve s = toLp 2 ![(Real.sin (Real.sqrt 2 * s) * Real.cos s) / Real.sqrt 2,
      (Real.sin s * Real.sin (Real.sqrt 2 * s)) / Real.sqrt 2,
      (-Real.sin s * Real.sin (Real.sqrt 2 * s) -
        Real.sqrt 2 * Real.cos s * Real.cos (Real.sqrt 2 * s)) / Real.sqrt 2,
      (Real.sin (Real.sqrt 2 * s) * Real.cos s -
        Real.sqrt 2 * Real.sin s * Real.cos (Real.sqrt 2 * s)) / Real.sqrt 2] := by rfl

private noncomputable def cA00 (s : ℝ) : ℝ :=
  Real.cos s * Real.cos (Real.sqrt 2 * s) - Real.sin s * (Real.sin (Real.sqrt 2 * s) / Real.sqrt 2)
private noncomputable def cA01 (s : ℝ) : ℝ :=
  Real.sin s * Real.cos (Real.sqrt 2 * s) + Real.cos s * (Real.sin (Real.sqrt 2 * s) / Real.sqrt 2)
private noncomputable def cA02 (s : ℝ) : ℝ :=
  Real.cos s * (Real.sin (Real.sqrt 2 * s) / Real.sqrt 2)
private noncomputable def cA03 (s : ℝ) : ℝ :=
  Real.sin s * (Real.sin (Real.sqrt 2 * s) / Real.sqrt 2)
private noncomputable def cB00 (s : ℝ) : ℝ :=
  Real.cos s * Real.cos (Real.sqrt 2 * s) + Real.sin s * (Real.sin (Real.sqrt 2 * s) / Real.sqrt 2)
private noncomputable def cB01 (s : ℝ) : ℝ :=
  Real.sin s * Real.cos (Real.sqrt 2 * s) - Real.cos s * (Real.sin (Real.sqrt 2 * s) / Real.sqrt 2)

private noncomputable def constCurvTypeCFrame (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![cA00 s, cA01 s, cA02 s, cA03 s], ![-cA01 s, cA00 s, -cA03 s, cA02 s],
    ![-cA02 s, -cA03 s, cB00 s, cB01 s], ![cA03 s, -cA02 s, -cB01 s, cB00 s]]

private lemma constCurvTypeCCurve_eq_cAux (s : ℝ) :
    constCurvTypeCCurve s = toLp 2 ![cA02 s, cA03 s, -cB00 s, -cB01 s] := by
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  ext i; fin_cases i <;> dsimp [constCurvTypeCCurve, cA02, cA03, cB00, cB01] <;>
    field_simp [hsq2] <;> ring

private lemma hasDerivAt_cAux (s : ℝ) :
    HasDerivAt cA00 (-2 * cA01 s - cA02 s) s ∧ HasDerivAt cA01 (2 * cA00 s - cA03 s) s ∧
      HasDerivAt cA02 (cA00 s) s ∧ HasDerivAt cA03 (cA01 s) s ∧
      HasDerivAt cB00 (-cA02 s) s ∧ HasDerivAt cB01 (-cA03 s) s := by
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc1 : HasDerivAt Real.cos (-Real.sin s) s := Real.hasDerivAt_cos s
  have hs1 : HasDerivAt Real.sin (Real.cos s) s := Real.hasDerivAt_sin s
  have hlin : HasDerivAt (fun t ↦ Real.sqrt 2 * t) (Real.sqrt 2) s := by
    simpa using (hasDerivAt_id s).const_mul (Real.sqrt 2)
  have hc2 : HasDerivAt (fun t ↦ Real.cos (Real.sqrt 2 * t))
      (-Real.sin (Real.sqrt 2 * s) * Real.sqrt 2) s :=
    ((Real.hasDerivAt_cos (Real.sqrt 2 * s)).comp s hlin).congr_deriv (by ring)
  have hs2 : HasDerivAt (fun t ↦ Real.sin (Real.sqrt 2 * t) / Real.sqrt 2)
      (Real.cos (Real.sqrt 2 * s)) s :=
    (((Real.hasDerivAt_sin (Real.sqrt 2 * s)).comp s hlin).div_const (Real.sqrt 2)).congr_deriv
      (by field_simp [hsq2])
  refine ⟨((hc1.mul hc2).sub (hs1.mul hs2)).congr_deriv ?_,
    ((hs1.mul hc2).add (hc1.mul hs2)).congr_deriv ?_,
    (hc1.mul hs2).congr_deriv (by unfold cA00; ring),
    (hs1.mul hs2).congr_deriv (by unfold cA01; ring),
    ((hc1.mul hc2).add (hs1.mul hs2)).congr_deriv ?_,
    ((hs1.mul hc2).sub (hc1.mul hs2)).congr_deriv ?_⟩
  · unfold cA01 cA02; field_simp [hsq2]
    linear_combination -Real.cos s * Real.sin (Real.sqrt 2 * s) * hsq2_sq
  · unfold cA00 cA03; field_simp [hsq2]
    linear_combination -Real.sin s * Real.sin (Real.sqrt 2 * s) * hsq2_sq
  · unfold cA02; field_simp [hsq2]
    linear_combination -Real.cos s * Real.sin (Real.sqrt 2 * s) * hsq2_sq
  · unfold cA03; field_simp [hsq2]
    linear_combination -Real.sin s * Real.sin (Real.sqrt 2 * s) * hsq2_sq

private lemma contDiff_cAux :
    ContDiff ℝ ∞ cA00 ∧ ContDiff ℝ ∞ cA01 ∧ ContDiff ℝ ∞ cA02 ∧
      ContDiff ℝ ∞ cA03 ∧ ContDiff ℝ ∞ cB00 ∧ ContDiff ℝ ∞ cB01 := by
  have hc2 : ContDiff ℝ ∞ (fun t ↦ Real.cos (Real.sqrt 2 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hs2 : ContDiff ℝ ∞ (fun t ↦ Real.sin (Real.sqrt 2 * t) / Real.sqrt 2) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const (Real.sqrt 2)
  exact ⟨(Real.contDiff_cos.mul hc2).sub (Real.contDiff_sin.mul hs2),
    (Real.contDiff_sin.mul hc2).add (Real.contDiff_cos.mul hs2),
    Real.contDiff_cos.mul hs2, Real.contDiff_sin.mul hs2,
    (Real.contDiff_cos.mul hc2).add (Real.contDiff_sin.mul hs2),
    (Real.contDiff_sin.mul hc2).sub (Real.contDiff_cos.mul hs2)⟩

private lemma hasDerivAt_constCurvTypeCCurve (s : ℝ) :
    HasDerivAt constCurvTypeCCurve (frameRow (constCurvTypeCFrame s) 0) s := by
  obtain ⟨_, _, ha02, ha03, hb00, hb01⟩ := hasDerivAt_cAux s
  rw [show constCurvTypeCCurve = fun t ↦ toLp 2 ![cA02 t, cA03 t, -cB00 t, -cB01 t] from
    funext constCurvTypeCCurve_eq_cAux]
  refine hasDerivAt_euclidean_coord.mpr fun j ↦ ?_
  fin_cases j <;> first | exact ha02 | exact ha03 |
    exact hb00.neg.congr_deriv (neg_neg _) | exact hb01.neg.congr_deriv (neg_neg _)

private lemma contDiff_constCurvTypeCCurve : ContDiff ℝ ∞ constCurvTypeCCurve := by
  obtain ⟨_, _, ha02, ha03, hb00, hb01⟩ := contDiff_cAux
  rw [show constCurvTypeCCurve = fun t ↦ toLp 2 ![cA02 t, cA03 t, -cB00 t, -cB01 t] from
    funext constCurvTypeCCurve_eq_cAux]
  refine contDiff_euclidean.mpr fun j ↦ ?_
  fin_cases j <;> first | exact ha02 | exact ha03 | exact hb00.neg | exact hb01.neg

private lemma contDiff_constCurvTypeCFrame : ContDiff ℝ ∞ constCurvTypeCFrame := by
  obtain ⟨ha00, ha01, ha02, ha03, hb00, hb01⟩ := contDiff_cAux
  refine ofMatrix4CLM.contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_)
  fin_cases i <;> fin_cases j <;> dsimp only [constCurvTypeCFrame, Matrix.of_apply] <;>
    first | exact ha00 | exact ha01 | exact ha02 | exact ha03 | exact ha01.neg |
      exact ha03.neg | exact ha02.neg | exact hb00 | exact hb01 | exact hb01.neg

private lemma hasDerivAt_constCurvTypeCFrame (s : ℝ) :
    HasDerivAt constCurvTypeCFrame (typeCMatrix 2 1 1 * constCurvTypeCFrame s) s := by
  obtain ⟨ha00, ha01, ha02, ha03, hb00, hb01⟩ := hasDerivAt_cAux s
  have hrel1 : 2 * (-cA03 s) + cB00 s = cA00 s := by unfold cA03 cB00 cA00; ring
  have hrel2 : 2 * cA02 s + cB01 s = cA01 s := by unfold cA02 cB01 cA01; ring
  have hmul : ∀ i j : Fin 4,
      (typeCMatrix 2 1 1 * constCurvTypeCFrame s) i j =
      ![![-2 * cA01 s - cA02 s, 2 * cA00 s - cA03 s, cA00 s, cA01 s],
        ![-(2 * cA00 s - cA03 s), -2 * cA01 s - cA02 s, -cA01 s, cA00 s],
        ![-cA00 s, -cA01 s, -cA02 s, -cA03 s],
        ![cA01 s, -cA00 s, cA03 s, -cA02 s]] i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, constCurvTypeCFrame]
    all_goals linarith
  refine hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦ ?_
  rw [hmul i j]
  fin_cases i <;> fin_cases j <;>
    first | exact ha00 | exact ha01 | exact ha02 | exact ha03 | exact ha01.neg |
      exact ha03.neg | exact ha02.neg | exact hb00 | exact hb01 |
      exact hb01.neg.congr_deriv (neg_neg _)

private lemma constCurvTypeCFrame_zero : constCurvTypeCFrame 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [constCurvTypeCFrame, cA00, cA01, cA02, cA03, cB00, cB01]

private lemma constCurvTypeCFrame_eq_exp (s : ℝ) :
    constCurvTypeCFrame s = NormedSpace.exp (s • typeCMatrix 2 1 1) :=
  eqOn_of_hasDerivAt_matrix_mul_left isOpen_univ isConnected_univ.isPreconnected
    (continuous_const : Continuous fun _ : ℝ ↦ typeCMatrix 2 1 1).continuousOn
    (fun t _ ↦ hasDerivAt_constCurvTypeCFrame t)
    (fun t _ ↦ hasDerivAt_exp_smul_const' (𝕂 := ℝ) (typeCMatrix 2 1 1) t)
    (mem_univ 0) (by simp [constCurvTypeCFrame_zero]) (mem_univ s)

private lemma constCurvTypeCFrame_mem_orthogonalGroup (s : ℝ) :
    constCurvTypeCFrame s ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  have hZt : ∀ t, HasDerivAt (fun r ↦ (constCurvTypeCFrame r)ᵀ)
      ((typeCMatrix 2 1 1 * constCurvTypeCFrame t)ᵀ) t := fun t ↦
    hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦
      hasDerivAt_matrix_iff_entrywise.mp (hasDerivAt_constCurvTypeCFrame t) j i
  have hd : ∀ t, HasDerivAt (fun r ↦ (constCurvTypeCFrame r)ᵀ * constCurvTypeCFrame r) 0 t :=
    fun t ↦ ((hZt t).mul (hasDerivAt_constCurvTypeCFrame t)).congr_deriv (by
      rw [Matrix.transpose_mul, transpose_typeCMatrix, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc, neg_add_cancel])
  rw [Matrix.mem_orthogonalGroup_iff']
  simpa [constCurvTypeCFrame_zero] using is_const_of_deriv_eq_zero
    (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) s 0

/-- Row `0` of `NormedSpace.exp (s • typeCMatrix 2 1 1)` equals `deriv constCurvTypeCCurve s` for
every `s ∈ ℝ`. -/
theorem frameRow_exp_constCurvTypeC_zero (s : ℝ) :
    frameRow (NormedSpace.exp (s • typeCMatrix 2 1 1)) 0 = deriv constCurvTypeCCurve s := by
  rw [← constCurvTypeCFrame_eq_exp s, (hasDerivAt_constCurvTypeCCurve s).deriv]

/-- Column `0` of `NormedSpace.exp (s • typeCMatrix 2 1 1)` does not agree with
`deriv constCurvTypeCCurve s` for all `s ∈ ℝ` (its coordinate `1` has derivative `-2` at `0`,
whereas `deriv constCurvTypeCCurve` is row `0` and has coordinate `1` derivative `2` at `0`). -/
theorem col_zero_exp_constCurvTypeC_ne_deriv :
    ∃ s : ℝ,
      WithLp.toLp 2 (fun i : Fin 4 ↦ NormedSpace.exp (s • typeCMatrix 2 1 1) i 0) ≠
        deriv constCurvTypeCCurve s := by
  by_contra h
  push Not at h
  have hcA01_zero : ∀ s : ℝ, cA01 s = 0 := fun s ↦ by
    have h1 := congrFun (congrArg ofLp (h s)) 1
    rw [← constCurvTypeCFrame_eq_exp s, (hasDerivAt_constCurvTypeCCurve s).deriv] at h1
    simp only [frameRow_apply, constCurvTypeCFrame, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linarith
  have hd : HasDerivAt cA01 (2 * cA00 0 - cA03 0) 0 := (hasDerivAt_cAux 0).2.1
  have hd0 : HasDerivAt cA01 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hcA01_zero)
  have h20 : 2 * cA00 0 - cA03 0 = 0 := hd.unique hd0
  simp [cA00, cA03] at h20

/-- The curve `constCurvTypeCCurve` is unit-speed on `ℝ`. -/
theorem isArcLengthCurve_constCurvTypeCCurve : IsArcLengthCurve constCurvTypeCCurve := by
  refine isArcLengthCurve_iff.mpr ⟨contDiff_constCurvTypeCCurve, fun s ↦ ?_⟩
  rw [(hasDerivAt_constCurvTypeCCurve s).deriv]
  exact norm_frameRow_eq_one (constCurvTypeCFrame_mem_orthogonalGroup s) 0

/-- The curve `constCurvTypeCCurve` is $2$-regular on `ℝ`. -/
theorem isTwoRegularCurve_constCurvTypeCCurve : IsTwoRegularCurve constCurvTypeCCurve := by
  rw [isTwoRegularCurve_def, isTwoRegularCurveOn_of_isArcLengthCurveOn_iff isOpen_univ
    isArcLengthCurve_constCurvTypeCCurve]
  intro s _ h0
  have hd_row0 : HasDerivAt (fun t ↦ frameRow (constCurvTypeCFrame t) 0)
      (frameRow (typeCMatrix 2 1 1 * constCurvTypeCFrame s) 0) s :=
    hasDerivAt_frameRow_iff.mpr fun j ↦
      hasDerivAt_matrix_iff_entrywise.mp (hasDerivAt_constCurvTypeCFrame s) 0 j
  have hderiv_eq : deriv constCurvTypeCCurve = fun t ↦ frameRow (constCurvTypeCFrame t) 0 :=
    funext fun t ↦ (hasDerivAt_constCurvTypeCCurve t).deriv
  rw [hderiv_eq, hd_row0.deriv] at h0
  have hlin : frameRow (typeCMatrix 2 1 1 * constCurvTypeCFrame s) 0 =
      (2 : ℝ) • frameRow (constCurvTypeCFrame s) 1 + frameRow (constCurvTypeCFrame s) 2 := by
    ext j; simp [Matrix.mul_apply, Fin.sum_univ_four]
  rw [hlin] at h0
  have hnorm1 : ‖frameRow (constCurvTypeCFrame s) 1‖ = 1 :=
    norm_frameRow_eq_one (constCurvTypeCFrame_mem_orthogonalGroup s) 1
  have horth : ⟪frameRow (constCurvTypeCFrame s) 2, frameRow (constCurvTypeCFrame s) 1⟫ = 0 := by
    simpa using inner_frameRow_eq_ite (constCurvTypeCFrame_mem_orthogonalGroup s) 2 1
  have hinner := congrArg (fun v ↦ ⟪v, frameRow (constCurvTypeCFrame s) 1⟫) h0
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm1, one_pow,
    horth, inner_zero_left] at hinner
  linarith

/-- The curve `constCurvTypeCCurve` admits a global frame of Type C on `ℝ`. -/
theorem admitsTypeCFrame_constCurvTypeCCurve : AdmitsTypeCFrame constCurvTypeCCurve := by
  refine admitsTypeCFrame_iff.mpr (admitsTypeCFrameOn_iff_exists_isStdTypeCFrameOn.mpr
    ⟨constCurvTypeCFrame, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 1, ?_,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      fun s _ ↦ hasDerivAt_constCurvTypeCFrame s⟩)
  refine ⟨contDiff_constCurvTypeCFrame.contDiffOn,
    fun s _ ↦ constCurvTypeCFrame_mem_orthogonalGroup s, fun s _ ↦ ?_⟩
  rw [curveTangent_eq_deriv_of_isArcLengthCurveOn isArcLengthCurve_constCurvTypeCCurve
    (mem_univ s), (hasDerivAt_constCurvTypeCCurve s).deriv]

end TypeCCharacterization

/-! ### Example 2.2: Regular curve admitting Type C but not Type D -/

section ExampleNoD

/-- The regular curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ given by $(t, e^{-1/t}, 0, 0)$ for
$t > 0$, $(0, 0, 0, 0)$ for $t = 0$, and $(t, 0, e^{1/t}, 0)$ for $t < 0$. -/
noncomputable def nonTypeDExampleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![t, expNegInvGlue t, expNegInvGlue (-t), 0]

lemma nonTypeDExampleCurve_def (t : ℝ) :
    nonTypeDExampleCurve t = toLp 2 ![t, expNegInvGlue t, expNegInvGlue (-t), 0] := by rfl

private lemma hasDerivAt_expNegInvGlue_deriv_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r ↦ r⁻¹ ^ 2 * expNegInvGlue r)
      (t⁻¹ ^ 4 * (1 - 2 * t) * Real.exp (-t⁻¹)) t := by
  have hev : (fun r ↦ r⁻¹ ^ 2 * expNegInvGlue r) =ᶠ[𝓝 t]
      fun r ↦ r⁻¹ ^ 2 * Real.exp (-r⁻¹) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun r hr ↦ by
      simp [expNegInvGlue, not_le.mpr hr]
  have hd1 : HasDerivAt (fun r : ℝ ↦ r⁻¹ ^ 2) (-2 * t⁻¹ ^ 3) t := by
    refine ((hasDerivAt_inv ht.ne').fun_pow 2).congr_deriv ?_
    push_cast; field_simp [ht.ne']
  have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r⁻¹)) (t⁻¹ ^ 2 * Real.exp (-t⁻¹)) t := by
    refine ((hasDerivAt_inv ht.ne').fun_neg.exp).congr_deriv ?_
    field_simp [ht.ne']
  refine ((hd1.fun_mul hd2).congr_deriv ?_).congr_of_eventuallyEq hev
  field_simp [ht.ne']; ring

private lemma hasDerivAt_nonTypeDExampleCurve (t : ℝ) :
    HasDerivAt nonTypeDExampleCurve
      (toLp 2 ![1, t⁻¹ ^ 2 * expNegInvGlue t, -((-t)⁻¹ ^ 2 * expNegInvGlue (-t)), 0]) t := by
  refine hasDerivAt_euclidean_coord.mpr fun j ↦ ?_
  have h1 : ∀ u : ℝ, HasDerivAt expNegInvGlue (u⁻¹ ^ 2 * expNegInvGlue u) u := fun u ↦ by
    simpa [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] using
      expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u
  fin_cases j
  · simpa [nonTypeDExampleCurve_def] using hasDerivAt_id' t
  · simpa [nonTypeDExampleCurve_def] using h1 t
  · have hneg : HasDerivAt (fun r : ℝ ↦ -r) (-1 : ℝ) t := (hasDerivAt_id' t).fun_neg
    have hd : HasDerivAt (fun r : ℝ ↦ expNegInvGlue (-r))
        (-((-t)⁻¹ ^ 2 * expNegInvGlue (-t))) t :=
      ((h1 (-t)).comp t hneg).congr_deriv (by ring)
    simpa [nonTypeDExampleCurve_def] using hd
  · simpa [nonTypeDExampleCurve_def] using hasDerivAt_const t (0 : ℝ)

/-- The curve `nonTypeDExampleCurve` is regular on `ℝ`. -/
theorem isRegularCurve_nonTypeDExampleCurve : IsRegularCurve nonTypeDExampleCurve := by
  refine isRegularCurve_iff.mpr ⟨contDiff_euclidean.mpr fun j ↦ ?_, fun t h0 ↦ ?_⟩
  · fin_cases j <;> simp only [nonTypeDExampleCurve_def, ofLp_toLp]
    · exact contDiff_id
    · exact expNegInvGlue.contDiff
    · exact expNegInvGlue.contDiff.comp contDiff_neg
    · exact contDiff_const
  · rw [(hasDerivAt_nonTypeDExampleCurve t).deriv] at h0
    have hcoord := congrFun (congrArg ofLp h0) 0
    simp at hcoord

/-- The curve `nonTypeDExampleCurve` lies in the coordinate hyperplane $\{x_3 = 0\}$ and hence
admits a generalized Bishop frame of Type C on `ℝ`. -/
theorem admitsTypeCFrame_nonTypeDExampleCurve : AdmitsTypeCFrame nonTypeDExampleCurve :=
  admitsTypeCFrame_of_mem_hyperplane isRegularCurve_nonTypeDExampleCurve
    ⟨toLp 2 ![0, 0, 0, 1], 0, by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_four], fun t ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [nonTypeDExampleCurve_def, dotProduct, Fin.sum_univ_four]⟩

private lemma nonTypeD_pos_branch_sq_tendsto {D₁ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {d₁ : ℝ → ℝ} (hD₁_cont : Continuous D₁)
    (hD₁_unit : ∀ t, ‖D₁ t‖ = 1)
    (hT'_eq : ∀ t, deriv (curveTangent nonTypeDExampleCurve) t = d₁ t • D₁ t) :
    ((D₁ 0).ofLp 1) ^ 2 = 1 ∧ (D₁ 0).ofLp 2 = 0 := by
  have hT_smooth : ContDiff ℝ ∞ (curveTangent nonTypeDExampleCurve) :=
    contDiffOn_univ.mp (contDiffOn_curveTangent4 isOpen_univ isRegularCurve_nonTypeDExampleCurve)
  let g : ℝ → ℝ := fun t ↦ t⁻¹ ^ 2 * expNegInvGlue t
  have hg_zero : ∀ t > 0, expNegInvGlue (-t) = 0 := fun t ht ↦
    expNegInvGlue.zero_of_nonpos (by linarith)
  have hT_pos : ∀ t > 0, curveTangent nonTypeDExampleCurve t =
      (Real.sqrt (1 + g t ^ 2))⁻¹ • toLp 2 ![1, g t, 0, 0] := fun t ht ↦ by
    rw [curveTangent_def, (hasDerivAt_nonTypeDExampleCurve t).deriv]
    have hnorm : ‖toLp 2 ![1, t⁻¹ ^ 2 * expNegInvGlue t,
        -((-t)⁻¹ ^ 2 * expNegInvGlue (-t)), 0]‖ = Real.sqrt (1 + g t ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
      simp [g, hg_zero t ht, mul_pow, sq_abs]
    rw [hnorm]; ext j; fin_cases j <;> simp [g, hg_zero t ht]
  have hd_g : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt g (t⁻¹ ^ 4 * (1 - 2 * t) * Real.exp (-t⁻¹)) t := fun t ht ↦
    hasDerivAt_expNegInvGlue_deriv_pos ht.1
  have hT_coord1_deriv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun r ↦ (curveTangent nonTypeDExampleCurve r).ofLp 1)
        ((t⁻¹ ^ 4 * (1 - 2 * t) * Real.exp (-t⁻¹)) /
          (Real.sqrt (1 + g t ^ 2) * (1 + g t ^ 2))) t := fun t ht ↦ by
    have hev : (fun r ↦ (curveTangent nonTypeDExampleCurve r).ofLp 1) =ᶠ[𝓝 t]
        fun r ↦ g r / Real.sqrt (1 + g r ^ 2) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun r hr ↦ by
        simp [hT_pos r hr, div_eq_inv_mul]
    have hpos_den : 0 < 1 + g t ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + g t ^ 2) := Real.sqrt_pos.mpr hpos_den
    have hd_sq : HasDerivAt (fun r ↦ Real.sqrt (1 + g r ^ 2))
        ((2 * g t * (t⁻¹ ^ 4 * (1 - 2 * t) * Real.exp (-t⁻¹))) /
          (2 * Real.sqrt (1 + g t ^ 2))) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_add ((hd_g t ht).fun_pow 2)).sqrt
        hpos_den.ne').congr_deriv (by ring)
    refine (((hd_g t ht).fun_div hd_sq hsq_pos.ne').congr_deriv ?_).congr_of_eventuallyEq hev
    have hsq_sq : Real.sqrt (1 + g t ^ 2) ^ 2 = 1 + g t ^ 2 := Real.sq_sqrt hpos_den.le
    set dg := t⁻¹ ^ 4 * (1 - 2 * t) * Real.exp (-t⁻¹)
    set gt := g t
    set sq := Real.sqrt (1 + gt ^ 2)
    have hsq_ne : sq ≠ 0 := hsq_pos.ne'
    have hden_ne : 1 + gt ^ 2 ≠ 0 := hpos_den.ne'
    field_simp [hsq_ne, hden_ne]
    rw [hsq_sq]; ring
  have hD₁_prop : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      (1 + g t ^ 2) * ((D₁ t).ofLp 1) ^ 2 = 1 ∧ (D₁ t).ofLp 2 = 0 := fun t ht ↦ by
    have hTd : HasDerivAt (curveTangent nonTypeDExampleCurve)
        (deriv (curveTangent nonTypeDExampleCurve) t) t :=
      (hT_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd1 : (deriv (curveTangent nonTypeDExampleCurve) t).ofLp 1 =
        (t⁻¹ ^ 4 * (1 - 2 * t) * Real.exp (-t⁻¹)) /
          (Real.sqrt (1 + g t ^ 2) * (1 + g t ^ 2)) :=
      (hasDerivAt_euclidean_coord.mp hTd 1).unique (hT_coord1_deriv t ht)
    have hd2 : (deriv (curveTangent nonTypeDExampleCurve) t).ofLp 2 = 0 := by
      have hev : (fun r ↦ (curveTangent nonTypeDExampleCurve r).ofLp 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun r hr ↦ by simp [hT_pos r hr]
      exact (hasDerivAt_euclidean_coord.mp hTd 2).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
    have hd3 : (deriv (curveTangent nonTypeDExampleCurve) t).ofLp 3 = 0 := by
      have hev : (fun r ↦ (curveTangent nonTypeDExampleCurve r).ofLp 3) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun r hr ↦ by simp [hT_pos r hr]
      exact (hasDerivAt_euclidean_coord.mp hTd 3).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
    have horth_T : ⟪curveTangent nonTypeDExampleCurve t,
        deriv (curveTangent nonTypeDExampleCurve) t⟫ = 0 := by
      have hev : (fun r ↦ ‖curveTangent nonTypeDExampleCurve r‖ ^ 2) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun r _ ↦ by
          dsimp only
          rw [norm_curveTangent (isRegularCurve_nonTypeDExampleCurve.2 r (mem_univ r)), one_pow]
      linarith [hTd.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev)]
    rw [hT_pos t ht.1, real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_four] at horth_T
    simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, add_zero] at horth_T
    have hinv_ne : (Real.sqrt (1 + g t ^ 2))⁻¹ ≠ 0 := by positivity
    have hd0 : (deriv (curveTangent nonTypeDExampleCurve) t).ofLp 0 =
        -g t * (deriv (curveTangent nonTypeDExampleCurve) t).ofLp 1 := by
      have hsum : (deriv (curveTangent nonTypeDExampleCurve) t).ofLp 0 +
          g t * (deriv (curveTangent nonTypeDExampleCurve) t).ofLp 1 = 0 := by
        have hmul0 := (mul_eq_zero.mp horth_T).resolve_left hinv_ne
        linarith
      linarith
    have hpos_d1 : 0 < (deriv (curveTangent nonTypeDExampleCurve) t).ofLp 1 := by
      rw [hd1]; have ht1 : 0 < t := ht.1; have ht2 : 0 < 1 - 2 * t := by linarith [ht.2]
      positivity
    have h1_eq := congrFun (congrArg ofLp (hT'_eq t)) 1
    have h2_eq := congrFun (congrArg ofLp (hT'_eq t)) 2
    have h3_eq := congrFun (congrArg ofLp (hT'_eq t)) 3
    have h0_eq := congrFun (congrArg ofLp (hT'_eq t)) 0
    simp only [PiLp.smul_apply, smul_eq_mul] at h0_eq h1_eq h2_eq h3_eq
    have hd₁_ne : d₁ t ≠ 0 := left_ne_zero_of_mul (h1_eq ▸ hpos_d1.ne')
    have hD2 : (D₁ t).ofLp 2 = 0 := (mul_eq_zero.mp (h2_eq.symm.trans hd2)).resolve_left hd₁_ne
    have hD3 : (D₁ t).ofLp 3 = 0 := (mul_eq_zero.mp (h3_eq.symm.trans hd3)).resolve_left hd₁_ne
    have hD0 : (D₁ t).ofLp 0 = -g t * (D₁ t).ofLp 1 := by
      apply mul_left_cancel₀ hd₁_ne
      calc d₁ t * (D₁ t).ofLp 0 = (deriv (curveTangent nonTypeDExampleCurve) t).ofLp 0 := h0_eq.symm
        _ = -g t * (d₁ t * (D₁ t).ofLp 1) := by rw [hd0, h1_eq]
        _ = d₁ t * (-g t * (D₁ t).ofLp 1) := by ring
    have hnorm1 : ∑ i : Fin 4, ((D₁ t).ofLp i) ^ 2 = 1 := by
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) (hD₁_unit t)
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
      simpa [dotProduct, sq] using hsq
    rw [Fin.sum_univ_four, hD0, hD2, hD3] at hnorm1
    refine ⟨?_, hD2⟩
    nlinarith
  have hg_lim : Filter.Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpoly := expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ 2)
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hpoly
    exact hpoly.mono_left nhdsWithin_le_nhds
  have hD_lim : Filter.Tendsto D₁ (𝓝[>] (0 : ℝ)) (𝓝 (D₁ 0)) :=
    hD₁_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1_lim : Filter.Tendsto (fun t ↦ (1 + g t ^ 2) * ((D₁ t).ofLp 1) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 + 0 ^ 2) * ((D₁ 0).ofLp 1) ^ 2)) :=
    ((tendsto_const_nhds.add (hg_lim.pow 2)).mul
      (((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp hD_lim
        |>.pow 2))
  have h2_lim : Filter.Tendsto (fun t ↦ (D₁ t).ofLp 2) (𝓝[>] (0 : ℝ)) (𝓝 ((D₁ 0).ofLp 2)) :=
    ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp hD_lim
  have hev_nhds : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by norm_num)
  refine ⟨?_, ?_⟩
  · simpa using tendsto_nhds_unique
      (h1_lim.congr' (Filter.eventually_of_mem hev_nhds fun t ht ↦ (hD₁_prop t ht).1))
      tendsto_const_nhds
  · exact tendsto_nhds_unique
      (h2_lim.congr' (Filter.eventually_of_mem hev_nhds fun t ht ↦ (hD₁_prop t ht).2))
      tendsto_const_nhds

/-- The curve `nonTypeDExampleCurve` does not admit a generalized Bishop frame of Type D on `ℝ`. -/
theorem not_admitsTypeDFrame_nonTypeDExampleCurve : ¬ AdmitsTypeDFrame nonTypeDExampleCurve := by
  intro hD
  obtain ⟨D₁, d₁, hD₁_smooth, _, hD₁_unit, _, hT'_eq⟩ :=
    (admitsTypeDFrame_iff_exists_unitNormal isRegularCurve_nonTypeDExampleCurve).mp hD
  have hpos := nonTypeD_pos_branch_sq_tendsto hD₁_smooth.continuous hD₁_unit hT'_eq
  let P : EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun v ↦ toLp 2 ![-v.ofLp 0, v.ofLp 2, v.ofLp 1, v.ofLp 3]
      map_add' := fun u v ↦ by ext j; fin_cases j <;> simp; ring
      map_smul' := fun c v ↦ by ext j; fin_cases j <;> simp
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct,
          Fin.sum_univ_four, Fin.sum_univ_four]
        simp; ring }
  have hP_invol : ∀ v, P (P v) = v := fun v ↦ by ext j; fin_cases j <;> simp [P]
  have hP_curve : ∀ t, P (nonTypeDExampleCurve t) = nonTypeDExampleCurve (-t) := fun t ↦ by
    ext j; fin_cases j <;> simp [P, nonTypeDExampleCurve_def]
  have hγ_smooth : ContDiff ℝ ∞ nonTypeDExampleCurve :=
    contDiffOn_univ.mp isRegularCurve_nonTypeDExampleCurve.1
  have hT_symm : ∀ t,
      curveTangent nonTypeDExampleCurve (-t) = -P (curveTangent nonTypeDExampleCurve t) :=
    fun t ↦ by
      have hd_γ : HasDerivAt nonTypeDExampleCurve (deriv nonTypeDExampleCurve (-t)) (-t) :=
        ((hγ_smooth.differentiable (by simp)).differentiableAt (x := -t)).hasDerivAt
      have hneg : HasDerivAt (fun r : ℝ ↦ -r) (-1 : ℝ) t := (hasDerivAt_id' t).fun_neg
      have hd : HasDerivAt (fun r ↦ nonTypeDExampleCurve (-r))
          (-deriv nonTypeDExampleCurve (-t)) t :=
        (hd_γ.scomp t hneg).congr_deriv (by simp)
      have hdP : HasDerivAt (fun r ↦ P (nonTypeDExampleCurve r))
          (P (deriv nonTypeDExampleCurve t)) t :=
        P.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          ((hγ_smooth.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
      have heq_d : -deriv nonTypeDExampleCurve (-t) = P (deriv nonTypeDExampleCurve t) :=
        hd.unique (hdP.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r ↦ (hP_curve r).symm))
      have hderiv_neg : deriv nonTypeDExampleCurve (-t) = -P (deriv nonTypeDExampleCurve t) := by
        rw [← neg_neg (deriv nonTypeDExampleCurve (-t)), heq_d]
      rw [curveTangent_def, curveTangent_def, hderiv_neg, norm_neg, P.norm_map,
        smul_neg, map_smul]
  have hT'_symm : ∀ t, P (deriv (curveTangent nonTypeDExampleCurve) (-t)) =
      deriv (curveTangent nonTypeDExampleCurve) t := fun t ↦ by
    have hT_smooth : ContDiff ℝ ∞ (curveTangent nonTypeDExampleCurve) :=
      contDiffOn_univ.mp (contDiffOn_curveTangent4 isOpen_univ isRegularCurve_nonTypeDExampleCurve)
    have hd_T : HasDerivAt (curveTangent nonTypeDExampleCurve)
        (deriv (curveTangent nonTypeDExampleCurve) (-t)) (-t) :=
      ((hT_smooth.differentiable (by simp)).differentiableAt (x := -t)).hasDerivAt
    have hneg : HasDerivAt (fun r : ℝ ↦ -r) (-1 : ℝ) t := (hasDerivAt_id' t).fun_neg
    have hd1 : HasDerivAt (fun r ↦ curveTangent nonTypeDExampleCurve (-r))
        (-deriv (curveTangent nonTypeDExampleCurve) (-t)) t :=
      (hd_T.scomp t hneg).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun r ↦ -P (curveTangent nonTypeDExampleCurve r))
        (-P (deriv (curveTangent nonTypeDExampleCurve) t)) t :=
      (P.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((hT_smooth.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt).fun_neg
    have h := neg_injective
      (hd1.unique (hd2.congr_of_eventuallyEq (Filter.Eventually.of_forall hT_symm)))
    rw [h, hP_invol]
  have hneg := nonTypeD_pos_branch_sq_tendsto
    (P.continuous.comp (hD₁_smooth.continuous.comp continuous_neg))
    (fun t ↦ by dsimp only [Function.comp_apply]; rw [P.norm_map, hD₁_unit (-t)])
    (fun t ↦ by
      dsimp only [Function.comp_apply]
      rw [← hT'_symm t, hT'_eq (-t), map_smul])
  simp only [Function.comp_apply, neg_zero, P, LinearIsometry.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero] at hneg
  rw [hpos.2, zero_pow two_ne_zero] at hneg
  norm_num at hneg

/-- There exists a regular curve in $\mathbb{R}^4$ that admits a generalized Bishop frame of
Type C but does not admit a frame of Type D. -/
theorem exists_regularCurve_admitsTypeC_not_admitsTypeD :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 4),
      IsRegularCurve γ ∧ AdmitsTypeCFrame γ ∧ ¬ AdmitsTypeDFrame γ :=
  ⟨nonTypeDExampleCurve, isRegularCurve_nonTypeDExampleCurve,
    admitsTypeCFrame_nonTypeDExampleCurve, not_admitsTypeDFrame_nonTypeDExampleCurve⟩

/-- There exists a global unit-speed curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ (obtained by
reparametrizing `nonTypeDExampleCurve` by arc length) that admits a generalized Bishop frame of
Type C but does not admit a frame of Type D. -/
theorem exists_arcLengthCurve_admitsTypeC_not_admitsTypeD :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 4),
      IsArcLengthCurve γ ∧ AdmitsTypeCFrame γ ∧ ¬ AdmitsTypeDFrame γ := by
  obtain ⟨J, sFn, τ, _, _, _, hsFn_smooth, _, hsFn0, hsFn_mem, _, hτ_sFn, _,
      hsFn_deriv, _, harc, htan⟩ :=
    exists_arcLength_reparam_on isOpen_univ isConnected_univ (mem_univ (0 : ℝ))
      isRegularCurve_nonTypeDExampleCurve
  have hspd_ge : ∀ t : ℝ, (1 : ℝ) ≤ ‖deriv nonTypeDExampleCurve t‖ := fun t ↦ by
    have h0 : (deriv nonTypeDExampleCurve t).ofLp 0 = 1 := by
      rw [(hasDerivAt_nonTypeDExampleCurve t).deriv]; simp
    have hle := PiLp.norm_apply_le (deriv nonTypeDExampleCurve t) 0
    simpa [h0] using hle
  have hsFn_diff_ge : ∀ a b : ℝ, a ≤ b → b - a ≤ sFn b - sFn a := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope sFn (fun t ↦ ‖deriv nonTypeDExampleCurve t‖)
        hlt (contDiffOn_univ.mp hsFn_smooth).continuous.continuousOn
        fun t _ ↦ hsFn_deriv t (mem_univ t)
      have hpos : 0 < b - a := sub_pos.mpr hlt
      have h1 : (1 : ℝ) ≤ (sFn b - sFn a) / (b - a) := hc.symm ▸ hspd_ge c
      rwa [le_div_iff₀ hpos, one_mul] at h1
  have hJ_univ : J = univ := by
    ext s; simp only [mem_univ, iff_true]
    have hlo : sFn (-|s|) ≤ s := by
      have h := hsFn_diff_ge (-|s|) 0 (neg_nonpos.mpr (abs_nonneg s))
      linarith [neg_abs_le s, hsFn0]
    have hhi : s ≤ sFn |s| := by
      have h := hsFn_diff_ge 0 |s| (abs_nonneg s)
      linarith [le_abs_self s, hsFn0]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith [abs_nonneg s] : -|s| ≤ |s|)
      (contDiffOn_univ.mp hsFn_smooth).continuous.continuousOn ⟨hlo, hhi⟩
    exact ht ▸ hsFn_mem t (mem_univ t)
  have harc_univ : IsArcLengthCurve (nonTypeDExampleCurve ∘ τ) := by
    rw [isArcLengthCurve_def]
    exact hJ_univ ▸ harc
  refine ⟨nonTypeDExampleCurve ∘ τ, harc_univ, ?_, ?_⟩
  · refine admitsTypeCFrame_of_mem_hyperplane harc_univ.isRegularCurveOn
      ⟨toLp 2 ![0, 0, 0, 1], 0, by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
          EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_four], fun s ↦ by
        rw [Function.comp_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp [nonTypeDExampleCurve_def, dotProduct, Fin.sum_univ_four]⟩
  · intro hD
    obtain ⟨D₁, d₁, hD₁_smooth, hd₁_smooth, hD₁_unit, hD₁_orth, hT'_eq⟩ :=
      (admitsTypeDFrame_iff_exists_unitNormal harc_univ.isRegularCurveOn).mp hD
    have htan_sFn : ∀ t : ℝ,
        curveTangent (nonTypeDExampleCurve ∘ τ) (sFn t) =
          curveTangent nonTypeDExampleCurve t := fun t ↦ by
      rw [htan (sFn t) (hsFn_mem t (mem_univ t)), hτ_sFn t (mem_univ t)]
    have hspd_smooth : ContDiff ℝ ∞ (fun t ↦ ‖deriv nonTypeDExampleCurve t‖) :=
      contDiffOn_univ.mp fun t _ ↦
        (((isRegularCurve_nonTypeDExampleCurve.1.deriv_of_isOpen isOpen_univ (by simp))
          t (mem_univ t)).norm ℝ (isRegularCurve_nonTypeDExampleCurve.2 t (mem_univ t)))
    have hTarc_smooth : ContDiff ℝ ∞ (curveTangent (nonTypeDExampleCurve ∘ τ)) :=
      contDiffOn_univ.mp (contDiffOn_curveTangent4 isOpen_univ harc_univ.isRegularCurveOn)
    apply not_admitsTypeDFrame_nonTypeDExampleCurve
    refine (admitsTypeDFrame_iff_exists_unitNormal isRegularCurve_nonTypeDExampleCurve).mpr
      ⟨D₁ ∘ sFn, fun t ↦ d₁ (sFn t) * ‖deriv nonTypeDExampleCurve t‖,
        hD₁_smooth.comp (contDiffOn_univ.mp hsFn_smooth),
        (hd₁_smooth.comp (contDiffOn_univ.mp hsFn_smooth)).mul hspd_smooth,
        fun t ↦ hD₁_unit (sFn t),
        fun t ↦ by rw [← htan_sFn t]; exact hD₁_orth (sFn t),
        fun t ↦ ?_⟩
    have hd_arc : HasDerivAt (curveTangent (nonTypeDExampleCurve ∘ τ))
        (deriv (curveTangent (nonTypeDExampleCurve ∘ τ)) (sFn t)) (sFn t) :=
      ((hTarc_smooth.differentiable (by simp)).differentiableAt (x := sFn t)).hasDerivAt
    have hd_comp : HasDerivAt (curveTangent (nonTypeDExampleCurve ∘ τ) ∘ sFn)
        (‖deriv nonTypeDExampleCurve t‖ •
          deriv (curveTangent (nonTypeDExampleCurve ∘ τ)) (sFn t)) t :=
      hd_arc.scomp t (hsFn_deriv t (mem_univ t))
    have hfun_eq : curveTangent (nonTypeDExampleCurve ∘ τ) ∘ sFn =
        curveTangent nonTypeDExampleCurve := funext htan_sFn
    rw [hfun_eq] at hd_comp
    rw [hd_comp.deriv, hT'_eq (sFn t), smul_smul, mul_comm]; rfl

end ExampleNoD

end Papers.arxiv_2201_03022
