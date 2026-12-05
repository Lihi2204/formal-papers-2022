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
public import Papers.arxiv_2201_03022.Characterizations

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Frame Transformations and Existence of Type C and D Frames on 2-Regular Curves

Formalization of the orthogonal gauge differential equation between moving frames, explicit
gauge transformations from Type F to Type D and from Type B (Bishop) to Type C, the $\mathrm{O}(3)$
classification of Bishop frames in $\mathbb{R}^4$, and the existence of generalized Bishop frames of
Types C and D on every $2$-regular curve in $\mathbb{R}^4$ from Section 3 and Theorem 1.4 of
Nomoto–Nozawa (`arXiv:2201.03022v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_03022.hasDerivAt_frameTransform_of_isCurveFrameOn`,
  `Papers.arxiv_2201_03022.isCurveFrameOn_mul_of_frameTransform`.
- `Papers.arxiv_2201_03022.typeFToDNormalMatrix`,
  `Papers.arxiv_2201_03022.exists_stdTypeDFrameOn_of_stdTypeFFrameOn`,
  `Papers.arxiv_2201_03022.exists_stdTypeDFrameOn_of_stdTypeFFrameOn_integral`.
- `Papers.arxiv_2201_03022.exists_stdTypeCFrameOn_of_bishopFrameOn`.
- `Papers.arxiv_2201_03022.isBishopFrame4On_iff_exists_orthogonal`,
  `Papers.arxiv_2201_03022.isBishopFrame4On_conj_orthogonal`,
  `Papers.arxiv_2201_03022.exists_isBishopFrame4On_conj_orthogonal`.
- `Papers.arxiv_2201_03022.IsTwoRegularCurveOn.admitsTypeCFrameOn`,
  `Papers.arxiv_2201_03022.IsTwoRegularCurve.admitsTypeCFrame`,
  `Papers.arxiv_2201_03022.IsTwoRegularCurveOn.admitsTypeCFrameOn_and_admitsTypeDFrameOn`,
  `Papers.arxiv_2201_03022.IsTwoRegularCurve.admitsTypeCFrame_and_admitsTypeDFrame`.
- `Papers.arxiv_2201_03022.IsTwoRegularCurveOn.admitsAllTypes_of_admitsTypeFFrameOn`,
  `Papers.arxiv_2201_03022.IsTwoRegularCurve.admitsAllTypes_of_admitsTypeFFrame`,
  `Papers.arxiv_2201_03022.IsRegularCurveOn.admitsAllTypes_of_admitsFrenetFrame4On`,
  `Papers.arxiv_2201_03022.IsRegularCurve.admitsAllTypes_of_admitsFrenetFrame4`.

## Source correspondence

- Section 3, Lemma 3.1 (, lines 601–611):
  `hasDerivAt_frameTransform_of_isCurveFrameOn`, `isCurveFrameOn_mul_of_frameTransform`.
- Section 3, Proposition 3.2 (, lines 627–651):
  `typeFToDNormalMatrix`, `exists_stdTypeDFrameOn_of_stdTypeFFrameOn`,
  `exists_stdTypeDFrameOn_of_stdTypeFFrameOn_integral`.
- Section 3, Lemma 3.3 (, lines 761–811):
  `exists_stdTypeCFrameOn_of_bishopFrameOn`.
- Section 3, Lemma 3.4 (, lines 887–894):
  `isBishopFrame4On_iff_exists_orthogonal`, `isBishopFrame4On_conj_orthogonal`,
  `exists_isBishopFrame4On_conj_orthogonal`.
- Section 3, Theorem 3.5 (lines 896–903) & Section 1, Theorem 1.4 (,
  lines 277–279): `IsTwoRegularCurveOn.admitsTypeCFrameOn`,
  `IsTwoRegularCurve.admitsTypeCFrame`,
  `IsTwoRegularCurveOn.admitsTypeCFrameOn_and_admitsTypeDFrameOn`,
  `IsTwoRegularCurve.admitsTypeCFrame_and_admitsTypeDFrame`.
- Section 3, Corollary 3.6 (lines 963–965):
  `IsTwoRegularCurveOn.admitsAllTypes_of_admitsTypeFFrameOn`,
  `IsTwoRegularCurve.admitsAllTypes_of_admitsTypeFFrame`,
  `IsRegularCurveOn.admitsAllTypes_of_admitsFrenetFrame4On`,
  `IsRegularCurve.admitsAllTypes_of_admitsFrenetFrame4`.

## Formalization Notes

None.
-/

@[expose] public section

open InnerProductGeometry Matrix Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2201_03022

/-! ### Private matrix and smoothness helpers -/

section Helpers

private lemma sign_mul_self {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ε * ε = 1 := by
  rcases hε with rfl | rfl <;> norm_num

private lemma contDiffOn_matrix4_iff {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ} :
    ContDiffOn ℝ ∞ A I ↔ ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun s ↦ A s i j) I := by
  let entryCLM : Fin 4 → Fin 4 → (Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ) := fun i j ↦
    LinearMap.mkContinuous
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
      fun M ↦ by
        change ‖M i j‖ ≤ 1 * ‖M‖
        simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm M i j
  refine ⟨fun hA i j ↦ (entryCLM i j).contDiff.comp_contDiffOn hA, fun h ↦ ?_⟩
  exact ofMatrix4CLM.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ h i j)

private lemma contDiffOn_liftNormalMatrix3 {Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {I : Set ℝ}
    (hQ : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun s ↦ Q s i j) I) :
    ContDiffOn ℝ ∞ (fun s ↦ liftNormalMatrix (Q s)) I := by
  rw [contDiffOn_matrix4_iff]
  intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simpa using contDiffOn_const
  · simpa using contDiffOn_const
  · simpa using contDiffOn_const
  · simpa using hQ i' j'

private lemma isUnit_det_orth4 {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) : IsUnit A.det :=
  Matrix.UnitaryGroup.det_isUnit ⟨A, hA⟩

private lemma hasDerivAt_cos_comp {θ : ℝ → ℝ} {θ' s : ℝ} (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun r ↦ Real.cos (θ r)) (-θ' * Real.sin (θ s)) s := by
  have h := (Real.hasDerivAt_cos (θ s)).comp s hθ
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_sin_comp {θ : ℝ → ℝ} {θ' s : ℝ} (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun r ↦ Real.sin (θ r)) (θ' * Real.cos (θ s)) s := by
  have h := (Real.hasDerivAt_sin (θ s)).comp s hθ
  exact h.congr_deriv (by ring)

private lemma bishopMatrix4_of_vec (b : Fin 3 → ℝ) :
    bishopMatrix b = Matrix.of ![![0, b 0, b 1, b 2], ![-b 0, 0, 0, 0],
      ![-b 1, 0, 0, 0], ![-b 2, 0, 0, 0]] := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [bishopMatrix_zero_zero]
  · rw [bishopMatrix_zero_succ]; fin_cases j' <;> rfl
  · rw [bishopMatrix_succ_zero]; fin_cases i' <;> rfl
  · rw [bishopMatrix_succ_succ]; fin_cases i' <;> fin_cases j' <;> rfl

end Helpers

/-! ### Gauge differential equation between moving frames -/

section GaugeTransform

/-- Forward gauge differential equation: for two adapted orthonormal moving frames `Z₀, Z₁` along
`γ` on `I` with coefficient matrices `X₀, X₁`, the transition matrix `G(s) = Z₁(s) * (Z₀(s))⁻¹`
lies in `O(4)`, is block-diagonal `diag(1, Q(s))` with `Q(s) ∈ O(3)`, and satisfies
`G'(s) = X₁(s) * G(s) - G(s) * X₀(s)` for all `s ∈ I`. -/
theorem hasDerivAt_frameTransform_of_isCurveFrameOn
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {Z₀ Z₁ X₀ X₁ : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {I : Set ℝ} (hZ₀ : IsCurveFrameOn γ Z₀ I) (hZ₁ : IsCurveFrameOn γ Z₁ I)
    (hX₀ : HasFrameCoeffMatrixOn Z₀ X₀ I) (hX₁ : HasFrameCoeffMatrixOn Z₁ X₁ I) :
    (∀ s ∈ I, Z₁ s * (Z₀ s)⁻¹ ∈ Matrix.orthogonalGroup (Fin 4) ℝ) ∧
      (∀ s ∈ I, ∃ Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
        Z₁ s * (Z₀ s)⁻¹ = liftNormalMatrix Q) ∧
      ∀ s ∈ I, HasDerivAt (fun r ↦ Z₁ r * (Z₀ r)⁻¹)
        (X₁ s * (Z₁ s * (Z₀ s)⁻¹) - (Z₁ s * (Z₀ s)⁻¹) * X₀ s) s := by
  obtain ⟨hG_orth, hG_deriv⟩ := hasDerivAt_frameTransform hZ₀.2.1 hX₀.2 hZ₁.2.1 hX₁.2
  exact ⟨hG_orth, exists_liftNormalMatrix_frameTransform hZ₀ hZ₁, hG_deriv⟩

/-- Converse gauge differential equation: if `Z₀` is an adapted orthonormal moving frame along `γ`
on `I` with coefficient matrix `X₀` and `G : I → O(4)` is smooth, fixes row `0`, and solves
`G'(s) = X₁(s) * G(s) - G(s) * X₀(s)` with smooth `X₁`, then `Z₁(s) = G(s) * Z₀(s)` is an adapted
orthonormal moving frame along `γ` on `I` with coefficient matrix `X₁`. -/
theorem isCurveFrameOn_mul_of_frameTransform
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {Z₀ G X₀ X₁ : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {I : Set ℝ} (hZ₀ : IsCurveFrameOn γ Z₀ I) (hX₀ : HasFrameCoeffMatrixOn Z₀ X₀ I)
    (hG_smooth : ContDiffOn ℝ ∞ G I)
    (hG_orth : ∀ s ∈ I, G s ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (hG_row0 : ∀ s ∈ I, G s 0 = Pi.single 0 1)
    (hX₁_smooth : ContDiffOn ℝ ∞ X₁ I)
    (hG_deriv : ∀ s ∈ I, HasDerivAt G (X₁ s * G s - G s * X₀ s) s) :
    IsCurveFrameOn γ (fun s ↦ G s * Z₀ s) I ∧
      HasFrameCoeffMatrixOn (fun s ↦ G s * Z₀ s) X₁ I := by
  obtain ⟨hZ₁_orth, hZ₁_deriv⟩ :=
    hasDerivAt_mul_of_frameTransform hZ₀.2.1 hX₀.2 hG_orth hG_deriv
  refine ⟨⟨hG_smooth.mul hZ₀.1, hZ₁_orth, fun s hs ↦ ?_⟩, hX₁_smooth, hZ₁_deriv⟩
  rw [← hZ₀.2.2 s hs]
  ext j
  simp only [frameRow_apply, Matrix.mul_apply, hG_row0 s hs, Pi.single_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end GaugeTransform

/-! ### Transformation from Type F frames to Type D frames -/

section TypeFToTypeD

/-- Normal $3 \times 3$ orthogonal block in the gauge transformation from a standard Type F frame to
a standard Type D frame. -/
noncomputable def typeFToDNormalMatrix (ε κ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![ε, 0, 0], ![0, Real.cos θ, κ * ε * Real.sin θ],
    ![0, Real.sin θ, -κ * ε * Real.cos θ]]

lemma typeFToDNormalMatrix_def (ε κ θ : ℝ) :
    typeFToDNormalMatrix ε κ θ = Matrix.of ![![ε, 0, 0],
      ![0, Real.cos θ, κ * ε * Real.sin θ], ![0, Real.sin θ, -κ * ε * Real.cos θ]] := rfl

@[simp, grind =] lemma typeFToDNormalMatrix_apply (ε κ θ : ℝ) (i j : Fin 3) :
    typeFToDNormalMatrix ε κ θ i j = ![![ε, 0, 0],
      ![0, Real.cos θ, κ * ε * Real.sin θ], ![0, Real.sin θ, -κ * ε * Real.cos θ]] i j := rfl

private lemma lift_typeFToDNormalMatrix_eq (ε κ θ : ℝ) :
    liftNormalMatrix (typeFToDNormalMatrix ε κ θ) = Matrix.of ![![1, 0, 0, 0], ![0, ε, 0, 0],
      ![0, 0, Real.cos θ, κ * ε * Real.sin θ], ![0, 0, Real.sin θ, -κ * ε * Real.cos θ]] := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [liftNormalMatrix_zero_zero]
  · rw [liftNormalMatrix_zero_succ]; fin_cases j' <;> rfl
  · rw [liftNormalMatrix_succ_zero]; fin_cases i' <;> rfl
  · rw [liftNormalMatrix_succ_succ]; fin_cases i' <;> fin_cases j' <;> rfl

private lemma typeFToDNormalMatrix_mem_orthogonalGroup {ε κ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hκ : κ = 1 ∨ κ = -1) (θ : ℝ) :
    typeFToDNormalMatrix ε κ θ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  rcases hε with rfl | rfl <;> rcases hκ with rfl | rfl <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [typeFToDNormalMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]
      all_goals linarith [sq (Real.sin θ), sq (Real.cos θ), hsc]

private lemma hasDerivAt_lift_typeFToDNormalMatrix {ε κ : ℝ} {θ : ℝ → ℝ} {θ' s : ℝ}
    (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun r ↦ liftNormalMatrix (typeFToDNormalMatrix ε κ (θ r)))
      (Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0],
        ![0, 0, -θ' * Real.sin (θ s), κ * ε * θ' * Real.cos (θ s)],
        ![0, 0, θ' * Real.cos (θ s), κ * ε * θ' * Real.sin (θ s)]]) s := by
  simp_rw [lift_typeFToDNormalMatrix_eq]
  refine hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦ ?_
  have hcos := hasDerivAt_cos_comp hθ
  have hsin := hasDerivAt_sin_comp hθ
  have h23 : HasDerivAt (fun r ↦ κ * ε * Real.sin (θ r)) (κ * ε * θ' * Real.cos (θ s)) s :=
    (hsin.const_mul (κ * ε)).congr_deriv (by ring)
  have h33 : HasDerivAt (fun r ↦ -(κ * ε * Real.cos (θ r))) (κ * ε * θ' * Real.sin (θ s)) s :=
    (hcos.const_mul (κ * ε)).neg.congr_deriv (by ring)
  fin_cases i <;> fin_cases j
  · simpa using hasDerivAt_const s (1 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s ε
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hcos
  · simpa using h23
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hsin
  · simpa using h33

private lemma typeFToD_gauge_ode {ε κ f₁ f₂ f₃ Φ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hκ : κ = 1 ∨ κ = -1) :
    let θ := -κ * ε * Φ
    let G := liftNormalMatrix (typeFToDNormalMatrix ε κ θ)
    Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, -(-κ * ε * f₃) * Real.sin θ, κ * ε * (-κ * ε * f₃) * Real.cos θ],
      ![0, 0, (-κ * ε * f₃) * Real.cos θ, κ * ε * (-κ * ε * f₃) * Real.sin θ]] =
      typeDMatrix (ε * f₁) (ε * f₂ * Real.cos Φ) (-κ * f₂ * Real.sin Φ) * G -
        G * typeFMatrix f₁ f₂ f₃ := by
  intro θ G
  have hθ_def : θ = -(κ * ε * Φ) := by dsimp only [θ]; ring
  have hcos : Real.cos θ = Real.cos Φ := by
    rw [hθ_def, Real.cos_neg]
    rcases hκ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp [Real.cos_neg]
  have hsin : Real.sin θ = -κ * ε * Real.sin Φ := by
    rw [hθ_def, Real.sin_neg]
    rcases hκ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp [Real.sin_neg]
  have hsc : Real.sin Φ ^ 2 + Real.cos Φ ^ 2 = 1 := Real.sin_sq_add_cos_sq Φ
  have hf2_id : f₂ * Real.cos Φ * Real.cos Φ + f₂ * Real.sin Φ * Real.sin Φ = f₂ := by
    have : f₂ * Real.cos Φ * Real.cos Φ + f₂ * Real.sin Φ * Real.sin Φ =
        f₂ * (Real.sin Φ ^ 2 + Real.cos Φ ^ 2) := by ring
    rw [this, hsc, mul_one]
  dsimp only [G]
  rw [lift_typeFToDNormalMatrix_eq]
  rcases hε with rfl | rfl <;> rcases hκ with rfl | rfl <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [typeDMatrix_def, typeFMatrix_def, hcos, hsin] <;>
        linarith [hf2_id]

/-- Any curve admitting a standard Type F frame with curvatures `(f₁, f₂, f₃)` on `I` admits a
standard Type D frame with curvatures `(ε f₁, ε f₂ cos Φ, -κ f₂ sin Φ)` for any smooth
antiderivative `Φ` of `f₃` and any signs `ε, κ ∈ {1, -1}`. -/
theorem exists_stdTypeDFrameOn_of_stdTypeFFrameOn
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {F : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {f₁ f₂ f₃ Φ : ℝ → ℝ} {I : Set ℝ}
    (hF : IsStdTypeFFrameOn γ F f₁ f₂ f₃ I)
    (hΦ_smooth : ContDiffOn ℝ ∞ Φ I) (hΦ_deriv : ∀ s ∈ I, HasDerivAt Φ (f₃ s) s)
    {ε κ : ℝ} (hε : ε = 1 ∨ ε = -1) (hκ : κ = 1 ∨ κ = -1) :
    ∃ D : ℝ → Matrix (Fin 4) (Fin 4) ℝ,
      IsStdTypeDFrameOn γ D (fun s ↦ ε * f₁ s) (fun s ↦ ε * f₂ s * Real.cos (Φ s))
        (fun s ↦ -κ * f₂ s * Real.sin (Φ s)) I ∧
      ∀ s ∈ I, D s * (F s)⁻¹ = liftNormalMatrix (typeFToDNormalMatrix ε κ (-κ * ε * Φ s)) := by
  obtain ⟨hFc, hf₁, hf₂, hf₃, hFX⟩ := hF
  let θ : ℝ → ℝ := fun s ↦ -κ * ε * Φ s
  let G : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ liftNormalMatrix (typeFToDNormalMatrix ε κ (θ s))
  have hθ_smooth : ContDiffOn ℝ ∞ θ I := contDiffOn_const.mul hΦ_smooth
  have hG_smooth : ContDiffOn ℝ ∞ G I := by
    refine contDiffOn_liftNormalMatrix3 fun i j ↦ ?_
    have hcos_s : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (θ s)) I :=
      Real.contDiff_cos.comp_contDiffOn hθ_smooth
    have hsin_s : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (θ s)) I :=
      Real.contDiff_sin.comp_contDiffOn hθ_smooth
    fin_cases i <;> fin_cases j
    · simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ ε) I)
    · simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa using hcos_s
    · simpa using contDiffOn_const.mul hsin_s
    · simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa using hsin_s
    · simpa using (contDiffOn_const.mul hcos_s).neg
  have hG_orth : ∀ s ∈ I, G s ∈ Matrix.orthogonalGroup (Fin 4) ℝ := fun s _ ↦
    liftNormalMatrix_mem_orthogonalGroup_iff.mpr (typeFToDNormalMatrix_mem_orthogonalGroup hε hκ _)
  have hG_row0 : ∀ s ∈ I, G s 0 = Pi.single 0 1 := fun s _ ↦ by
    ext j; fin_cases j <;> simp [G, lift_typeFToDNormalMatrix_eq]
  let d₁ : ℝ → ℝ := fun s ↦ ε * f₁ s
  let d₂ : ℝ → ℝ := fun s ↦ ε * f₂ s * Real.cos (Φ s)
  let d₃ : ℝ → ℝ := fun s ↦ -κ * f₂ s * Real.sin (Φ s)
  have hd₁ : ContDiffOn ℝ ∞ d₁ I := contDiffOn_const.mul hf₁
  have hd₂ : ContDiffOn ℝ ∞ d₂ I :=
    (contDiffOn_const.mul hf₂).mul (Real.contDiff_cos.comp_contDiffOn hΦ_smooth)
  have hd₃ : ContDiffOn ℝ ∞ d₃ I :=
    (contDiffOn_const.mul hf₂).mul (Real.contDiff_sin.comp_contDiffOn hΦ_smooth)
  have hXD_smooth : ContDiffOn ℝ ∞ (fun s ↦ typeDMatrix (d₁ s) (d₂ s) (d₃ s)) I := by
    rw [contDiffOn_matrix4_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hd₁, hd₂, hd₃, hd₁.neg, hd₂.neg, hd₃.neg,
      contDiffOn_const]
  have hG_deriv : ∀ s ∈ I, HasDerivAt G
      (typeDMatrix (d₁ s) (d₂ s) (d₃ s) * G s - G s * typeFMatrix (f₁ s) (f₂ s) (f₃ s)) s :=
    fun s hs ↦ by
      have hθd : HasDerivAt θ (-κ * ε * f₃ s) s := (hΦ_deriv s hs).const_mul (-κ * ε)
      refine (hasDerivAt_lift_typeFToDNormalMatrix hθd).congr_deriv ?_
      exact typeFToD_gauge_ode hε hκ
  obtain ⟨hDc, hDX⟩ :=
    isCurveFrameOn_mul_of_frameTransform hFc hFX hG_smooth hG_orth hG_row0 hXD_smooth hG_deriv
  refine ⟨fun s ↦ G s * F s, ⟨hDc, hd₁, hd₂, hd₃, hDX⟩, fun s hs ↦ ?_⟩
  have hdet := isUnit_det_orth4 (hFc.2.1 s hs)
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (F s) hdet, Matrix.mul_one]

/-- Integral form of the Type F to Type D frame transformation using `Φ(s) = ∫ r in s₀..s, f₃ r`
from a basepoint `s₀ ∈ I`. -/
theorem exists_stdTypeDFrameOn_of_stdTypeFFrameOn_integral
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {F : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {f₁ f₂ f₃ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsConnected I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hF : IsStdTypeFFrameOn γ F f₁ f₂ f₃ I)
    {ε κ : ℝ} (hε : ε = 1 ∨ ε = -1) (hκ : κ = 1 ∨ κ = -1) :
    ∃ D : ℝ → Matrix (Fin 4) (Fin 4) ℝ,
      IsStdTypeDFrameOn γ D (fun s ↦ ε * f₁ s)
        (fun s ↦ ε * f₂ s * Real.cos (∫ r in s₀..s, f₃ r))
        (fun s ↦ -κ * f₂ s * Real.sin (∫ r in s₀..s, f₃ r)) I ∧
      ∀ s ∈ I, D s * (F s)⁻¹ =
        liftNormalMatrix (typeFToDNormalMatrix ε κ (-κ * ε * ∫ r in s₀..s, f₃ r)) := by
  let Φ : ℝ → ℝ := fun s ↦ ∫ r in s₀..s, f₃ r
  have hf₃_cont : ContinuousOn f₃ I := hF.2.2.2.1.continuousOn
  have hΦ_deriv : ∀ s ∈ I, HasDerivAt Φ (f₃ s) s := fun s hs ↦ by
    have hsub : uIcc s₀ s ⊆ I := hI_conn.isPreconnected.ordConnected.uIcc_subset hs₀ hs
    have hint : IntervalIntegrable f₃ MeasureTheory.volume s₀ s :=
      (hf₃_cont.mono hsub).intervalIntegrable
    have hcat : ContinuousAt f₃ s := hf₃_cont.continuousAt (hI_open.mem_nhds hs)
    have hmeas : StronglyMeasurableAtFilter f₃ (𝓝 s) MeasureTheory.volume :=
      hf₃_cont.stronglyMeasurableAtFilter hI_open s hs
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcat
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ I := (contDiffOn_infty_iff_deriv_of_isOpen hI_open).mpr
    ⟨fun s hs ↦ (hΦ_deriv s hs).differentiableAt.differentiableWithinAt,
     hF.2.2.2.1.congr fun s hs ↦ (hΦ_deriv s hs).deriv⟩
  exact exists_stdTypeDFrameOn_of_stdTypeFFrameOn hF hΦ_smooth hΦ_deriv hε hκ

end TypeFToTypeD

/-! ### Transformation from Bishop frames (Type B) to Type C frames -/

section BishopToTypeC

private lemma typeBToC_orth4 {ε θ : ℝ} (hε : ε = 1 ∨ ε = -1) :
    Matrix.of ![![1, 0, 0, 0], ![0, ε * Real.cos θ, 0, ε * Real.sin θ],
      ![0, 0, 1, 0], ![0, -Real.sin θ, 0, Real.cos θ]] ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  rcases hε with rfl | rfl <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four]
      all_goals linarith [sq (Real.sin θ), sq (Real.cos θ), hsc]

private lemma hasDerivAt_typeBToC_matrix {ε : ℝ} {θ : ℝ → ℝ} {θ' s : ℝ} (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun r ↦ Matrix.of ![![1, 0, 0, 0],
        ![0, ε * Real.cos (θ r), 0, ε * Real.sin (θ r)],
        ![0, 0, 1, 0], ![0, -Real.sin (θ r), 0, Real.cos (θ r)]])
      (Matrix.of ![![0, 0, 0, 0],
        ![0, -ε * θ' * Real.sin (θ s), 0, ε * θ' * Real.cos (θ s)],
        ![0, 0, 0, 0], ![0, -θ' * Real.cos (θ s), 0, -θ' * Real.sin (θ s)]]) s := by
  refine hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦ ?_
  have hcos := hasDerivAt_cos_comp hθ
  have hsin := hasDerivAt_sin_comp hθ
  have h11 : HasDerivAt (fun r ↦ ε * Real.cos (θ r)) (-ε * θ' * Real.sin (θ s)) s :=
    (hcos.const_mul ε).congr_deriv (by ring)
  have h13 : HasDerivAt (fun r ↦ ε * Real.sin (θ r)) (ε * θ' * Real.cos (θ s)) s :=
    (hsin.const_mul ε).congr_deriv (by ring)
  have h31 : HasDerivAt (fun r ↦ -Real.sin (θ r)) (-θ' * Real.cos (θ s)) s :=
    hsin.neg.congr_deriv (by ring)
  fin_cases i <;> fin_cases j
  · simpa using hasDerivAt_const s (1 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using h11
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using h13
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (1 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using h31
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hcos

private lemma typeBToC_gauge_ode {ε b₁ b₂ b₃ r θ θ' : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hr : 0 < r) (hcos : Real.cos θ = b₁ / r) (hsin : Real.sin θ = b₃ / r) :
    let G := Matrix.of ![![1, 0, 0, 0], ![0, ε * Real.cos θ, 0, ε * Real.sin θ],
      ![0, 0, 1, 0], ![0, -Real.sin θ, 0, Real.cos θ]]
    Matrix.of ![![0, 0, 0, 0], ![0, -ε * θ' * Real.sin θ, 0, ε * θ' * Real.cos θ],
      ![0, 0, 0, 0], ![0, -θ' * Real.cos θ, 0, -θ' * Real.sin θ]] =
      typeCMatrix (ε * r) b₂ (ε * θ') * G - G * bishopMatrix ![b₁, b₂, b₃] := by
  intro G
  have hr_ne : r ≠ 0 := hr.ne'
  have hb₁ : b₁ = r * Real.cos θ := by rw [hcos]; field_simp [hr_ne]
  have hb₃ : b₃ = r * Real.sin θ := by rw [hsin]; field_simp [hr_ne]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  rw [bishopMatrix4_of_vec]
  rcases hε with rfl | rfl <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [G, typeCMatrix_def, hb₁, hb₃]
      all_goals nlinarith [hsc]

/-- Given a Bishop frame `(B, b)` along `γ` on a nonempty open connected interval `I` whose
curvature vector `b(s)` is nowhere tangent to `(0, 1, 0)` (i.e., `(b₁(s), b₃(s)) ≠ (0, 0)` for all
`s ∈ I`), for each sign `ε ∈ {1, -1}` there exist smooth functions `c₁, c₂, c₃, θ` and a standard
Type C frame `C` along `γ` on `I` with `c₁ = ε √(b₁² + b₃²)`, `c₂ = b₂`,
`c₃ = ε (b₃' b₁ - b₃ b₁') / (b₁² + b₃²)`, `θ' = ε c₃`, and orthogonal gauge transformation
`C B⁻¹` rotating the first and third normal rows by angle `θ` with sign `ε`. -/
theorem exists_stdTypeCFrameOn_of_bishopFrameOn
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {B : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {b : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsConnected I)
    (hB : IsBishopFrameOn γ B b I)
    (hb_ne : ∀ s ∈ I, (b s 0, b s 2) ≠ (0, 0))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ c₁ c₂ c₃ θ : ℝ → ℝ, ∃ C : ℝ → Matrix (Fin 4) (Fin 4) ℝ,
      ContDiffOn ℝ ∞ c₁ I ∧ ContDiffOn ℝ ∞ c₂ I ∧ ContDiffOn ℝ ∞ c₃ I ∧
      ContDiffOn ℝ ∞ θ I ∧
      IsStdTypeCFrameOn γ C c₁ c₂ c₃ I ∧
      (∀ s ∈ I, c₁ s = ε * Real.sqrt (b s 0 ^ 2 + b s 2 ^ 2)) ∧
      (∀ s ∈ I, c₂ s = b s 1) ∧
      (∀ s ∈ I, c₃ s = ε * ((deriv (fun r ↦ b r 2) s * b s 0 -
        b s 2 * deriv (fun r ↦ b r 0) s) / (b s 0 ^ 2 + b s 2 ^ 2))) ∧
      (∀ s ∈ I, HasDerivAt θ (ε * c₃ s) s) ∧
      ∀ s ∈ I, C s * (B s)⁻¹ =
        Matrix.of ![![1, 0, 0, 0], ![0, ε * Real.cos (θ s), 0, ε * Real.sin (θ s)],
          ![0, 0, 1, 0], ![0, -Real.sin (θ s), 0, Real.cos (θ s)]] := by
  obtain ⟨hBc, hb_smooth, hBX⟩ := hB
  have hb0 : ContDiffOn ℝ ∞ (fun s ↦ b s 0) I := contDiffOn_pi.mp hb_smooth 0
  have hb1 : ContDiffOn ℝ ∞ (fun s ↦ b s 1) I := contDiffOn_pi.mp hb_smooth 1
  have hb2 : ContDiffOn ℝ ∞ (fun s ↦ b s 2) I := contDiffOn_pi.mp hb_smooth 2
  have hsum_pos : ∀ s ∈ I, 0 < b s 0 ^ 2 + b s 2 ^ 2 := fun s hs ↦ by
    have hne := hb_ne s hs
    have hnn : 0 ≤ b s 0 ^ 2 + b s 2 ^ 2 := by positivity
    refine lt_of_le_of_ne hnn fun h0 ↦ hne ?_
    have h0' : b s 0 ^ 2 + b s 2 ^ 2 = 0 := h0.symm
    have hb0_0 : b s 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (b s 2)])
    have hb2_0 : b s 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (b s 0)])
    exact Prod.ext hb0_0 hb2_0
  let rad : ℝ → ℝ := fun s ↦ Real.sqrt (b s 0 ^ 2 + b s 2 ^ 2)
  have hrad_pos : ∀ s ∈ I, 0 < rad s := fun s hs ↦ Real.sqrt_pos.mpr (hsum_pos s hs)
  have hrad_sq : ∀ s ∈ I, rad s ^ 2 = b s 0 ^ 2 + b s 2 ^ 2 := fun s hs ↦
    Real.sq_sqrt (hsum_pos s hs).le
  have hrad_smooth : ContDiffOn ℝ ∞ rad I :=
    ((hb0.pow 2).add (hb2.pow 2)).sqrt fun s hs ↦ (hsum_pos s hs).ne'
  let u₁ : ℝ → ℝ := fun s ↦ b s 0 / rad s
  let u₂ : ℝ → ℝ := fun s ↦ b s 2 / rad s
  have hu₁_smooth : ContDiffOn ℝ ∞ u₁ I := hb0.div hrad_smooth fun s hs ↦ (hrad_pos s hs).ne'
  have hu₂_smooth : ContDiffOn ℝ ∞ u₂ I := hb2.div hrad_smooth fun s hs ↦ (hrad_pos s hs).ne'
  have hunit : ∀ s ∈ I, u₁ s ^ 2 + u₂ s ^ 2 = 1 := fun s hs ↦ by
    dsimp only [u₁, u₂]
    rw [div_pow, div_pow, ← add_div, hrad_sq s hs, div_self (hsum_pos s hs).ne']
  obtain ⟨θ, hθ_smooth, hθ_trig, hθ_deriv_u⟩ :=
    exists_contDiffOn_angle_lift hI_open hI_conn hu₁_smooth hu₂_smooth hunit
  let c₁ : ℝ → ℝ := fun s ↦ ε * rad s
  let c₂ : ℝ → ℝ := fun s ↦ b s 1
  let c₃ : ℝ → ℝ := fun s ↦ ε * ((deriv (fun r ↦ b r 2) s * b s 0 -
    b s 2 * deriv (fun r ↦ b r 0) s) / (b s 0 ^ 2 + b s 2 ^ 2))
  have hθ_deriv : ∀ s ∈ I, HasDerivAt θ (ε * c₃ s) s := fun s hs ↦ by
    have hd0 : HasDerivAt (fun r ↦ b r 0) (deriv (fun r ↦ b r 0) s) s :=
      ((hb0.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (fun r ↦ b r 2) (deriv (fun r ↦ b r 2) s) s :=
      ((hb2.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hdr : HasDerivAt rad (deriv rad s) s :=
      ((hrad_smooth.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hrne : rad s ≠ 0 := (hrad_pos s hs).ne'
    have hdu₁ : deriv u₁ s = (deriv (fun r ↦ b r 0) s * rad s - b s 0 * deriv rad s) / rad s ^ 2 :=
      (hd0.div hdr hrne).deriv
    have hdu₂ : deriv u₂ s = (deriv (fun r ↦ b r 2) s * rad s - b s 2 * deriv rad s) / rad s ^ 2 :=
      (hd2.div hdr hrne).deriv
    refine (hθ_deriv_u s hs).congr_deriv ?_
    dsimp only [u₁, u₂, c₃]
    rw [hdu₁, hdu₂, ← hrad_sq s hs]
    have hε2 : ε * ε = 1 := sign_mul_self hε
    calc b s 0 / rad s * ((deriv (fun r ↦ b r 2) s * rad s - b s 2 * deriv rad s) / rad s ^ 2) -
          b s 2 / rad s * ((deriv (fun r ↦ b r 0) s * rad s - b s 0 * deriv rad s) / rad s ^ 2)
        = (deriv (fun r ↦ b r 2) s * b s 0 - b s 2 * deriv (fun r ↦ b r 0) s) / rad s ^ 2 := by
            field_simp [hrne]; ring
      _ = ε * (ε * ((deriv (fun r ↦ b r 2) s * b s 0 -
            b s 2 * deriv (fun r ↦ b r 0) s) / rad s ^ 2)) := by
            rw [← mul_assoc, hε2, one_mul]
  have hc₁_smooth : ContDiffOn ℝ ∞ c₁ I := contDiffOn_const.mul hrad_smooth
  have hc₂_smooth : ContDiffOn ℝ ∞ c₂ I := hb1
  have hc₃_smooth : ContDiffOn ℝ ∞ c₃ I := by
    have hdb0 : ContDiffOn ℝ ∞ (deriv (fun r ↦ b r 0)) I := hb0.deriv_of_isOpen hI_open (by simp)
    have hdb2 : ContDiffOn ℝ ∞ (deriv (fun r ↦ b r 2)) I := hb2.deriv_of_isOpen hI_open (by simp)
    exact contDiffOn_const.mul
      (((hdb2.mul hb0).sub (hb2.mul hdb0)).div ((hb0.pow 2).add (hb2.pow 2))
        fun s hs ↦ (hsum_pos s hs).ne')
  let G : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ Matrix.of ![![1, 0, 0, 0],
    ![0, ε * Real.cos (θ s), 0, ε * Real.sin (θ s)], ![0, 0, 1, 0],
    ![0, -Real.sin (θ s), 0, Real.cos (θ s)]]
  have hG_smooth : ContDiffOn ℝ ∞ G I := by
    rw [contDiffOn_matrix4_iff]
    intro i j
    have hcos_s : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (θ s)) I :=
      Real.contDiff_cos.comp_contDiffOn hθ_smooth
    have hsin_s : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (θ s)) I :=
      Real.contDiff_sin.comp_contDiffOn hθ_smooth
    fin_cases i <;> fin_cases j
    · simpa [G] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (1 : ℝ)) I)
    · simpa [G] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa [G] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa [G] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa [G] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa [G] using contDiffOn_const.mul hcos_s
    · simpa [G] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa [G] using contDiffOn_const.mul hsin_s
    · simpa [G] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa [G] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa [G] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (1 : ℝ)) I)
    · simpa [G] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa [G] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa [G] using hsin_s.neg
    · simpa [G] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) I)
    · simpa [G] using hcos_s
  have hG_orth : ∀ s ∈ I, G s ∈ Matrix.orthogonalGroup (Fin 4) ℝ := fun s _ ↦ typeBToC_orth4 hε
  have hG_row0 : ∀ s ∈ I, G s 0 = Pi.single 0 1 := fun s _ ↦ by
    ext j; fin_cases j <;> simp [G]
  have hXC_smooth : ContDiffOn ℝ ∞ (fun s ↦ typeCMatrix (c₁ s) (c₂ s) (c₃ s)) I := by
    rw [contDiffOn_matrix4_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hc₁_smooth, hc₂_smooth, hc₃_smooth,
      hc₁_smooth.neg, hc₂_smooth.neg, hc₃_smooth.neg, contDiffOn_const]
  have hG_deriv : ∀ s ∈ I, HasDerivAt G
      (typeCMatrix (c₁ s) (c₂ s) (c₃ s) * G s - G s * bishopMatrix (b s)) s := fun s hs ↦ by
    refine (hasDerivAt_typeBToC_matrix (hθ_deriv s hs)).congr_deriv ?_
    have hb_eq : b s = ![b s 0, b s 1, b s 2] := by ext k; fin_cases k <;> rfl
    have hε2 : ε * ε = 1 := sign_mul_self hε
    have hc3_eq : c₃ s = ε * (ε * c₃ s) := by rw [← mul_assoc, hε2, one_mul]
    rw [hb_eq]
    conv_rhs => rw [hc3_eq]
    exact typeBToC_gauge_ode hε (hrad_pos s hs) (hθ_trig s hs).1 (hθ_trig s hs).2
  obtain ⟨hCc, hCX⟩ :=
    isCurveFrameOn_mul_of_frameTransform hBc hBX hG_smooth hG_orth hG_row0 hXC_smooth hG_deriv
  refine ⟨c₁, c₂, c₃, θ, fun s ↦ G s * B s, hc₁_smooth, hc₂_smooth, hc₃_smooth, hθ_smooth,
    ⟨hCc, hc₁_smooth, hc₂_smooth, hc₃_smooth, hCX⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hθ_deriv, fun s hs ↦ ?_⟩
  have hdet := isUnit_det_orth4 (hBc.2.1 s hs)
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (B s) hdet, Matrix.mul_one]

end BishopToTypeC

/-! ### $\mathrm{O}(3)$ classification of Bishop frames in $\mathbb{R}^4$ -/

section BishopClassification4

/-- Specialization of the $\mathrm{O}(n)$-classification of Bishop frames to $\mathbb{R}^4$
($n = 3$). -/
theorem isBishopFrame4On_iff_exists_orthogonal {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {B B₁ X₁ : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {b : ℝ → Fin 3 → ℝ}
    (hB : IsBishopFrameOn γ B b I) (hB₁ : IsCurveFrameOn γ B₁ I)
    (hX₁ : HasFrameCoeffMatrixOn B₁ X₁ I) :
    (∃ b₁, IsBishopFrameOn γ B₁ b₁ I ∧ ∀ s ∈ I, X₁ s = bishopMatrix (b₁ s)) ↔
      ∃ Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
        (∀ s ∈ I, B₁ s = liftNormalMatrix Q * B s) ∧
        ∀ s ∈ I, X₁ s = liftNormalMatrix Q * bishopMatrix (b s) * (liftNormalMatrix Q)⁻¹ :=
  isBishopFrameOn_iff_exists_orthogonal hI_open hI_conn hB hB₁ hX₁

/-- Left multiplication of a Bishop frame `(B, b)` in $\mathbb{R}^4$ by `diag(1, Q)` for any
`Q ∈ O(3)` yields a Bishop frame `(diag(1, Q) B, Q b)` with conjugated coefficient matrix. -/
theorem isBishopFrame4On_conj_orthogonal {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {B : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {b : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hB : IsBishopFrameOn γ B b I) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    IsBishopFrameOn γ (fun s ↦ liftNormalMatrix Q * B s) (fun s ↦ Q *ᵥ b s) I ∧
      ∀ s ∈ I, bishopMatrix (Q *ᵥ b s) =
        liftNormalMatrix Q * bishopMatrix (b s) * (liftNormalMatrix Q)⁻¹ := by
  have hb₁_smooth : ContDiffOn ℝ ∞ (fun s ↦ Q *ᵥ b s) I := contDiffOn_pi.mpr fun i ↦ by
    have hsum : ContDiffOn ℝ ∞ (fun s ↦ ∑ j : Fin 3, Q i j * b s j) I :=
      ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (contDiffOn_pi.mp hB.2.1 j)
    exact hsum.congr fun _ _ ↦ rfl
  have hconj : ∀ s, bishopMatrix (Q *ᵥ b s) =
      liftNormalMatrix Q * bishopMatrix (b s) * (liftNormalMatrix Q)⁻¹ := fun s ↦
    (liftNormalMatrix_mul_bishopMatrix_mul_inv hQ (b s)).symm
  have hX₁_smooth : ContDiffOn ℝ ∞ (fun s ↦ bishopMatrix (Q *ᵥ b s)) I := by
    rw [contDiffOn_matrix4_iff]
    intro i j
    have h0 : ContDiffOn ℝ ∞ (fun s ↦ (Q *ᵥ b s) 0) I := contDiffOn_pi.mp hb₁_smooth 0
    have h1 : ContDiffOn ℝ ∞ (fun s ↦ (Q *ᵥ b s) 1) I := contDiffOn_pi.mp hb₁_smooth 1
    have h2 : ContDiffOn ℝ ∞ (fun s ↦ (Q *ᵥ b s) 2) I := contDiffOn_pi.mp hb₁_smooth 2
    simp_rw [bishopMatrix4_of_vec]
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h0.neg, h1.neg, h2.neg, contDiffOn_const]
  have hX₁_deriv : ∀ s ∈ I, HasDerivAt (fun r ↦ liftNormalMatrix Q * B r)
      (bishopMatrix (Q *ᵥ b s) * (liftNormalMatrix Q * B s)) s := fun s hs ↦ by
    refine ((hasDerivAt_const s (liftNormalMatrix Q)).mul (hB.2.2.2 s hs)).congr_deriv ?_
    have hdet := isUnit_det_orth4 (liftNormalMatrix_mem_orthogonalGroup_iff.mpr hQ)
    simp only [zero_mul, zero_add, hconj s]
    calc liftNormalMatrix Q * (bishopMatrix (b s) * B s)
        = liftNormalMatrix Q * bishopMatrix (b s) *
            ((liftNormalMatrix Q)⁻¹ * liftNormalMatrix Q) * B s := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.mul_assoc]
      _ = liftNormalMatrix Q * bishopMatrix (b s) * (liftNormalMatrix Q)⁻¹ *
            (liftNormalMatrix Q * B s) := by
          simp only [Matrix.mul_assoc]
  exact ⟨⟨isCurveFrameOn_liftNormalMatrix_mul hB.1 contDiffOn_const fun _ _ ↦ hQ,
    hb₁_smooth, hX₁_smooth, hX₁_deriv⟩, fun s _ ↦ hconj s⟩

/-- Existence phrasing of Bishop frame rotation by `Q ∈ O(3)` in $\mathbb{R}^4$. -/
theorem exists_isBishopFrame4On_conj_orthogonal {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {B : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {b : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hB : IsBishopFrameOn γ B b I) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∃ B₁ b₁, IsBishopFrameOn γ B₁ b₁ I ∧
      (∀ s ∈ I, B₁ s = liftNormalMatrix Q * B s) ∧
      (∀ s ∈ I, b₁ s = Q *ᵥ b s) ∧
      ∀ s ∈ I, bishopMatrix (b₁ s) =
        liftNormalMatrix Q * bishopMatrix (b s) * (liftNormalMatrix Q)⁻¹ := by
  obtain ⟨hB₁, hconj⟩ := isBishopFrame4On_conj_orthogonal hB hQ
  exact ⟨_, _, hB₁, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hconj⟩

end BishopClassification4

/-! ### Existence of Type C and Type D frames on 2-regular curves (Theorems 3.5 and 1.4) -/

section ExistenceOnTwoRegular

private lemma exists_orthogonal3_with_row_one {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ = 1) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ, frameRow Q 1 = ξ := by
  obtain ⟨Q₀, hQ₀_orth, hQ₀_row0⟩ := exists_orthogonal_with_row_zero hξ
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  have hP_orth : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨P * Q₀, Submonoid.mul_mem _ hP_orth hQ₀_orth, ?_⟩
  rw [← hQ₀_row0]
  ext j
  simp [P, frameRow_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

private lemma exists_unit_not_collinear_with_bishop3 {I : Set ℝ}
    {b : ℝ → Fin 3 → ℝ} (hb_smooth : ContDiffOn ℝ ∞ b I) (hb_ne : ∀ s ∈ I, b s ≠ 0) :
    ∃ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ = 1 ∧
      ∀ s ∈ I, ∀ t : ℝ, toLp 2 (b s) ≠ t • ξ := by
  let bVec : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ toLp 2 (b s)
  have hbVec_smooth : ContDiffOn ℝ ∞ bVec I := contDiffOn_euclidean.mpr (contDiffOn_pi.mp hb_smooth)
  let Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ p.ofLp 1 • bVec (p.ofLp 0)
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {p | p.ofLp 0 ∈ I ∧ p.ofLp 2 = 0}
  have hΦ_diff : DifferentiableOn ℝ Φ S := by
    have hp0 : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p.ofLp 0) :=
      (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).differentiable
    have hp1 : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p.ofLp 1) :=
      (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).differentiable
    have hbVec_diff : DifferentiableOn ℝ bVec I :=
      hbVec_smooth.differentiableOn (by simp)
    have hcomp : DifferentiableOn ℝ (fun p ↦ bVec (p.ofLp 0)) S :=
      hbVec_diff.comp hp0.differentiableOn fun _ hp ↦ hp.1
    exact hp1.differentiableOn.smul hcomp
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2).toLinearMap
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hmem : (toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ W := by rw [htop]; trivial
    simp [W] at hmem
  have hS_sub : S ⊆ (W : Set (EuclideanSpace ℝ (Fin 3))) := fun _ hp ↦ hp.2
  have hS_null : MeasureTheory.volume S = 0 :=
    MeasureTheory.measure_mono_null hS_sub
      (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume W hW_ne_top)
  have hΦS_null : MeasureTheory.volume (Φ '' S) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      (μ := MeasureTheory.volume) hΦ_diff hS_null
  have hball_pos : 0 < MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Metric.measure_ball_pos MeasureTheory.volume 0 zero_lt_one
  have hdiff_ne : ((Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}) \ Φ '' S).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ ({0} ∪ Φ '' S) := by
      intro x hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        by_contra hxΦ
        have hmem : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}) \ Φ '' S :=
          ⟨⟨hx, hx0⟩, hxΦ⟩
        rw [hemp] at hmem
        exact hmem
    have hzero : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 :=
      MeasureTheory.measure_mono_null hsub
        (MeasureTheory.measure_union_null (MeasureTheory.measure_singleton 0) hΦS_null)
    exact hball_pos.ne' hzero
  obtain ⟨v, ⟨_, hv_ne⟩, hv_not_img⟩ := hdiff_ne
  let ξ : EuclideanSpace ℝ (Fin 3) := ‖v‖⁻¹ • v
  have hξ_norm : ‖ξ‖ = 1 := norm_smul_inv_norm hv_ne
  refine ⟨ξ, hξ_norm, fun s hs t heq ↦ ?_⟩
  have ht_ne : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at heq
    exact hb_ne s hs (funext fun i ↦ congrFun (congrArg ofLp heq) i)
  let p : EuclideanSpace ℝ (Fin 3) := toLp 2 ![s, t⁻¹ * ‖v‖, 0]
  have hpS : p ∈ S := ⟨hs, rfl⟩
  have hΦp : Φ p = v := by
    change (t⁻¹ * ‖v‖) • toLp 2 (b s) = v
    rw [heq, smul_smul, show t⁻¹ * ‖v‖ * t = ‖v‖ by field_simp [ht_ne],
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv_ne), one_smul]
  exact hv_not_img ⟨p, hpS, hΦp⟩

private lemma bishop3_ne_zero_of_isTwoRegularCurveOn {I : Set ℝ} (hI_open : IsOpen I)
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} (hγ : IsTwoRegularCurveOn γ I)
    {B : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {b : ℝ → Fin 3 → ℝ}
    (hB : IsBishopFrameOn γ B b I) :
    ∀ s ∈ I, b s ≠ 0 := fun s hs hb0 ↦ by
  apply hγ.2 s hs
  rw [deriv_curveTangent_eq_frameRow_mul hI_open hB.1 hB.2.2 hs, hb0, bishopMatrix4_of_vec]
  ext j
  simp [frameRow_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

/-- Every $2$-regular curve $\gamma$ in $\mathbb{R}^4$ on a nonempty open connected interval $I$
admits a generalized Bishop frame of Type C on $I$. -/
theorem IsTwoRegularCurveOn.admitsTypeCFrameOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : IsTwoRegularCurveOn γ I) :
    AdmitsTypeCFrameOn γ I := by
  obtain ⟨B, b, hB⟩ := hγ.1.admitsBishopFrameOn hI_open hI_conn
  have hb_ne := bishop3_ne_zero_of_isTwoRegularCurveOn hI_open hγ hB
  obtain ⟨ξ, hξ_norm, hξ_avoid⟩ := exists_unit_not_collinear_with_bishop3 hB.2.1 hb_ne
  obtain ⟨Q, hQ_orth, hQ_row1⟩ := exists_orthogonal3_with_row_one hξ_norm
  obtain ⟨hBQ, _⟩ := isBishopFrame4On_conj_orthogonal hB hQ_orth
  have hQb_avoid : ∀ s ∈ I, ((Q *ᵥ b s) 0, (Q *ᵥ b s) 2) ≠ (0, 0) := fun s hs hpair ↦ by
    have h0 : (Q *ᵥ b s) 0 = 0 := congrArg Prod.fst hpair
    have h2 : (Q *ᵥ b s) 2 = 0 := congrArg Prod.snd hpair
    have hexp := eq_sum_inner_frameRow hQ_orth (toLp 2 (b s))
    have hinner : ∀ i : Fin 3, ⟪frameRow Q i, toLp 2 (b s)⟫ = (Q *ᵥ b s) i := fun i ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    rw [Fin.sum_univ_three, hinner 0, hinner 1, hinner 2, h0, h2, zero_smul, zero_smul,
      zero_add, add_zero, hQ_row1] at hexp
    exact hξ_avoid s hs ((Q *ᵥ b s) 1) hexp
  obtain ⟨c₁, c₂, c₃, _, C, _, _, _, _, hC, _, _, _, _, _⟩ :=
    exists_stdTypeCFrameOn_of_bishopFrameOn hI_open hI_conn hBQ hQb_avoid (Or.inl rfl)
  exact ⟨C, 1, c₁, c₂, c₃, by simpa only [normalPermMatrix_one, one_mul] using hC⟩

/-- Every $2$-regular curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ admits a generalized Bishop
frame of Type C on $\mathbb{R}$. -/
theorem IsTwoRegularCurve.admitsTypeCFrame {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : IsTwoRegularCurve γ) : AdmitsTypeCFrame γ :=
  IsTwoRegularCurveOn.admitsTypeCFrameOn isOpen_univ isConnected_univ hγ

/-- Every $2$-regular curve $\gamma$ in $\mathbb{R}^4$ on a nonempty open connected interval $I$
admits generalized Bishop frames of Type C and Type D on $I$. -/
theorem IsTwoRegularCurveOn.admitsTypeCFrameOn_and_admitsTypeDFrameOn {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsConnected I) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : IsTwoRegularCurveOn γ I) :
    AdmitsTypeCFrameOn γ I ∧ AdmitsTypeDFrameOn γ I :=
  ⟨IsTwoRegularCurveOn.admitsTypeCFrameOn hI_open hI_conn hγ,
    IsTwoRegularCurveOn.admitsTypeDFrameOn hI_open hI_conn hγ⟩

/-- Every $2$-regular curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ admits generalized Bishop frames
of Type C and Type D on $\mathbb{R}$. -/
theorem IsTwoRegularCurve.admitsTypeCFrame_and_admitsTypeDFrame
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} (hγ : IsTwoRegularCurve γ) :
    AdmitsTypeCFrame γ ∧ AdmitsTypeDFrame γ :=
  IsTwoRegularCurveOn.admitsTypeCFrameOn_and_admitsTypeDFrameOn isOpen_univ isConnected_univ hγ

end ExistenceOnTwoRegular

/-! ### Hierarchy of generalized Bishop frames -/

section FrameHierarchy

/-- If a $2$-regular curve $\gamma$ in $\mathbb{R}^4$ on a nonempty open connected interval $I$
admits a frame of Type F, then it admits generalized Bishop frames of all four types B, C, D, and F
on $I$. -/
theorem IsTwoRegularCurveOn.admitsAllTypes_of_admitsTypeFFrameOn {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsConnected I) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : IsTwoRegularCurveOn γ I) (hF : AdmitsTypeFFrameOn γ I) :
    AdmitsTypeBFrameOn γ I ∧ AdmitsTypeCFrameOn γ I ∧
      AdmitsTypeDFrameOn γ I ∧ AdmitsTypeFFrameOn γ I := by
  obtain ⟨s₀, hs₀⟩ := hI_conn.nonempty
  obtain ⟨F, f₁, f₂, f₃, hStdF⟩ := admitsTypeFFrameOn_iff_exists_isStdTypeFFrameOn.mp hF
  obtain ⟨D, hStdD, _⟩ := exists_stdTypeDFrameOn_of_stdTypeFFrameOn_integral
    hI_open hI_conn hs₀ hStdF (Or.inl rfl) (Or.inl rfl)
  refine ⟨admitsTypeBFrameOn_iff_admitsBishopFrameOn.mpr
      (hγ.1.admitsBishopFrameOn hI_open hI_conn),
    IsTwoRegularCurveOn.admitsTypeCFrameOn hI_open hI_conn hγ,
    admitsTypeDFrameOn_iff_exists_isStdTypeDFrameOn.mpr ⟨D, _, _, _, hStdD⟩,
    hF⟩

/-- If a global $2$-regular curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ admits a frame of Type F,
then it admits generalized Bishop frames of all four types B, C, D, and F on $\mathbb{R}$. -/
theorem IsTwoRegularCurve.admitsAllTypes_of_admitsTypeFFrame
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} (hγ : IsTwoRegularCurve γ)
    (hF : AdmitsTypeFFrame γ) :
    AdmitsTypeBFrame γ ∧ AdmitsTypeCFrame γ ∧ AdmitsTypeDFrame γ ∧ AdmitsTypeFFrame γ :=
  IsTwoRegularCurveOn.admitsAllTypes_of_admitsTypeFFrameOn isOpen_univ isConnected_univ hγ hF

/-- If a regular curve $\gamma$ in $\mathbb{R}^4$ on a nonempty open connected interval $I$ admits
a Frenet frame, then it admits generalized Bishop frames of all four types B, C, D, and F on
$I$. -/
theorem IsRegularCurveOn.admitsAllTypes_of_admitsFrenetFrame4On {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsConnected I) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : IsRegularCurveOn γ I) (hFr : AdmitsFrenetFrame4On γ I) :
    AdmitsTypeBFrameOn γ I ∧ AdmitsTypeCFrameOn γ I ∧
      AdmitsTypeDFrameOn γ I ∧ AdmitsTypeFFrameOn γ I := by
  have hγ2 : IsTwoRegularCurveOn γ I :=
    IsRegularCurveOn.isTwoRegularCurveOn_of_admitsFrenetFrame4On hI_open hγ hFr
  obtain ⟨Z, f₁, f₂, f₃, hStdF, _, _⟩ := hFr
  have hF : AdmitsTypeFFrameOn γ I :=
    admitsTypeFFrameOn_iff_exists_isStdTypeFFrameOn.mpr ⟨Z, f₁, f₂, f₃, hStdF⟩
  exact IsTwoRegularCurveOn.admitsAllTypes_of_admitsTypeFFrameOn hI_open hI_conn hγ2 hF

/-- If a global regular curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ admits a Frenet frame, then it
admits generalized Bishop frames of all four types B, C, D, and F on $\mathbb{R}$. -/
theorem IsRegularCurve.admitsAllTypes_of_admitsFrenetFrame4
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} (hγ : IsRegularCurve γ)
    (hFr : AdmitsFrenetFrame4 γ) :
    AdmitsTypeBFrame γ ∧ AdmitsTypeCFrame γ ∧ AdmitsTypeDFrame γ ∧ AdmitsTypeFFrame γ :=
  IsRegularCurveOn.admitsAllTypes_of_admitsFrenetFrame4On isOpen_univ isConnected_univ hγ hFr

end FrameHierarchy

end Papers.arxiv_2201_03022
