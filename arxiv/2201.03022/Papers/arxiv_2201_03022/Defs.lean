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

public import PaperLib.Geometry.DifferentialGeometry.BishopFrame

/-!
# Generalized Bishop Frames on Curves in Euclidean 4-Space: Definitions and Orbit Classification

Foundational definitions, normal row permutations, and the $\mathfrak{S}_3$-orbit classification of
the $16$ nondegenerate upper-triangular support patterns for generalized Bishop frames of Types B,
C, D, and F on regular curves in $\mathbb{R}^4$ from Sections 1–2 of Nomoto–Nozawa
(`arXiv:2201.03022v1`).

## Main declarations

- `Papers.arxiv_2201_03022.frameOfRows4`, `Papers.arxiv_2201_03022.liftNormalPerm`,
  `Papers.arxiv_2201_03022.normalPermMatrix`, `Papers.arxiv_2201_03022.upperTriPairs4`,
  `Papers.arxiv_2201_03022.HasUpperSupportIn`,
  `Papers.arxiv_2201_03022.IsGeneralizedBishopFrameOn`,
  `Papers.arxiv_2201_03022.IsGeneralizedBishopFrame`,
  `Papers.arxiv_2201_03022.card_upperTri_nonzero_le_three_of_isGeneralizedBishopFrameOn`.
- `Papers.arxiv_2201_03022.typeBMatrix`, `Papers.arxiv_2201_03022.typeCMatrix`,
  `Papers.arxiv_2201_03022.typeDMatrix`, `Papers.arxiv_2201_03022.typeFMatrix`.
- `Papers.arxiv_2201_03022.IsStdTypeBFrameOn`, `Papers.arxiv_2201_03022.IsStdTypeCFrameOn`,
  `Papers.arxiv_2201_03022.IsStdTypeDFrameOn`, `Papers.arxiv_2201_03022.IsStdTypeFFrameOn`,
  `Papers.arxiv_2201_03022.IsFrenetFrame4On`, `Papers.arxiv_2201_03022.AdmitsFrenetFrame4On`,
  `Papers.arxiv_2201_03022.IsTypeBFrameOn`, `Papers.arxiv_2201_03022.IsTypeCFrameOn`,
  `Papers.arxiv_2201_03022.IsTypeDFrameOn`, `Papers.arxiv_2201_03022.IsTypeFFrameOn`,
  `Papers.arxiv_2201_03022.AdmitsTypeBFrameOn`, `Papers.arxiv_2201_03022.AdmitsTypeCFrameOn`,
  `Papers.arxiv_2201_03022.AdmitsTypeDFrameOn`, `Papers.arxiv_2201_03022.AdmitsTypeFFrameOn`.
- `Papers.arxiv_2201_03022.nondegUpperPatterns4`, `Papers.arxiv_2201_03022.typeBPatterns4`,
  `Papers.arxiv_2201_03022.typeCPatterns4`, `Papers.arxiv_2201_03022.typeDPatterns4`,
  `Papers.arxiv_2201_03022.typeFPatterns4`, `Papers.arxiv_2201_03022.disjoint_typePatterns4`,
  `Papers.arxiv_2201_03022.nondegUpperPatterns4_eq_union`.

## Source correspondence

- Section 1, Definition 1.1 & Types B/C/D/F (`main.tex`,
  lines 215–251): `IsGeneralizedBishopFrameOn`, `typeBMatrix`, `typeCMatrix`, `typeDMatrix`,
  `typeFMatrix`, `IsTypeBFrameOn`, `IsTypeCFrameOn`, `IsTypeDFrameOn`, `IsTypeFFrameOn`,
  `IsFrenetFrame4On`, `isTypeBFrameOn_iff_exists_isBishopFrameOn`.
- Section 2 (, lines 332–443): `nondegUpperPatterns4`,
  `card_nondegUpperPatterns4`, `disjoint_typePatterns4`, `nondegUpperPatterns4_eq_union`,
  `admitsTypeBFrameOn_perm_iff`, `admitsTypeCFrameOn_perm_iff`, `admitsTypeDFrameOn_perm_iff`,
  `admitsTypeFFrameOn_perm_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open InnerProductGeometry Matrix Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2201_03022

/-! ### Row frames, normal row permutations, and shared curve lemmas -/

section FrameRowsAndPerms

/-- Assemble four vector fields `v₀, v₁, v₂, v₃` in `ℝ⁴` into a $4 \times 4$ row-frame matrix. -/
def frameOfRows4 (v₀ v₁ v₂ v₃ : ℝ → EuclideanSpace ℝ (Fin 4)) (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![(v₀ s).ofLp, (v₁ s).ofLp, (v₂ s).ofLp, (v₃ s).ofLp]

lemma frameOfRows4_def (v₀ v₁ v₂ v₃ : ℝ → EuclideanSpace ℝ (Fin 4)) (s : ℝ) :
    frameOfRows4 v₀ v₁ v₂ v₃ s =
      Matrix.of ![(v₀ s).ofLp, (v₁ s).ofLp, (v₂ s).ofLp, (v₃ s).ofLp] := rfl

@[simp, grind =] lemma frameRow_frameOfRows4_zero (v₀ v₁ v₂ v₃ : ℝ → EuclideanSpace ℝ (Fin 4))
    (s : ℝ) : frameRow (frameOfRows4 v₀ v₁ v₂ v₃ s) 0 = v₀ s := by ext j; rfl
@[simp, grind =] lemma frameRow_frameOfRows4_one (v₀ v₁ v₂ v₃ : ℝ → EuclideanSpace ℝ (Fin 4))
    (s : ℝ) : frameRow (frameOfRows4 v₀ v₁ v₂ v₃ s) 1 = v₁ s := by ext j; rfl
@[simp, grind =] lemma frameRow_frameOfRows4_two (v₀ v₁ v₂ v₃ : ℝ → EuclideanSpace ℝ (Fin 4))
    (s : ℝ) : frameRow (frameOfRows4 v₀ v₁ v₂ v₃ s) 2 = v₂ s := by ext j; rfl
@[simp, grind =] lemma frameRow_frameOfRows4_three (v₀ v₁ v₂ v₃ : ℝ → EuclideanSpace ℝ (Fin 4))
    (s : ℝ) : frameRow (frameOfRows4 v₀ v₁ v₂ v₃ s) 3 = v₃ s := by ext j; rfl

/-- Bounded linear equivalence packaging `Matrix.of` on $4 \times 4$ real matrices. -/
noncomputable def ofMatrix4CLM : (Fin 4 → Fin 4 → ℝ) →L[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 4 fun f ↦ by
      have hsup : ((Finset.univ : Finset (Fin 4)).sup fun i ↦ ∑ j : Fin 4, ‖f i j‖₊) ≤
          (4 : NNReal) * ‖f‖₊ := Finset.sup_le fun i _ ↦
        (Finset.sum_le_sum fun j _ ↦
          (nnNorm_le_pi_nnNorm (f i) j).trans (nnNorm_le_pi_nnNorm f i)).trans (by simp)
      change ‖Matrix.of f‖ ≤ (4 : ℝ) * ‖f‖
      rw [Matrix.linfty_opNorm_def]; exact_mod_cast hsup

/-- Smoothness of `frameOfRows4` from smoothness of its four component vector fields. -/
theorem contDiffOn_frameOfRows4 {v₀ v₁ v₂ v₃ : ℝ → EuclideanSpace ℝ (Fin 4)} {I : Set ℝ}
    (hv₀ : ContDiffOn ℝ ∞ v₀ I) (hv₁ : ContDiffOn ℝ ∞ v₁ I)
    (hv₂ : ContDiffOn ℝ ∞ v₂ I) (hv₃ : ContDiffOn ℝ ∞ v₃ I) :
    ContDiffOn ℝ ∞ (frameOfRows4 v₀ v₁ v₂ v₃) I := by
  refine ofMatrix4CLM.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr
    fun j ↦ ?_)
  fin_cases i <;> first | exact contDiffOn_euclidean.mp hv₀ j |
    exact contDiffOn_euclidean.mp hv₁ j |
    exact contDiffOn_euclidean.mp hv₂ j | exact contDiffOn_euclidean.mp hv₃ j

/-- Smoothness of row `i` of a $C^\infty$ matrix-valued map on `I`. -/
theorem contDiffOn_frameRow {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ}
    (hZ : ContDiffOn ℝ ∞ Z I) (i : Fin 4) : ContDiffOn ℝ ∞ (fun s ↦ frameRow (Z s) i) I := by
  refine contDiffOn_euclidean.mpr fun j ↦ ?_
  let e : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖; simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm M i j
  exact e.contDiff.comp_contDiffOn hZ

/-- Lift `σ ∈ Equiv.Perm (Fin 3)` to `Equiv.Perm (Fin 4)` fixing `0` and sending
`i.succ ↦ (σ i).succ`. -/
def liftNormalPerm (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
  left_inv i := by refine Fin.cases rfl (fun i' ↦ by simp) i
  right_inv i := by refine Fin.cases rfl (fun i' ↦ by simp) i

lemma liftNormalPerm_def (σ : Equiv.Perm (Fin 3)) :
    liftNormalPerm σ = ⟨Fin.cases 0 (fun i ↦ (σ i).succ), Fin.cases 0 (fun i ↦ (σ.symm i).succ),
      fun i ↦ Fin.cases rfl (fun i' ↦ by simp) i,
      fun i ↦ Fin.cases rfl (fun i' ↦ by simp) i⟩ := rfl

@[simp, grind =] lemma liftNormalPerm_zero (σ : Equiv.Perm (Fin 3)) : liftNormalPerm σ 0 = 0 := rfl
@[simp, grind =] lemma liftNormalPerm_succ (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    liftNormalPerm σ i.succ = (σ i).succ := rfl
@[simp] lemma liftNormalPerm_one : liftNormalPerm (1 : Equiv.Perm (Fin 3)) = 1 := by
  ext i; refine Fin.cases rfl (fun i' ↦ by simp) i
@[simp] lemma liftNormalPerm_mul (σ τ : Equiv.Perm (Fin 3)) :
    liftNormalPerm (σ * τ) = liftNormalPerm σ * liftNormalPerm τ := by
  ext i; refine Fin.cases rfl (fun i' ↦ by simp [Equiv.Perm.mul_apply]) i
@[simp] lemma liftNormalPerm_inv (σ : Equiv.Perm (Fin 3)) :
    (liftNormalPerm σ)⁻¹ = liftNormalPerm σ⁻¹ := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Permutation matrix in $M_4(\mathbb{R})$ permuting the three normal rows via `σ` and fixing row
`0`: `(normalPermMatrix σ * Z) i = Z (liftNormalPerm σ i)`. -/
def normalPermMatrix (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if j = liftNormalPerm σ i then 1 else 0

lemma normalPermMatrix_def (σ : Equiv.Perm (Fin 3)) :
    normalPermMatrix σ = Matrix.of fun i j ↦ if j = liftNormalPerm σ i then 1 else 0 := rfl
@[simp, grind =] lemma normalPermMatrix_apply (σ : Equiv.Perm (Fin 3)) (i j : Fin 4) :
    normalPermMatrix σ i j = if j = liftNormalPerm σ i then 1 else 0 := rfl
lemma normalPermMatrix_mul_apply (σ : Equiv.Perm (Fin 3)) (Z : Matrix (Fin 4) (Fin 4) ℝ)
    (i j : Fin 4) : (normalPermMatrix σ * Z) i j = Z (liftNormalPerm σ i) j := by
  simp [Matrix.mul_apply, normalPermMatrix_apply]

@[simp] theorem normalPermMatrix_one : normalPermMatrix (1 : Equiv.Perm (Fin 3)) = 1 := by
  ext i j; simp [Matrix.one_apply, eq_comm]

/-- Contravariant multiplicativity of `normalPermMatrix` under left row permutation. -/
theorem normalPermMatrix_mul (σ τ : Equiv.Perm (Fin 3)) :
    normalPermMatrix (σ * τ) = normalPermMatrix τ * normalPermMatrix σ := by
  ext i j
  rw [normalPermMatrix_mul_apply, normalPermMatrix_apply, normalPermMatrix_apply,
    liftNormalPerm_mul, Equiv.Perm.mul_apply]

/-- Transpose of `normalPermMatrix σ` is `normalPermMatrix σ⁻¹`. -/
theorem normalPermMatrix_transpose (σ : Equiv.Perm (Fin 3)) :
    (normalPermMatrix σ)ᵀ = normalPermMatrix σ⁻¹ := by
  ext i j; simp only [Matrix.transpose_apply, normalPermMatrix_apply]
  have heq : (i = liftNormalPerm σ j) ↔ (j = liftNormalPerm σ⁻¹ i) := by
    rw [← liftNormalPerm_inv]
    exact ⟨fun h ↦ by rw [h]; exact ((liftNormalPerm σ).symm_apply_apply j).symm,
      fun h ↦ by rw [h]; exact ((liftNormalPerm σ).apply_symm_apply i).symm⟩
  congr 1; exact propext heq

@[simp] theorem normalPermMatrix_mem_orthogonalGroup (σ : Equiv.Perm (Fin 3)) :
    normalPermMatrix σ ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, normalPermMatrix_transpose, ← normalPermMatrix_mul,
    inv_mul_cancel, normalPermMatrix_one]

/-- Inverse of `normalPermMatrix σ` is `normalPermMatrix σ⁻¹`. -/
theorem normalPermMatrix_inv (σ : Equiv.Perm (Fin 3)) :
    (normalPermMatrix σ)⁻¹ = normalPermMatrix σ⁻¹ :=
  Matrix.inv_eq_right_inv <| by rw [← normalPermMatrix_mul, inv_mul_cancel, normalPermMatrix_one]

/-- Entrywise formula for conjugation by `normalPermMatrix σ`. -/
theorem normalPermMatrix_conj_apply (σ : Equiv.Perm (Fin 3)) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (i j : Fin 4) :
    (normalPermMatrix σ * A * (normalPermMatrix σ)⁻¹) i j =
      A (liftNormalPerm σ i) (liftNormalPerm σ j) := by
  rw [normalPermMatrix_inv, ← normalPermMatrix_transpose, Matrix.mul_assoc,
    normalPermMatrix_mul_apply]
  have htr : (A * (normalPermMatrix σ)ᵀ) (liftNormalPerm σ i) j =
      (normalPermMatrix σ * Aᵀ) j (liftNormalPerm σ i) := by
    change ((A * (normalPermMatrix σ)ᵀ)ᵀ) j (liftNormalPerm σ i) = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr, normalPermMatrix_mul_apply, Matrix.transpose_apply]

/-- Left multiplication by `normalPermMatrix σ` preserves adapted moving frames along `γ`. -/
theorem isCurveFrameOn_normalPermMatrix_mul {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ} (σ : Equiv.Perm (Fin 3))
    (hZ : IsCurveFrameOn γ Z I) : IsCurveFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) I := by
  refine ⟨contDiffOn_const.mul hZ.1, fun s hs ↦
    Submonoid.mul_mem _ (normalPermMatrix_mem_orthogonalGroup σ) (hZ.2.1 s hs), fun s hs ↦ ?_⟩
  rw [← hZ.2.2 s hs]; ext j; dsimp only
  rw [frameRow_apply, normalPermMatrix_mul_apply, liftNormalPerm_zero, frameRow_apply]

/-- Left multiplication by `normalPermMatrix σ` conjugates a smooth frame coefficient matrix. -/
theorem hasFrameCoeffMatrixOn_normalPermMatrix_mul {Z X : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {I : Set ℝ} (σ : Equiv.Perm (Fin 3)) (hX : HasFrameCoeffMatrixOn Z X I) :
    HasFrameCoeffMatrixOn (fun s ↦ normalPermMatrix σ * Z s)
      (fun s ↦ normalPermMatrix σ * X s * (normalPermMatrix σ)⁻¹) I := by
  refine ⟨(contDiffOn_const.mul hX.1).mul contDiffOn_const, fun s hs ↦ ?_⟩
  refine ((hasDerivAt_const s (normalPermMatrix σ)).mul (hX.2 s hs)).congr_deriv ?_
  have hdet : IsUnit (normalPermMatrix σ).det :=
    Matrix.UnitaryGroup.det_isUnit ⟨normalPermMatrix σ, normalPermMatrix_mem_orthogonalGroup σ⟩
  simp only [zero_mul, zero_add]
  calc normalPermMatrix σ * (X s * Z s)
      = normalPermMatrix σ * X s * ((normalPermMatrix σ)⁻¹ * normalPermMatrix σ) * Z s := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.mul_assoc]
    _ = (normalPermMatrix σ * X s * (normalPermMatrix σ)⁻¹) * (normalPermMatrix σ * Z s) := by
        simp only [Matrix.mul_assoc]

/-- Constancy on a nonempty open connected interval from zero derivative everywhere on `I`. -/
theorem hasDerivAt_const_from_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsConnected I) {f : ℝ → E}
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) :
    f s = f s₀ :=
  hI_open.is_const_of_deriv_eq_zero hI_conn.isPreconnected
    (fun r hr ↦ (hf r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hf r hr).deriv) hs hs₀

/-- Smoothness of the unit tangent vector field of a regular curve in $\mathbb{R}^4$ on an open
set `I`. -/
theorem contDiffOn_curveTangent4 {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {I : Set ℝ}
    (hI_open : IsOpen I) (hγ : IsRegularCurveOn γ I) :
    ContDiffOn ℝ ∞ (curveTangent γ) I := by
  have hd : ContDiffOn ℝ ∞ (deriv γ) I := hγ.1.deriv_of_isOpen hI_open (by simp)
  have hnorm : ContDiffOn ℝ ∞ (fun s ↦ ‖deriv γ s‖) I := fun s hs ↦ (hd s hs).norm ℝ (hγ.2 s hs)
  exact ((hnorm.inv fun s hs ↦ norm_ne_zero_iff.mpr (hγ.2 s hs)).smul hd).congr
    fun s _ ↦ curveTangent_def γ s

/-- Derivative of the unit tangent vector field along an adapted moving frame on an open set. -/
theorem deriv_curveTangent_eq_frameRow_mul {I : Set ℝ} (hI_open : IsOpen I)
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {Z X : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    (hZc : IsCurveFrameOn γ Z I) (hX : HasFrameCoeffMatrixOn Z X I) {s : ℝ} (hs : s ∈ I) :
    deriv (curveTangent γ) s = frameRow (X s * Z s) 0 := by
  have hd_row0 : HasDerivAt (fun r ↦ frameRow (Z r) 0) (frameRow (X s * Z s) 0) s :=
    hasDerivAt_frameRow_iff.mpr fun j ↦ hasDerivAt_matrix_iff_entrywise.mp (hX.2 s hs) 0 j
  have hev : (fun r ↦ frameRow (Z r) 0) =ᶠ[𝓝 s] curveTangent γ :=
    Filter.eventually_of_mem (hI_open.mem_nhds hs) hZc.2.2
  exact (hd_row0.congr_of_eventuallyEq hev.symm).deriv

/-- Construct a unit-speed curve `δ` on a nonempty open connected interval `I` with prescribed
smooth unit tangent field `v`. -/
theorem exists_arcLength_curve_with_tangent {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {v : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hv_smooth : ContDiffOn ℝ ∞ v I) (hv_unit : ∀ s ∈ I, ‖v s‖ = 1) :
    ∃ δ : ℝ → EuclideanSpace ℝ (Fin 4),
      IsArcLengthCurveOn δ I ∧ ∀ s ∈ I, curveTangent δ s = v s := by
  obtain ⟨s₀, hs₀⟩ := hI_conn.nonempty
  obtain ⟨φ, ψ, hφ, hψ, _, _, hφ_mem, _, _, hφψ⟩ :=
    exists_contDiff_diffeo_open_interval hI_open hI_conn hs₀
  let g : ℝ → EuclideanSpace ℝ (Fin 4) := fun u ↦ deriv φ u • v (φ u)
  have hg_smooth : ContDiff ℝ ∞ g :=
    (contDiff_infty_iff_deriv.mp hφ).2.smul (hv_smooth.comp_contDiff hφ hφ_mem)
  let δt : ℝ → EuclideanSpace ℝ (Fin 4) := fun u ↦ ∫ r in (0 : ℝ)..u, g r
  have hδt_deriv : ∀ u, HasDerivAt δt (g u) u := fun u ↦
    (hg_smooth.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hδt_smooth : ContDiff ℝ ∞ δt := contDiff_infty_iff_deriv.mpr
    ⟨fun u ↦ (hδt_deriv u).differentiableAt,
      by rw [show deriv δt = g from funext fun u ↦ (hδt_deriv u).deriv]; exact hg_smooth⟩
  let δ : ℝ → EuclideanSpace ℝ (Fin 4) := δt ∘ ψ
  have hδ_deriv : ∀ s ∈ I, HasDerivAt δ (v s) s := fun s hs ↦ by
    have hψd := ((hψ.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hφd := ((hφ.differentiable (by simp)).differentiableAt (x := ψ s)).hasDerivAt
    have hcomp_ev : (φ ∘ ψ) =ᶠ[𝓝 s] id := Filter.eventually_of_mem (hI_open.mem_nhds hs) hφψ
    have hcomp_id : deriv φ (ψ s) * deriv ψ s = 1 := by
      simpa using (hφd.comp s hψd).unique ((hasDerivAt_id s).congr_of_eventuallyEq hcomp_ev)
    refine ((hδt_deriv (ψ s)).scomp s hψd).congr_deriv ?_
    dsimp only [g]; rw [hφψ s hs, smul_smul, mul_comm (deriv ψ s), hcomp_id, one_smul]
  have hδ_arc : IsArcLengthCurveOn δ I :=
    ⟨hδt_smooth.comp_contDiffOn hψ, fun s hs ↦ by rw [(hδ_deriv s hs).deriv, hv_unit s hs]⟩
  exact ⟨δ, hδ_arc, fun s hs ↦ by
    rw [curveTangent_eq_deriv_of_isArcLengthCurveOn hδ_arc hs, (hδ_deriv s hs).deriv]⟩

/-- Extend a pair of orthogonal unit vectors `(u₀, uk)` in `ℝ⁴` (`k ≠ 0`) to `B₀ ∈ O(4)` with
row `0` equal to `u₀` and row `k` equal to `uk`. -/
theorem exists_orthogonal_with_two_rows (k : Fin 4) (hk : k ≠ 0)
    {u₀ uk : EuclideanSpace ℝ (Fin 4)} (hu₀ : ‖u₀‖ = 1) (huk : ‖uk‖ = 1) (horth : ⟪u₀, uk⟫ = 0) :
    ∃ B₀ ∈ Matrix.orthogonalGroup (Fin 4) ℝ, frameRow B₀ 0 = u₀ ∧ frameRow B₀ k = uk := by
  let s : Set (Fin 4) := {0, k}
  let v : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ if i = 0 then u₀ else uk
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · by_cases hi : i.1 = 0 <;> simp [v, hi, hu₀, huk]
    · have hi := i.2; have hj := j.2
      simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with hi0 | hik <;> rcases hj with hj0 | hjk
      · exact (hij (Subtype.ext (hi0.trans hj0.symm))).elim
      · simp [v, hi0, hjk, hk, horth]
      · simp [v, hik, hj0, hk, real_inner_comm, horth]
      · exact (hij (Subtype.ext (hik.trans hjk.symm))).elim
  obtain ⟨e, he⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let B₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ (e i).ofLp j
  have hrow : ∀ i, frameRow B₀ i = e i := fun i ↦ by ext j; rfl
  refine ⟨B₀, mem_orthogonalGroup_iff_orthonormal_frameRow.mpr ?_, ?_, ?_⟩
  · simpa only [show frameRow B₀ = e from funext hrow] using e.orthonormal
  · rw [hrow 0, he 0 (by simp [s])]; simp [v]
  · rw [hrow k, he k (by simp [s])]; simp [v, hk]

end FrameRowsAndPerms

/-! ### Definition 1.1, Types B/C/D/F, and the 16-pattern $\mathfrak{S}_3$-orbit classification -/

section GeneralizedBishopFrames

/-- The `Finset` of all $6$ strictly upper-triangular index pairs `(i, j)` in `Fin 4 × Fin 4`. -/
def upperTriPairs4 : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ p.1 < p.2
lemma upperTriPairs4_def :
    upperTriPairs4 = Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2 := rfl
@[simp] theorem mem_upperTriPairs4 {p : Fin 4 × Fin 4} : p ∈ upperTriPairs4 ↔ p.1 < p.2 := by
  simp [upperTriPairs4_def]
/-- There are $6$ strictly upper-triangular entries in a $4 \times 4$ matrix. -/
theorem card_upperTriPairs4 : upperTriPairs4.card = 6 := by decide

/-- Predicate asserting that every nonzero strictly upper-triangular entry of `X` lies in `S`. -/
def HasUpperSupportIn (X : Matrix (Fin 4) (Fin 4) ℝ) (S : Finset (Fin 4 × Fin 4)) : Prop :=
  ∀ i j : Fin 4, i < j → (i, j) ∉ S → X i j = 0
lemma hasUpperSupportIn_def (X : Matrix (Fin 4) (Fin 4) ℝ) (S : Finset (Fin 4 × Fin 4)) :
    HasUpperSupportIn X S ↔ ∀ i j : Fin 4, i < j → (i, j) ∉ S → X i j = 0 := Iff.rfl
@[simp, grind =] lemma hasUpperSupportIn_iff {X : Matrix (Fin 4) (Fin 4) ℝ}
    {S : Finset (Fin 4 × Fin 4)} :
    HasUpperSupportIn X S ↔ ∀ i j : Fin 4, i < j → (i, j) ∉ S → X i j = 0 := Iff.rfl

/-- An adapted orthonormal moving frame `Z` along `γ` on `I` is a *generalized Bishop frame* if
its coefficient matrix `X` has at most three nonzero entries above the main diagonal (supported in
a subset `S ⊆ upperTriPairs4` of cardinality `≤ 3`). -/
def IsGeneralizedBishopFrameOn (γ : ℝ → EuclideanSpace ℝ (Fin 4))
    (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (I : Set ℝ) : Prop :=
  IsCurveFrameOn γ Z I ∧ ∃ X, HasFrameCoeffMatrixOn Z X I ∧
    ∃ S ⊆ upperTriPairs4, S.card ≤ 3 ∧ ∀ s ∈ I, HasUpperSupportIn (X s) S
lemma isGeneralizedBishopFrameOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 4))
    (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (I : Set ℝ) :
    IsGeneralizedBishopFrameOn γ Z I ↔ IsCurveFrameOn γ Z I ∧ ∃ X, HasFrameCoeffMatrixOn Z X I ∧
      ∃ S ⊆ upperTriPairs4, S.card ≤ 3 ∧ ∀ s ∈ I, HasUpperSupportIn (X s) S := Iff.rfl
@[simp, grind =] lemma isGeneralizedBishopFrameOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ} :
    IsGeneralizedBishopFrameOn γ Z I ↔ IsCurveFrameOn γ Z I ∧ ∃ X, HasFrameCoeffMatrixOn Z X I ∧
      ∃ S ⊆ upperTriPairs4, S.card ≤ 3 ∧ ∀ s ∈ I, HasUpperSupportIn (X s) S := Iff.rfl

/-- Global generalized Bishop frame predicate on `ℝ`. -/
def IsGeneralizedBishopFrame (γ : ℝ → EuclideanSpace ℝ (Fin 4))
    (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) : Prop := IsGeneralizedBishopFrameOn γ Z univ
lemma isGeneralizedBishopFrame_def (γ : ℝ → EuclideanSpace ℝ (Fin 4))
    (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) :
    IsGeneralizedBishopFrame γ Z ↔ IsGeneralizedBishopFrameOn γ Z univ := Iff.rfl
@[simp, grind =] lemma isGeneralizedBishopFrame_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} :
    IsGeneralizedBishopFrame γ Z ↔ IsGeneralizedBishopFrameOn γ Z univ := Iff.rfl

/-- Pointwise sparsity of a generalized Bishop frame: at every `s ∈ I`, at most $3$ strictly
upper-triangular entries of `X s` are nonzero. -/
theorem card_upperTri_nonzero_le_three_of_isGeneralizedBishopFrameOn
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {Z X : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ}
    (hZ : IsGeneralizedBishopFrameOn γ Z I) (hX : HasFrameCoeffMatrixOn Z X I)
    {s : ℝ} (hs : s ∈ I) :
    (upperTriPairs4.filter fun p ↦ X s p.1 p.2 ≠ 0).card ≤ 3 := by
  classical
  obtain ⟨hZc, X', hX', S, _, hScard, hSsupp⟩ := hZ
  have hXeq : X' s = X s := by
    rw [frameCoeffMatrix_unique (hZc.2.1 s hs) (hX'.2 s hs),
      frameCoeffMatrix_unique (hZc.2.1 s hs) (hX.2 s hs)]
  refine (Finset.card_le_card fun p hp ↦ ?_).trans hScard
  simp only [Finset.mem_filter, mem_upperTriPairs4] at hp
  by_contra hpS
  exact hp.2 (hXeq ▸ hSsupp s hs p.1 p.2 hp.1 hpS)

/-- Standard Type B (Bishop) $4 \times 4$ skew-symmetric coefficient matrix. -/
def typeBMatrix (x₁ x₂ x₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := bishopMatrix ![x₁, x₂, x₃]
lemma typeBMatrix_def (x₁ x₂ x₃ : ℝ) : typeBMatrix x₁ x₂ x₃ = bishopMatrix ![x₁, x₂, x₃] := rfl
@[simp] theorem transpose_typeBMatrix (x₁ x₂ x₃ : ℝ) :
    (typeBMatrix x₁ x₂ x₃)ᵀ = -typeBMatrix x₁ x₂ x₃ := transpose_bishopMatrix ![x₁, x₂, x₃]

/-- Standard Type C $4 \times 4$ skew-symmetric coefficient matrix. -/
def typeCMatrix (x₁ x₂ x₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, x₁, x₂, 0], ![-x₁, 0, 0, x₃], ![-x₂, 0, 0, 0], ![0, -x₃, 0, 0]]
lemma typeCMatrix_def (x₁ x₂ x₃ : ℝ) : typeCMatrix x₁ x₂ x₃ =
    Matrix.of ![![0, x₁, x₂, 0], ![-x₁, 0, 0, x₃], ![-x₂, 0, 0, 0], ![0, -x₃, 0, 0]] := rfl
@[simp] theorem transpose_typeCMatrix (x₁ x₂ x₃ : ℝ) :
    (typeCMatrix x₁ x₂ x₃)ᵀ = -typeCMatrix x₁ x₂ x₃ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [typeCMatrix_def]

/-- Standard Type D $4 \times 4$ skew-symmetric coefficient matrix. -/
def typeDMatrix (x₁ x₂ x₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, x₁, 0, 0], ![-x₁, 0, x₂, x₃], ![0, -x₂, 0, 0], ![0, -x₃, 0, 0]]
lemma typeDMatrix_def (x₁ x₂ x₃ : ℝ) : typeDMatrix x₁ x₂ x₃ =
    Matrix.of ![![0, x₁, 0, 0], ![-x₁, 0, x₂, x₃], ![0, -x₂, 0, 0], ![0, -x₃, 0, 0]] := rfl
@[simp] theorem transpose_typeDMatrix (x₁ x₂ x₃ : ℝ) :
    (typeDMatrix x₁ x₂ x₃)ᵀ = -typeDMatrix x₁ x₂ x₃ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [typeDMatrix_def]

/-- Standard Type F $4 \times 4$ skew-symmetric coefficient matrix. -/
def typeFMatrix (x₁ x₂ x₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, x₁, 0, 0], ![-x₁, 0, x₂, 0], ![0, -x₂, 0, x₃], ![0, 0, -x₃, 0]]
lemma typeFMatrix_def (x₁ x₂ x₃ : ℝ) : typeFMatrix x₁ x₂ x₃ =
    Matrix.of ![![0, x₁, 0, 0], ![-x₁, 0, x₂, 0], ![0, -x₂, 0, x₃], ![0, 0, -x₃, 0]] := rfl
@[simp] theorem transpose_typeFMatrix (x₁ x₂ x₃ : ℝ) :
    (typeFMatrix x₁ x₂ x₃)ᵀ = -typeFMatrix x₁ x₂ x₃ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [typeFMatrix_def]

@[simp, grind =] lemma typeBMatrix_apply (x₁ x₂ x₃ : ℝ) (i j : Fin 4) :
    typeBMatrix x₁ x₂ x₃ i j = bishopMatrix ![x₁, x₂, x₃] i j := rfl
@[simp, grind =] lemma typeCMatrix_apply (x₁ x₂ x₃ : ℝ) (i j : Fin 4) :
    typeCMatrix x₁ x₂ x₃ i j =
      ![![0, x₁, x₂, 0], ![-x₁, 0, 0, x₃], ![-x₂, 0, 0, 0], ![0, -x₃, 0, 0]] i j := rfl
@[simp, grind =] lemma typeDMatrix_apply (x₁ x₂ x₃ : ℝ) (i j : Fin 4) :
    typeDMatrix x₁ x₂ x₃ i j =
      ![![0, x₁, 0, 0], ![-x₁, 0, x₂, x₃], ![0, -x₂, 0, 0], ![0, -x₃, 0, 0]] i j := rfl
@[simp, grind =] lemma typeFMatrix_apply (x₁ x₂ x₃ : ℝ) (i j : Fin 4) :
    typeFMatrix x₁ x₂ x₃ i j =
      ![![0, x₁, 0, 0], ![-x₁, 0, x₂, 0], ![0, -x₂, 0, x₃], ![0, 0, -x₃, 0]] i j := rfl

/-- Standard Type B frame predicate on `I`. -/
def IsStdTypeBFrameOn (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) (I : Set ℝ) : Prop := IsCurveFrameOn γ Z I ∧ ContDiffOn ℝ ∞ x₁ I ∧
  ContDiffOn ℝ ∞ x₂ I ∧ ContDiffOn ℝ ∞ x₃ I ∧
  HasFrameCoeffMatrixOn Z (fun s ↦ typeBMatrix (x₁ s) (x₂ s) (x₃ s)) I
lemma isStdTypeBFrameOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) (I : Set ℝ) : IsStdTypeBFrameOn γ Z x₁ x₂ x₃ I ↔ IsCurveFrameOn γ Z I ∧
      ContDiffOn ℝ ∞ x₁ I ∧ ContDiffOn ℝ ∞ x₂ I ∧ ContDiffOn ℝ ∞ x₃ I ∧
      HasFrameCoeffMatrixOn Z (fun s ↦ typeBMatrix (x₁ s) (x₂ s) (x₃ s)) I := Iff.rfl
@[simp, grind =] lemma isStdTypeBFrameOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {x₁ x₂ x₃ : ℝ → ℝ} {I : Set ℝ} :
    IsStdTypeBFrameOn γ Z x₁ x₂ x₃ I ↔ IsCurveFrameOn γ Z I ∧ ContDiffOn ℝ ∞ x₁ I ∧
      ContDiffOn ℝ ∞ x₂ I ∧ ContDiffOn ℝ ∞ x₃ I ∧
      HasFrameCoeffMatrixOn Z (fun s ↦ typeBMatrix (x₁ s) (x₂ s) (x₃ s)) I := Iff.rfl
/-- Global standard Type B frame predicate on `ℝ`. -/
def IsStdTypeBFrame (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) : Prop := IsStdTypeBFrameOn γ Z x₁ x₂ x₃ univ
lemma isStdTypeBFrame_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) :
    IsStdTypeBFrame γ Z x₁ x₂ x₃ ↔ IsStdTypeBFrameOn γ Z x₁ x₂ x₃ univ := Iff.rfl
@[simp, grind =] lemma isStdTypeBFrame_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {x₁ x₂ x₃ : ℝ → ℝ} :
    IsStdTypeBFrame γ Z x₁ x₂ x₃ ↔ IsStdTypeBFrameOn γ Z x₁ x₂ x₃ univ := Iff.rfl

/-- Standard Type C frame predicate on `I`. -/
def IsStdTypeCFrameOn (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) (I : Set ℝ) : Prop := IsCurveFrameOn γ Z I ∧ ContDiffOn ℝ ∞ x₁ I ∧
  ContDiffOn ℝ ∞ x₂ I ∧ ContDiffOn ℝ ∞ x₃ I ∧
  HasFrameCoeffMatrixOn Z (fun s ↦ typeCMatrix (x₁ s) (x₂ s) (x₃ s)) I
lemma isStdTypeCFrameOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) (I : Set ℝ) : IsStdTypeCFrameOn γ Z x₁ x₂ x₃ I ↔ IsCurveFrameOn γ Z I ∧
      ContDiffOn ℝ ∞ x₁ I ∧ ContDiffOn ℝ ∞ x₂ I ∧ ContDiffOn ℝ ∞ x₃ I ∧
      HasFrameCoeffMatrixOn Z (fun s ↦ typeCMatrix (x₁ s) (x₂ s) (x₃ s)) I := Iff.rfl
@[simp, grind =] lemma isStdTypeCFrameOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {x₁ x₂ x₃ : ℝ → ℝ} {I : Set ℝ} :
    IsStdTypeCFrameOn γ Z x₁ x₂ x₃ I ↔ IsCurveFrameOn γ Z I ∧ ContDiffOn ℝ ∞ x₁ I ∧
      ContDiffOn ℝ ∞ x₂ I ∧ ContDiffOn ℝ ∞ x₃ I ∧
      HasFrameCoeffMatrixOn Z (fun s ↦ typeCMatrix (x₁ s) (x₂ s) (x₃ s)) I := Iff.rfl
/-- Global standard Type C frame predicate on `ℝ`. -/
def IsStdTypeCFrame (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) : Prop := IsStdTypeCFrameOn γ Z x₁ x₂ x₃ univ
lemma isStdTypeCFrame_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) :
    IsStdTypeCFrame γ Z x₁ x₂ x₃ ↔ IsStdTypeCFrameOn γ Z x₁ x₂ x₃ univ := Iff.rfl
@[simp, grind =] lemma isStdTypeCFrame_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {x₁ x₂ x₃ : ℝ → ℝ} :
    IsStdTypeCFrame γ Z x₁ x₂ x₃ ↔ IsStdTypeCFrameOn γ Z x₁ x₂ x₃ univ := Iff.rfl

/-- Standard Type D frame predicate on `I`. -/
def IsStdTypeDFrameOn (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) (I : Set ℝ) : Prop := IsCurveFrameOn γ Z I ∧ ContDiffOn ℝ ∞ x₁ I ∧
  ContDiffOn ℝ ∞ x₂ I ∧ ContDiffOn ℝ ∞ x₃ I ∧
  HasFrameCoeffMatrixOn Z (fun s ↦ typeDMatrix (x₁ s) (x₂ s) (x₃ s)) I
lemma isStdTypeDFrameOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) (I : Set ℝ) : IsStdTypeDFrameOn γ Z x₁ x₂ x₃ I ↔ IsCurveFrameOn γ Z I ∧
      ContDiffOn ℝ ∞ x₁ I ∧ ContDiffOn ℝ ∞ x₂ I ∧ ContDiffOn ℝ ∞ x₃ I ∧
      HasFrameCoeffMatrixOn Z (fun s ↦ typeDMatrix (x₁ s) (x₂ s) (x₃ s)) I := Iff.rfl
@[simp, grind =] lemma isStdTypeDFrameOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {x₁ x₂ x₃ : ℝ → ℝ} {I : Set ℝ} :
    IsStdTypeDFrameOn γ Z x₁ x₂ x₃ I ↔ IsCurveFrameOn γ Z I ∧ ContDiffOn ℝ ∞ x₁ I ∧
      ContDiffOn ℝ ∞ x₂ I ∧ ContDiffOn ℝ ∞ x₃ I ∧
      HasFrameCoeffMatrixOn Z (fun s ↦ typeDMatrix (x₁ s) (x₂ s) (x₃ s)) I := Iff.rfl
/-- Global standard Type D frame predicate on `ℝ`. -/
def IsStdTypeDFrame (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) : Prop := IsStdTypeDFrameOn γ Z x₁ x₂ x₃ univ
lemma isStdTypeDFrame_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) :
    IsStdTypeDFrame γ Z x₁ x₂ x₃ ↔ IsStdTypeDFrameOn γ Z x₁ x₂ x₃ univ := Iff.rfl
@[simp, grind =] lemma isStdTypeDFrame_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {x₁ x₂ x₃ : ℝ → ℝ} :
    IsStdTypeDFrame γ Z x₁ x₂ x₃ ↔ IsStdTypeDFrameOn γ Z x₁ x₂ x₃ univ := Iff.rfl

/-- Standard Type F frame predicate on `I`. -/
def IsStdTypeFFrameOn (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) (I : Set ℝ) : Prop := IsCurveFrameOn γ Z I ∧ ContDiffOn ℝ ∞ x₁ I ∧
  ContDiffOn ℝ ∞ x₂ I ∧ ContDiffOn ℝ ∞ x₃ I ∧
  HasFrameCoeffMatrixOn Z (fun s ↦ typeFMatrix (x₁ s) (x₂ s) (x₃ s)) I
lemma isStdTypeFFrameOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) (I : Set ℝ) : IsStdTypeFFrameOn γ Z x₁ x₂ x₃ I ↔ IsCurveFrameOn γ Z I ∧
      ContDiffOn ℝ ∞ x₁ I ∧ ContDiffOn ℝ ∞ x₂ I ∧ ContDiffOn ℝ ∞ x₃ I ∧
      HasFrameCoeffMatrixOn Z (fun s ↦ typeFMatrix (x₁ s) (x₂ s) (x₃ s)) I := Iff.rfl
@[simp, grind =] lemma isStdTypeFFrameOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {x₁ x₂ x₃ : ℝ → ℝ} {I : Set ℝ} :
    IsStdTypeFFrameOn γ Z x₁ x₂ x₃ I ↔ IsCurveFrameOn γ Z I ∧ ContDiffOn ℝ ∞ x₁ I ∧
      ContDiffOn ℝ ∞ x₂ I ∧ ContDiffOn ℝ ∞ x₃ I ∧
      HasFrameCoeffMatrixOn Z (fun s ↦ typeFMatrix (x₁ s) (x₂ s) (x₃ s)) I := Iff.rfl
/-- Global standard Type F frame predicate on `ℝ`. -/
def IsStdTypeFFrame (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) : Prop := IsStdTypeFFrameOn γ Z x₁ x₂ x₃ univ
lemma isStdTypeFFrame_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (x₁ x₂ x₃ : ℝ → ℝ) :
    IsStdTypeFFrame γ Z x₁ x₂ x₃ ↔ IsStdTypeFFrameOn γ Z x₁ x₂ x₃ univ := Iff.rfl
@[simp, grind =] lemma isStdTypeFFrame_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {x₁ x₂ x₃ : ℝ → ℝ} :
    IsStdTypeFFrame γ Z x₁ x₂ x₃ ↔ IsStdTypeFFrameOn γ Z x₁ x₂ x₃ univ := Iff.rfl

/-- **Frenet frame in $\mathbb{R}^4$**: a standard Type F frame with `f₁ > 0` and `f₂ > 0` on
`I`. -/
def IsFrenetFrame4On (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (f₁ f₂ f₃ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsStdTypeFFrameOn γ Z f₁ f₂ f₃ I ∧ (∀ s ∈ I, 0 < f₁ s) ∧ ∀ s ∈ I, 0 < f₂ s
lemma isFrenetFrame4On_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (f₁ f₂ f₃ : ℝ → ℝ) (I : Set ℝ) : IsFrenetFrame4On γ Z f₁ f₂ f₃ I ↔
      IsStdTypeFFrameOn γ Z f₁ f₂ f₃ I ∧ (∀ s ∈ I, 0 < f₁ s) ∧ ∀ s ∈ I, 0 < f₂ s := Iff.rfl
@[simp, grind =] lemma isFrenetFrame4On_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {f₁ f₂ f₃ : ℝ → ℝ} {I : Set ℝ} :
    IsFrenetFrame4On γ Z f₁ f₂ f₃ I ↔
      IsStdTypeFFrameOn γ Z f₁ f₂ f₃ I ∧ (∀ s ∈ I, 0 < f₁ s) ∧ ∀ s ∈ I, 0 < f₂ s := Iff.rfl
/-- Global Frenet frame predicate in $\mathbb{R}^4$ on `ℝ`. -/
def IsFrenetFrame4 (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (f₁ f₂ f₃ : ℝ → ℝ) : Prop := IsFrenetFrame4On γ Z f₁ f₂ f₃ univ
lemma isFrenetFrame4_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (f₁ f₂ f₃ : ℝ → ℝ) : IsFrenetFrame4 γ Z f₁ f₂ f₃ ↔ IsFrenetFrame4On γ Z f₁ f₂ f₃ univ := Iff.rfl
@[simp, grind =] lemma isFrenetFrame4_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {f₁ f₂ f₃ : ℝ → ℝ} :
    IsFrenetFrame4 γ Z f₁ f₂ f₃ ↔ IsFrenetFrame4On γ Z f₁ f₂ f₃ univ := Iff.rfl
/-- Predicate asserting that `γ` admits a Frenet frame on `I` in $\mathbb{R}^4$. -/
def AdmitsFrenetFrame4On (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (I : Set ℝ) : Prop :=
  ∃ Z f₁ f₂ f₃, IsFrenetFrame4On γ Z f₁ f₂ f₃ I
lemma admitsFrenetFrame4On_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (I : Set ℝ) :
    AdmitsFrenetFrame4On γ I ↔ ∃ Z f₁ f₂ f₃, IsFrenetFrame4On γ Z f₁ f₂ f₃ I := Iff.rfl
@[simp, grind =] lemma admitsFrenetFrame4On_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {I : Set ℝ} :
    AdmitsFrenetFrame4On γ I ↔ ∃ Z f₁ f₂ f₃, IsFrenetFrame4On γ Z f₁ f₂ f₃ I := Iff.rfl
/-- Predicate asserting that `γ` admits a global Frenet frame on `ℝ` in $\mathbb{R}^4$. -/
def AdmitsFrenetFrame4 (γ : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop := AdmitsFrenetFrame4On γ univ
lemma admitsFrenetFrame4_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) :
    AdmitsFrenetFrame4 γ ↔ AdmitsFrenetFrame4On γ univ := Iff.rfl
@[simp, grind =] lemma admitsFrenetFrame4_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} :
    AdmitsFrenetFrame4 γ ↔ AdmitsFrenetFrame4On γ univ := Iff.rfl

/-- If a regular curve on an open set `I` admits a Frenet frame, then `‖T'_\gamma(s)‖ = f₁(s) > 0`
on `I`, so `γ` is $2$-regular on `I`. -/
theorem IsRegularCurveOn.isTwoRegularCurveOn_of_admitsFrenetFrame4On
    {I : Set ℝ} (hI_open : IsOpen I) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : IsRegularCurveOn γ I) (hF : AdmitsFrenetFrame4On γ I) :
    IsTwoRegularCurveOn γ I := by
  obtain ⟨Z, f₁, f₂, f₃, hStd, hf₁, _⟩ := hF
  refine ⟨hγ, fun s hs hT0 ↦ ?_⟩
  have heq : deriv (curveTangent γ) s = f₁ s • frameRow (Z s) 1 := by
    rw [deriv_curveTangent_eq_frameRow_mul hI_open hStd.1 hStd.2.2.2.2 hs]
    ext j; simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hnorm1 : ‖frameRow (Z s) 1‖ = 1 := norm_frameRow_eq_one (hStd.1.2.1 s hs) 1
  have hn : ‖f₁ s • frameRow (Z s) 1‖ = 0 := by rw [← heq, hT0, norm_zero]
  rw [norm_smul, hnorm1, mul_one, Real.norm_of_nonneg (hf₁ s hs).le] at hn
  exact (hf₁ s hs).ne' hn

/-- Type B generalized Bishop frame predicate (up to normal row permutation). -/
def IsTypeBFrameOn (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (I : Set ℝ) : Prop := ∃ (σ : Equiv.Perm (Fin 3)) (x₁ x₂ x₃ : ℝ → ℝ),
  IsStdTypeBFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I
lemma isTypeBFrameOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (I : Set ℝ) : IsTypeBFrameOn γ Z I ↔ ∃ (σ : Equiv.Perm (Fin 3)) (x₁ x₂ x₃ : ℝ → ℝ),
      IsStdTypeBFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I := Iff.rfl
@[simp, grind =] lemma isTypeBFrameOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ} : IsTypeBFrameOn γ Z I ↔
      ∃ (σ : Equiv.Perm (Fin 3)) (x₁ x₂ x₃ : ℝ → ℝ),
        IsStdTypeBFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I := Iff.rfl

/-- Type C generalized Bishop frame predicate (up to normal row permutation). -/
def IsTypeCFrameOn (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (I : Set ℝ) : Prop := ∃ (σ : Equiv.Perm (Fin 3)) (x₁ x₂ x₃ : ℝ → ℝ),
  IsStdTypeCFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I
lemma isTypeCFrameOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (I : Set ℝ) : IsTypeCFrameOn γ Z I ↔ ∃ (σ : Equiv.Perm (Fin 3)) (x₁ x₂ x₃ : ℝ → ℝ),
      IsStdTypeCFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I := Iff.rfl
@[simp, grind =] lemma isTypeCFrameOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ} : IsTypeCFrameOn γ Z I ↔
      ∃ (σ : Equiv.Perm (Fin 3)) (x₁ x₂ x₃ : ℝ → ℝ),
        IsStdTypeCFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I := Iff.rfl

/-- Type D generalized Bishop frame predicate (up to normal row permutation). -/
def IsTypeDFrameOn (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (I : Set ℝ) : Prop := ∃ (σ : Equiv.Perm (Fin 3)) (x₁ x₂ x₃ : ℝ → ℝ),
  IsStdTypeDFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I
lemma isTypeDFrameOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (I : Set ℝ) : IsTypeDFrameOn γ Z I ↔ ∃ (σ : Equiv.Perm (Fin 3)) (x₁ x₂ x₃ : ℝ → ℝ),
      IsStdTypeDFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I := Iff.rfl
@[simp, grind =] lemma isTypeDFrameOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ} : IsTypeDFrameOn γ Z I ↔
      ∃ (σ : Equiv.Perm (Fin 3)) (x₁ x₂ x₃ : ℝ → ℝ),
        IsStdTypeDFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I := Iff.rfl

/-- Type F generalized Bishop frame predicate (up to normal row permutation). -/
def IsTypeFFrameOn (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (I : Set ℝ) : Prop := ∃ (σ : Equiv.Perm (Fin 3)) (x₁ x₂ x₃ : ℝ → ℝ),
  IsStdTypeFFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I
lemma isTypeFFrameOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (I : Set ℝ) : IsTypeFFrameOn γ Z I ↔ ∃ (σ : Equiv.Perm (Fin 3)) (x₁ x₂ x₃ : ℝ → ℝ),
      IsStdTypeFFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I := Iff.rfl
@[simp, grind =] lemma isTypeFFrameOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ} : IsTypeFFrameOn γ Z I ↔
      ∃ (σ : Equiv.Perm (Fin 3)) (x₁ x₂ x₃ : ℝ → ℝ),
        IsStdTypeFFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I := Iff.rfl

/-- Global Type B frame predicate on `ℝ`. -/
def IsTypeBFrame (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  IsTypeBFrameOn γ Z univ
/-- Global Type C frame predicate on `ℝ`. -/
def IsTypeCFrame (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  IsTypeCFrameOn γ Z univ
/-- Global Type D frame predicate on `ℝ`. -/
def IsTypeDFrame (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  IsTypeDFrameOn γ Z univ
/-- Global Type F frame predicate on `ℝ`. -/
def IsTypeFFrame (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  IsTypeFFrameOn γ Z univ
@[simp, grind =] lemma isTypeBFrame_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} : IsTypeBFrame γ Z ↔ IsTypeBFrameOn γ Z univ := Iff.rfl
@[simp, grind =] lemma isTypeCFrame_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} : IsTypeCFrame γ Z ↔ IsTypeCFrameOn γ Z univ := Iff.rfl
@[simp, grind =] lemma isTypeDFrame_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} : IsTypeDFrame γ Z ↔ IsTypeDFrameOn γ Z univ := Iff.rfl
@[simp, grind =] lemma isTypeFFrame_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} : IsTypeFFrame γ Z ↔ IsTypeFFrameOn γ Z univ := Iff.rfl

/-- Predicate asserting that `γ` admits a frame of Type B on `I`. -/
def AdmitsTypeBFrameOn (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (I : Set ℝ) : Prop :=
  ∃ Z, IsTypeBFrameOn γ Z I
/-- Predicate asserting that `γ` admits a frame of Type C on `I`. -/
def AdmitsTypeCFrameOn (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (I : Set ℝ) : Prop :=
  ∃ Z, IsTypeCFrameOn γ Z I
/-- Predicate asserting that `γ` admits a frame of Type D on `I`. -/
def AdmitsTypeDFrameOn (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (I : Set ℝ) : Prop :=
  ∃ Z, IsTypeDFrameOn γ Z I
/-- Predicate asserting that `γ` admits a frame of Type F on `I`. -/
def AdmitsTypeFFrameOn (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (I : Set ℝ) : Prop :=
  ∃ Z, IsTypeFFrameOn γ Z I
@[simp, grind =] lemma admitsTypeBFrameOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {I : Set ℝ} :
    AdmitsTypeBFrameOn γ I ↔ ∃ Z, IsTypeBFrameOn γ Z I := Iff.rfl
@[simp, grind =] lemma admitsTypeCFrameOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {I : Set ℝ} :
    AdmitsTypeCFrameOn γ I ↔ ∃ Z, IsTypeCFrameOn γ Z I := Iff.rfl
@[simp, grind =] lemma admitsTypeDFrameOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {I : Set ℝ} :
    AdmitsTypeDFrameOn γ I ↔ ∃ Z, IsTypeDFrameOn γ Z I := Iff.rfl
@[simp, grind =] lemma admitsTypeFFrameOn_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {I : Set ℝ} :
    AdmitsTypeFFrameOn γ I ↔ ∃ Z, IsTypeFFrameOn γ Z I := Iff.rfl

/-- Global existence of a frame of Type B on `ℝ`. -/
def AdmitsTypeBFrame (γ : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop := AdmitsTypeBFrameOn γ univ
/-- Global existence of a frame of Type C on `ℝ`. -/
def AdmitsTypeCFrame (γ : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop := AdmitsTypeCFrameOn γ univ
/-- Global existence of a frame of Type D on `ℝ`. -/
def AdmitsTypeDFrame (γ : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop := AdmitsTypeDFrameOn γ univ
/-- Global existence of a frame of Type F on `ℝ`. -/
def AdmitsTypeFFrame (γ : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop := AdmitsTypeFFrameOn γ univ
@[simp, grind =] lemma admitsTypeBFrame_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} :
    AdmitsTypeBFrame γ ↔ AdmitsTypeBFrameOn γ univ := Iff.rfl
@[simp, grind =] lemma admitsTypeCFrame_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} :
    AdmitsTypeCFrame γ ↔ AdmitsTypeCFrameOn γ univ := Iff.rfl
@[simp, grind =] lemma admitsTypeDFrame_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} :
    AdmitsTypeDFrame γ ↔ AdmitsTypeDFrameOn γ univ := Iff.rfl
@[simp, grind =] lemma admitsTypeFFrame_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} :
    AdmitsTypeFFrame γ ↔ AdmitsTypeFFrameOn γ univ := Iff.rfl

/-- Image of a strictly upper-triangular index pattern `S` under `σ : Equiv.Perm (Fin 3)`, folding
indices into upper-triangular order `(min, max)`. -/
def permUpperPattern (σ : Equiv.Perm (Fin 3)) (S : Finset (Fin 4 × Fin 4)) :
    Finset (Fin 4 × Fin 4) :=
  S.image fun p ↦
    (min (liftNormalPerm σ p.1) (liftNormalPerm σ p.2),
      max (liftNormalPerm σ p.1) (liftNormalPerm σ p.2))

lemma permUpperPattern_def (σ : Equiv.Perm (Fin 3)) (S : Finset (Fin 4 × Fin 4)) :
    permUpperPattern σ S = S.image fun p ↦
      (min (liftNormalPerm σ p.1) (liftNormalPerm σ p.2),
        max (liftNormalPerm σ p.1) (liftNormalPerm σ p.2)) := rfl

private lemma isGeneralizedBishopFrameOn_of_perm_std
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ}
    (σ : Equiv.Perm (Fin 3)) (X : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hZc : IsCurveFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) I)
    (hX : HasFrameCoeffMatrixOn (fun s ↦ normalPermMatrix σ * Z s) X I)
    (hskew : ∀ s, (X s)ᵀ = -X s)
    (S : Finset (Fin 4 × Fin 4)) (hSsub : S ⊆ upperTriPairs4) (hScard : S.card ≤ 3)
    (hSsupp : ∀ s, HasUpperSupportIn (X s) S) :
    IsGeneralizedBishopFrameOn γ Z I := by
  have hZ_eq : Z = fun s ↦ normalPermMatrix σ⁻¹ * (normalPermMatrix σ * Z s) := by
    funext s; rw [← Matrix.mul_assoc, ← normalPermMatrix_mul, mul_inv_cancel, normalPermMatrix_one,
      Matrix.one_mul]
  refine ⟨hZ_eq ▸ isCurveFrameOn_normalPermMatrix_mul σ⁻¹ hZc,
    fun s ↦ normalPermMatrix σ⁻¹ * X s * (normalPermMatrix σ⁻¹)⁻¹,
    hZ_eq ▸ hasFrameCoeffMatrixOn_normalPermMatrix_mul σ⁻¹ hX,
    permUpperPattern σ S, ?_, Finset.card_image_le.trans hScard, fun s _ i j hij hnot ↦ ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨a, b⟩, hab, rfl⟩
    have hab_lt : a < b := mem_upperTriPairs4.mp (hSsub hab)
    have hne : liftNormalPerm σ a ≠ liftNormalPerm σ b := (liftNormalPerm σ).injective.ne hab_lt.ne
    refine mem_upperTriPairs4.mpr (lt_of_le_of_ne min_le_max fun hmin ↦ hne ?_)
    rcases le_total (liftNormalPerm σ a) (liftNormalPerm σ b) with hle | hle
    · simpa [min_eq_left hle, max_eq_right hle] using hmin
    · simpa [min_eq_right hle, max_eq_left hle] using hmin.symm
  · dsimp only; rw [normalPermMatrix_conj_apply]
    set a := liftNormalPerm σ⁻¹ i
    set b := liftNormalPerm σ⁻¹ j
    have ha : liftNormalPerm σ a = i := by
      dsimp only [a]; rw [← liftNormalPerm_inv]; exact (liftNormalPerm σ).apply_symm_apply i
    have hb : liftNormalPerm σ b = j := by
      dsimp only [b]; rw [← liftNormalPerm_inv]; exact (liftNormalPerm σ).apply_symm_apply j
    rcases lt_or_gt_of_ne ((liftNormalPerm σ⁻¹).injective.ne hij.ne) with hlt | hlt
    · refine hSsupp s a b hlt fun habS ↦ hnot (Finset.mem_image.mpr ⟨(a, b), habS, ?_⟩)
      exact Prod.ext (by simp [ha, hb, min_eq_left hij.le]) (by simp [ha, hb, max_eq_right hij.le])
    · have hskew_ab : X s a b = -X s b a := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun (hskew s) b) a
      rw [hskew_ab, neg_eq_zero]
      refine hSsupp s b a hlt fun hbaS ↦ hnot (Finset.mem_image.mpr ⟨(b, a), hbaS, ?_⟩)
      exact Prod.ext (by simp [ha, hb, min_eq_right hij.le]) (by simp [ha, hb, max_eq_left hij.le])

/-- Every Type B frame is a generalized Bishop frame. -/
theorem IsTypeBFrameOn.isGeneralizedBishopFrameOn {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ} (hZ : IsTypeBFrameOn γ Z I) :
    IsGeneralizedBishopFrameOn γ Z I := by
  rcases hZ with ⟨σ, x₁, x₂, x₃, hZc, _, _, _, hX⟩
  exact isGeneralizedBishopFrameOn_of_perm_std σ _ hZc hX (fun _ ↦ transpose_typeBMatrix _ _ _)
    {(0, 1), (0, 2), (0, 3)} (by decide) (by decide) fun _ i j hij h ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij h <;> rfl

/-- Every Type C frame is a generalized Bishop frame. -/
theorem IsTypeCFrameOn.isGeneralizedBishopFrameOn {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ} (hZ : IsTypeCFrameOn γ Z I) :
    IsGeneralizedBishopFrameOn γ Z I := by
  rcases hZ with ⟨σ, x₁, x₂, x₃, hZc, _, _, _, hX⟩
  exact isGeneralizedBishopFrameOn_of_perm_std σ _ hZc hX (fun _ ↦ transpose_typeCMatrix _ _ _)
    {(0, 1), (0, 2), (1, 3)} (by decide) (by decide) fun _ i j hij h ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij h ⊢

/-- Every Type D frame is a generalized Bishop frame. -/
theorem IsTypeDFrameOn.isGeneralizedBishopFrameOn {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ} (hZ : IsTypeDFrameOn γ Z I) :
    IsGeneralizedBishopFrameOn γ Z I := by
  rcases hZ with ⟨σ, x₁, x₂, x₃, hZc, _, _, _, hX⟩
  exact isGeneralizedBishopFrameOn_of_perm_std σ _ hZc hX (fun _ ↦ transpose_typeDMatrix _ _ _)
    {(0, 1), (1, 2), (1, 3)} (by decide) (by decide) fun _ i j hij h ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij h ⊢

/-- Every Type F frame is a generalized Bishop frame. -/
theorem IsTypeFFrameOn.isGeneralizedBishopFrameOn {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ} (hZ : IsTypeFFrameOn γ Z I) :
    IsGeneralizedBishopFrameOn γ Z I := by
  rcases hZ with ⟨σ, x₁, x₂, x₃, hZc, _, _, _, hX⟩
  exact isGeneralizedBishopFrameOn_of_perm_std σ _ hZc hX (fun _ ↦ transpose_typeFMatrix _ _ _)
    {(0, 1), (1, 2), (2, 3)} (by decide) (by decide) fun _ i j hij h ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij h ⊢

/-- Type B frames coincide with Bishop frames up to normal row permutation. -/
theorem isTypeBFrameOn_iff_exists_isBishopFrameOn {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {I : Set ℝ} :
    IsTypeBFrameOn γ Z I ↔
      ∃ (σ : Equiv.Perm (Fin 3)) (b : ℝ → Fin 3 → ℝ),
        IsBishopFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) b I := by
  constructor
  · rintro ⟨σ, x₁, x₂, x₃, hZc, hx₁, hx₂, hx₃, hX⟩
    refine ⟨σ, fun s ↦ ![x₁ s, x₂ s, x₃ s], hZc, contDiffOn_pi.mpr fun i ↦ ?_, hX⟩
    fin_cases i <;> first | exact hx₁ | exact hx₂ | exact hx₃
  · rintro ⟨σ, b, hZc, hb, hX⟩
    refine ⟨σ, fun s ↦ b s 0, fun s ↦ b s 1, fun s ↦ b s 2, hZc,
      contDiffOn_pi.mp hb 0, contDiffOn_pi.mp hb 1, contDiffOn_pi.mp hb 2, ?_⟩
    have hmat : (fun s ↦ typeBMatrix (b s 0) (b s 1) (b s 2)) = (fun s ↦ bishopMatrix (b s)) := by
      funext s; rw [typeBMatrix_def]; congr 1; ext i; fin_cases i <;> rfl
    rw [hmat]; exact hX

/-- A curve admits a frame of Type B on `I` if and only if it admits a Bishop frame on `I`. -/
theorem admitsTypeBFrameOn_iff_admitsBishopFrameOn {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {I : Set ℝ} : AdmitsTypeBFrameOn γ I ↔ AdmitsBishopFrameOn γ I := by
  constructor
  · rintro ⟨Z, hZ⟩
    obtain ⟨σ, b, hB⟩ := isTypeBFrameOn_iff_exists_isBishopFrameOn.mp hZ
    exact ⟨fun s ↦ normalPermMatrix σ * Z s, b, hB⟩
  · rintro ⟨B, b, hB⟩
    exact ⟨B, isTypeBFrameOn_iff_exists_isBishopFrameOn.mpr
      ⟨1, b, by simpa only [normalPermMatrix_one, one_mul] using hB⟩⟩

private lemma admitsTypeFrameOn_iff_std (P : (ℝ → Matrix (Fin 4) (Fin 4) ℝ) →
    (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop) :
    (∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (σ : Equiv.Perm (Fin 3)) (x₁ x₂ x₃ : ℝ → ℝ),
        P (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃) ↔
      ∃ Z x₁ x₂ x₃, P Z x₁ x₂ x₃ :=
  ⟨fun ⟨Z, σ, x₁, x₂, x₃, h⟩ ↦ ⟨fun s ↦ normalPermMatrix σ * Z s, x₁, x₂, x₃, h⟩,
   fun ⟨Z, x₁, x₂, x₃, h⟩ ↦ ⟨Z, 1, x₁, x₂, x₃, by simpa [normalPermMatrix_one] using h⟩⟩

/-- Admitting a Type B frame on `I` is equivalent to admitting a standard Type B frame on `I`. -/
theorem admitsTypeBFrameOn_iff_exists_isStdTypeBFrameOn {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {I : Set ℝ} : AdmitsTypeBFrameOn γ I ↔ ∃ Z x₁ x₂ x₃, IsStdTypeBFrameOn γ Z x₁ x₂ x₃ I :=
  admitsTypeFrameOn_iff_std (fun Z x₁ x₂ x₃ ↦ IsStdTypeBFrameOn γ Z x₁ x₂ x₃ I)

/-- Admitting a Type C frame on `I` is equivalent to admitting a standard Type C frame on `I`. -/
theorem admitsTypeCFrameOn_iff_exists_isStdTypeCFrameOn {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {I : Set ℝ} : AdmitsTypeCFrameOn γ I ↔ ∃ Z x₁ x₂ x₃, IsStdTypeCFrameOn γ Z x₁ x₂ x₃ I :=
  admitsTypeFrameOn_iff_std (fun Z x₁ x₂ x₃ ↦ IsStdTypeCFrameOn γ Z x₁ x₂ x₃ I)

/-- Admitting a Type D frame on `I` is equivalent to admitting a standard Type D frame on `I`. -/
theorem admitsTypeDFrameOn_iff_exists_isStdTypeDFrameOn {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {I : Set ℝ} : AdmitsTypeDFrameOn γ I ↔ ∃ Z x₁ x₂ x₃, IsStdTypeDFrameOn γ Z x₁ x₂ x₃ I :=
  admitsTypeFrameOn_iff_std (fun Z x₁ x₂ x₃ ↦ IsStdTypeDFrameOn γ Z x₁ x₂ x₃ I)

/-- Admitting a Type F frame on `I` is equivalent to admitting a standard Type F frame on `I`. -/
theorem admitsTypeFFrameOn_iff_exists_isStdTypeFFrameOn {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {I : Set ℝ} : AdmitsTypeFFrameOn γ I ↔ ∃ Z x₁ x₂ x₃, IsStdTypeFFrameOn γ Z x₁ x₂ x₃ I :=
  admitsTypeFrameOn_iff_std (fun Z x₁ x₂ x₃ ↦ IsStdTypeFFrameOn γ Z x₁ x₂ x₃ I)

private lemma isStdMatFrameOn_perm_iff (P : (ℝ → Matrix (Fin 4) (Fin 4) ℝ) →
    (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop) (σ : Equiv.Perm (Fin 3)) :
    (∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (x₁ x₂ x₃ : ℝ → ℝ),
        P (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃) ↔
      ∀ τ : Equiv.Perm (Fin 3), ∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (x₁ x₂ x₃ : ℝ → ℝ),
        P (fun s ↦ normalPermMatrix τ * Z s) x₁ x₂ x₃ := by
  refine ⟨fun ⟨Z, x₁, x₂, x₃, h⟩ τ ↦ ⟨fun s ↦ normalPermMatrix (σ * τ⁻¹) * Z s, x₁, x₂, x₃, ?_⟩,
    fun h ↦ h σ⟩
  have hZ : (fun s ↦ normalPermMatrix τ * (normalPermMatrix (σ * τ⁻¹) * Z s)) =
      (fun s ↦ normalPermMatrix σ * Z s) := by
    funext s; rw [← Matrix.mul_assoc, ← normalPermMatrix_mul, mul_assoc, inv_mul_cancel, mul_one]
  simpa only [hZ] using h

/-- Admitting a frame whose `σ`-permuted frame is standard Type B is equivalent to admitting one
for every `τ : Equiv.Perm (Fin 3)`. -/
theorem admitsTypeBFrameOn_perm_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {I : Set ℝ}
    (σ : Equiv.Perm (Fin 3)) : (∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (x₁ x₂ x₃ : ℝ → ℝ),
      IsStdTypeBFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I) ↔
    ∀ τ : Equiv.Perm (Fin 3), ∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (x₁ x₂ x₃ : ℝ → ℝ),
      IsStdTypeBFrameOn γ (fun s ↦ normalPermMatrix τ * Z s) x₁ x₂ x₃ I :=
  isStdMatFrameOn_perm_iff (fun Z x₁ x₂ x₃ ↦ IsStdTypeBFrameOn γ Z x₁ x₂ x₃ I) σ

/-- Admitting a frame whose `σ`-permuted frame is standard Type C is equivalent to admitting one
for every `τ : Equiv.Perm (Fin 3)`. -/
theorem admitsTypeCFrameOn_perm_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {I : Set ℝ}
    (σ : Equiv.Perm (Fin 3)) : (∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (x₁ x₂ x₃ : ℝ → ℝ),
      IsStdTypeCFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I) ↔
    ∀ τ : Equiv.Perm (Fin 3), ∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (x₁ x₂ x₃ : ℝ → ℝ),
      IsStdTypeCFrameOn γ (fun s ↦ normalPermMatrix τ * Z s) x₁ x₂ x₃ I :=
  isStdMatFrameOn_perm_iff (fun Z x₁ x₂ x₃ ↦ IsStdTypeCFrameOn γ Z x₁ x₂ x₃ I) σ

/-- Admitting a frame whose `σ`-permuted frame is standard Type D is equivalent to admitting one
for every `τ : Equiv.Perm (Fin 3)`. -/
theorem admitsTypeDFrameOn_perm_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {I : Set ℝ}
    (σ : Equiv.Perm (Fin 3)) : (∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (x₁ x₂ x₃ : ℝ → ℝ),
      IsStdTypeDFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I) ↔
    ∀ τ : Equiv.Perm (Fin 3), ∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (x₁ x₂ x₃ : ℝ → ℝ),
      IsStdTypeDFrameOn γ (fun s ↦ normalPermMatrix τ * Z s) x₁ x₂ x₃ I :=
  isStdMatFrameOn_perm_iff (fun Z x₁ x₂ x₃ ↦ IsStdTypeDFrameOn γ Z x₁ x₂ x₃ I) σ

/-- Admitting a frame whose `σ`-permuted frame is standard Type F is equivalent to admitting one
for every `τ : Equiv.Perm (Fin 3)`. -/
theorem admitsTypeFFrameOn_perm_iff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {I : Set ℝ}
    (σ : Equiv.Perm (Fin 3)) : (∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (x₁ x₂ x₃ : ℝ → ℝ),
      IsStdTypeFFrameOn γ (fun s ↦ normalPermMatrix σ * Z s) x₁ x₂ x₃ I) ↔
    ∀ τ : Equiv.Perm (Fin 3), ∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (x₁ x₂ x₃ : ℝ → ℝ),
      IsStdTypeFFrameOn γ (fun s ↦ normalPermMatrix τ * Z s) x₁ x₂ x₃ I :=
  isStdMatFrameOn_perm_iff (fun Z x₁ x₂ x₃ ↦ IsStdTypeFFrameOn γ Z x₁ x₂ x₃ I) σ

/-- The $16$ nondegenerate 3-entry upper-triangular patterns on `Fin 4` (having no structurally
zero column in the corresponding skew-symmetric matrix). -/
def nondegUpperPatterns4 : Finset (Finset (Fin 4 × Fin 4)) :=
  (upperTriPairs4.powersetCard 3).filter fun S ↦ ∀ j : Fin 4, ∃ i : Fin 4, (i, j) ∈ S ∨ (j, i) ∈ S
/-- $\mathfrak{S}_3$-orbit of the Type B pattern `{(0, 1), (0, 2), (0, 3)}`. -/
def typeBPatterns4 : Finset (Finset (Fin 4 × Fin 4)) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin 3) ↦ permUpperPattern σ {(0, 1), (0, 2), (0, 3)}
/-- $\mathfrak{S}_3$-orbit of the Type C pattern `{(0, 1), (0, 2), (1, 3)}`. -/
def typeCPatterns4 : Finset (Finset (Fin 4 × Fin 4)) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin 3) ↦ permUpperPattern σ {(0, 1), (0, 2), (1, 3)}
/-- $\mathfrak{S}_3$-orbit of the Type D pattern `{(0, 1), (1, 2), (1, 3)}`. -/
def typeDPatterns4 : Finset (Finset (Fin 4 × Fin 4)) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin 3) ↦ permUpperPattern σ {(0, 1), (1, 2), (1, 3)}
/-- $\mathfrak{S}_3$-orbit of the Type F pattern `{(0, 1), (1, 2), (2, 3)}`. -/
def typeFPatterns4 : Finset (Finset (Fin 4 × Fin 4)) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin 3) ↦ permUpperPattern σ {(0, 1), (1, 2), (2, 3)}

/-- There are $16$ nondegenerate 3-entry upper-triangular patterns in $M_4(\mathbb{R})$. -/
theorem card_nondegUpperPatterns4 : nondegUpperPatterns4.card = 16 := by decide
/-- Type B has $1$ upper-triangular pattern under normal row permutations. -/
theorem card_typeBPatterns4 : typeBPatterns4.card = 1 := by decide
/-- Type C has $6$ upper-triangular patterns under normal row permutations. -/
theorem card_typeCPatterns4 : typeCPatterns4.card = 6 := by decide
/-- Type D has $3$ upper-triangular patterns under normal row permutations. -/
theorem card_typeDPatterns4 : typeDPatterns4.card = 3 := by decide
/-- Type F has $6$ upper-triangular patterns under normal row permutations. -/
theorem card_typeFPatterns4 : typeFPatterns4.card = 6 := by decide

/-- The four $\mathfrak{S}_3$-orbits `typeBPatterns4`, `typeCPatterns4`, `typeDPatterns4`, and
`typeFPatterns4` are pairwise disjoint. -/
theorem disjoint_typePatterns4 :
    Disjoint typeBPatterns4 typeCPatterns4 ∧ Disjoint typeBPatterns4 typeDPatterns4 ∧
      Disjoint typeBPatterns4 typeFPatterns4 ∧ Disjoint typeCPatterns4 typeDPatterns4 ∧
      Disjoint typeCPatterns4 typeFPatterns4 ∧ Disjoint typeDPatterns4 typeFPatterns4 := by decide

/-- The $16$ nondegenerate 3-entry upper-triangular patterns partition into the four
$\mathfrak{S}_3$-orbits of Types B, C, D, and F. -/
theorem nondegUpperPatterns4_eq_union :
    nondegUpperPatterns4 =
      typeBPatterns4 ∪ typeCPatterns4 ∪ typeDPatterns4 ∪ typeFPatterns4 := by decide

end GeneralizedBishopFrames

end Papers.arxiv_2201_03022
