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
# Examples of Curves With and Without Type C Generalized Bishop Frames in $\mathbb{R}^4$

Formalization of Section 4 (, `main.tex`,
lines 967–1360) of Nomoto–Nozawa (`arXiv:2201.03022v1`) under standard Lean axioms:

1. **Non-existence of Type C frames**: construction of the smooth Bishop curvature vector
   `noTypeCCurvature` supported sequentially on $(-\infty, 0) \cup (2, \infty)$, $(0, 1)$, and
   $(1, 2)$, realization by a global unit-speed curve in $\mathbb{R}^4$, and proof via the
   $\mathrm{O}(3)$ gauge ODE and 4-case normal-axis analysis that no curve with this Bishop
   curvature admits a generalized Bishop frame of type C.
2. **Admissible Type C example**: construction of the truncated smooth Bishop curvature vector
   `admissibleTypeCCurvature` obtained by omitting the $(2, \infty)$ bump from $b_1$, and explicit
   construction of a standard Type C frame via a smooth $\pi/2$ normal rotation angle
   $\theta(s) = \frac{\pi}{2}\psi(s)$.

## Main declarations

- `Papers.arxiv_2201_03022.exists_arcLengthCurve_with_bishopCurvature`,
  `Papers.arxiv_2201_03022.noTypeCCurvature`,
  `Papers.arxiv_2201_03022.noTypeCCurvature_def`,
  `Papers.arxiv_2201_03022.contDiff_noTypeCCurvature`,
  `Papers.arxiv_2201_03022.exists_regularCurve_with_noTypeCCurvature`,
  `Papers.arxiv_2201_03022.noTypeCCurvature_two_lt_not_collinear_e3`,
  `Papers.arxiv_2201_03022.not_admitsTypeCFrame_of_noTypeCCurvature`,
  `Papers.arxiv_2201_03022.exists_arcLengthCurve_not_admitsTypeC`,
  `Papers.arxiv_2201_03022.exists_regularCurve_not_admitsTypeC`.
- `Papers.arxiv_2201_03022.admissibleTypeCCurvature`,
  `Papers.arxiv_2201_03022.admissibleTypeCCurvature_def`,
  `Papers.arxiv_2201_03022.contDiff_admissibleTypeCCurvature`,
  `Papers.arxiv_2201_03022.exists_regularCurve_with_admissibleTypeCCurvature`,
  `Papers.arxiv_2201_03022.admitsTypeCFrame_of_admissibleTypeCCurvature`,
  `Papers.arxiv_2201_03022.exists_regularCurve_admitsTypeB_and_TypeC`.

## Source correspondence

- Section 1, Theorem 1.2 (, Type C non-existence half,
  `main.tex`, lines 262–266 and 1019–1020):
  `exists_arcLengthCurve_not_admitsTypeC`, `exists_regularCurve_not_admitsTypeC`.
- Section 4, Proposition 4.1 (, `main.tex`,
  lines 1038–1341): `noTypeCCurvature`, `contDiff_noTypeCCurvature`,
  `exists_regularCurve_with_noTypeCCurvature`, `not_admitsTypeCFrame_of_noTypeCCurvature`.
- Section 4 concluding note (`main.tex`, lines 1344–1359):
  `admissibleTypeCCurvature`, `contDiff_admissibleTypeCCurvature`,
  `exists_regularCurve_with_admissibleTypeCCurvature`,
  `admitsTypeCFrame_of_admissibleTypeCCurvature`,
  `exists_regularCurve_admitsTypeB_and_TypeC`.

## Formalization Notes

In the proof of Proposition 4.1 (`arXiv:2201.03022v1`, `main.tex:1175`), the prose writes that
${}^t\bm{b}$ is tangent to $e_3$ for $s > 1$, whereas $b$ vanishes at $s = 2$ and is tangent to
$e_1$ for $s > 2$ (as stated in `main.tex:1183`); this is witnessed by
`noTypeCCurvature_two_lt_not_collinear_e3`.
-/

public section

namespace Papers.arxiv_2201_03022

open InnerProductGeometry Matrix Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

/-! ### Realization of arbitrary smooth Bishop curvatures in $\mathbb{R}^4$ -/

section BishopRealization

private lemma contDiffOn_ofMatrix4 {f : ℝ → Fin 4 → Fin 4 → ℝ} {I : Set ℝ}
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun s ↦ f s i j) I) :
    ContDiffOn ℝ ∞ (fun s ↦ Matrix.of (f s)) I :=
  ofMatrix4CLM.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hf i j)

private lemma contDiffOn_bishopMatrix4 {b : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hb : ContDiffOn ℝ ∞ b I) : ContDiffOn ℝ ∞ (fun s ↦ bishopMatrix (b s)) I := by
  refine (contDiffOn_ofMatrix4 fun i j ↦ ?_).congr fun s _ ↦ bishopMatrix_def (b s)
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simpa using contDiffOn_const
  · simpa using contDiffOn_pi.mp hb j'
  · simpa using (contDiffOn_pi.mp hb i').neg
  · simpa using contDiffOn_const

/-- Every smooth curvature vector $b : \mathbb{R} \to \mathbb{R}^3$ is realized as the Bishop
curvature of a unit-speed curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ with global Bishop frame
$(B, b)$. -/
theorem exists_arcLengthCurve_with_bishopCurvature {b : ℝ → Fin 3 → ℝ} (hb : ContDiff ℝ ∞ b) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (B : ℝ → Matrix (Fin 4) (Fin 4) ℝ),
      IsArcLengthCurve γ ∧ IsBishopFrame γ B b := by
  have hX_smooth : ContDiffOn ℝ ∞ (fun s ↦ bishopMatrix (b s)) univ :=
    contDiffOn_bishopMatrix4 hb.contDiffOn
  obtain ⟨B, hB_smooth, _, hB_orth, hB_deriv⟩ := exists_orthogonal_matrix_ode_on
    isOpen_univ isConnected_univ (mem_univ (0 : ℝ)) hX_smooth
    (fun s _ ↦ transpose_bishopMatrix (b s)) (Submonoid.one_mem _)
  obtain ⟨γ, hγ_arc, hγ_tan⟩ := exists_arcLength_curve_with_tangent isOpen_univ isConnected_univ
    (contDiffOn_frameRow hB_smooth 0) fun s hs ↦ norm_frameRow_eq_one (hB_orth s hs) 0
  exact ⟨γ, B, hγ_arc, ⟨⟨hB_smooth, hB_orth, fun s hs ↦ (hγ_tan s hs).symm⟩,
    hb.contDiffOn, hX_smooth, hB_deriv⟩⟩

end BishopRealization

/-! ### Normal $y$-axis rotations and the Type C gauge ODE -/

section NormalRotationGauge

private noncomputable def ofMatrix3CLM :
    (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 3 fun f ↦ by
      have hsup : ((Finset.univ : Finset (Fin 3)).sup fun i ↦ ∑ j : Fin 3, ‖f i j‖₊) ≤
          (3 : NNReal) * ‖f‖₊ := Finset.sup_le fun i _ ↦
        (Finset.sum_le_sum fun j _ ↦
          (nnNorm_le_pi_nnNorm (f i) j).trans (nnNorm_le_pi_nnNorm f i)).trans (by simp)
      change ‖Matrix.of f‖ ≤ (3 : ℝ) * ‖f‖
      rw [Matrix.linfty_opNorm_def]; exact_mod_cast hsup

private lemma contDiffOn_ofMatrix3 {f : ℝ → Fin 3 → Fin 3 → ℝ} {I : Set ℝ}
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun s ↦ f s i j) I) :
    ContDiffOn ℝ ∞ (fun s ↦ Matrix.of (f s)) I :=
  ofMatrix3CLM.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hf i j)

private def typeCNormalBlock (c₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, c₃], ![0, 0, 0], ![-c₃, 0, 0]]

private noncomputable def rotY3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos θ, 0, Real.sin θ], ![0, 1, 0], ![-Real.sin θ, 0, Real.cos θ]]

private lemma rotY3_zero : rotY3 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotY3]

private lemma rotY3_mem_orthogonalGroup (θ : ℝ) :
    rotY3 θ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotY3, Matrix.mul_apply, Fin.sum_univ_three]
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma rotY3_mulVec_zero (θ : ℝ) (v : Fin 3 → ℝ) :
    (rotY3 θ *ᵥ v) 0 = Real.cos θ * v 0 + Real.sin θ * v 2 := by
  simp [rotY3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma rotY3_mulVec_one (θ : ℝ) (v : Fin 3 → ℝ) :
    (rotY3 θ *ᵥ v) 1 = v 1 := by
  simp [rotY3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma rotY3_mulVec_two (θ : ℝ) (v : Fin 3 → ℝ) :
    (rotY3 θ *ᵥ v) 2 = -Real.sin θ * v 0 + Real.cos θ * v 2 := by
  simp [rotY3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma hasDerivAt_rotY3 {θ : ℝ → ℝ} {θ' s : ℝ} (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun r ↦ rotY3 (θ r)) (typeCNormalBlock θ' * rotY3 (θ s)) s := by
  refine hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa [rotY3, typeCNormalBlock, Matrix.mul_apply, Fin.sum_univ_three, mul_comm] using hθ.cos
  · simpa [rotY3, typeCNormalBlock, Matrix.mul_apply, Fin.sum_univ_three] using
      hasDerivAt_const s (0 : ℝ)
  · simpa [rotY3, typeCNormalBlock, Matrix.mul_apply, Fin.sum_univ_three, mul_comm] using hθ.sin
  · simpa [rotY3, typeCNormalBlock, Matrix.mul_apply, Fin.sum_univ_three] using
      hasDerivAt_const s (0 : ℝ)
  · simpa [rotY3, typeCNormalBlock, Matrix.mul_apply, Fin.sum_univ_three] using
      hasDerivAt_const s (1 : ℝ)
  · simpa [rotY3, typeCNormalBlock, Matrix.mul_apply, Fin.sum_univ_three] using
      hasDerivAt_const s (0 : ℝ)
  · simpa [rotY3, typeCNormalBlock, Matrix.mul_apply, Fin.sum_univ_three, mul_comm] using
      hθ.sin.fun_neg
  · simpa [rotY3, typeCNormalBlock, Matrix.mul_apply, Fin.sum_univ_three] using
      hasDerivAt_const s (0 : ℝ)
  · simpa [rotY3, typeCNormalBlock, Matrix.mul_apply, Fin.sum_univ_three, mul_comm] using hθ.cos

private lemma contDiff_rotY3 {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (fun s ↦ rotY3 (θ s)) := by
  refine contDiffOn_univ.mp (contDiffOn_ofMatrix3 fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  · simpa [rotY3] using hθ.cos.contDiffOn
  · simpa [rotY3] using contDiffOn_const
  · simpa [rotY3] using hθ.sin.contDiffOn
  · simpa [rotY3] using contDiffOn_const
  · simpa [rotY3] using contDiffOn_const
  · simpa [rotY3] using contDiffOn_const
  · simpa [rotY3] using hθ.sin.neg.contDiffOn
  · simpa [rotY3] using contDiffOn_const
  · simpa [rotY3] using hθ.cos.contDiffOn

private lemma gauge_block_succ_succ (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (c₁ c₂ c₃ : ℝ) (i j : Fin 3) :
    (typeCMatrix c₁ c₂ c₃ * liftNormalMatrix Q - liftNormalMatrix Q * bishopMatrix b)
      i.succ j.succ = (typeCNormalBlock c₃ * Q) i j := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fin.sum_univ_succ (n := 3), liftNormalMatrix_zero_succ, liftNormalMatrix_succ_zero,
    liftNormalMatrix_succ_succ, bishopMatrix_succ_succ, mul_zero, zero_mul, zero_add,
    Finset.sum_const_zero, sub_zero]
  fin_cases i <;> fin_cases j <;>
    simp [typeCNormalBlock, Matrix.mul_apply, Fin.sum_univ_three]

private lemma gauge_block_succ_zero (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (c₁ c₂ c₃ : ℝ) (i : Fin 3) :
    (typeCMatrix c₁ c₂ c₃ * liftNormalMatrix Q - liftNormalMatrix Q * bishopMatrix b)
      i.succ 0 = (Q *ᵥ b) i - ![c₁, c₂, 0] i := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fin.sum_univ_succ (n := 3), liftNormalMatrix_zero_zero, liftNormalMatrix_succ_zero,
    liftNormalMatrix_succ_succ, bishopMatrix_zero_zero, bishopMatrix_succ_zero, mul_one, mul_zero,
    zero_add, add_zero, Finset.sum_const_zero, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma gauge_block_zero_succ {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {b : Fin 3 → ℝ} {c₁ c₂ c₃ : ℝ}
    (hvec : Q *ᵥ b = ![c₁, c₂, 0]) (j : Fin 3) :
    (typeCMatrix c₁ c₂ c₃ * liftNormalMatrix Q - liftNormalMatrix Q * bishopMatrix b)
      0 j.succ = 0 := by
  have hQtQ : (Qᵀ * Q) *ᵥ b = b := by
    rw [(Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).mp hQ, one_mulVec]
  have hb_j : c₁ * Q 0 j + c₂ * Q 1 j = b j := by
    have h0 := congrFun hQtQ j
    rw [← mulVec_mulVec, hvec] at h0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using h0
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fin.sum_univ_succ (n := 3), liftNormalMatrix_zero_zero, liftNormalMatrix_zero_succ,
    liftNormalMatrix_succ_succ, bishopMatrix_zero_succ, bishopMatrix_succ_succ, mul_zero, one_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  have hsum : ∑ k : Fin 3, typeCMatrix c₁ c₂ c₃ 0 k.succ * Q k j = c₁ * Q 0 j + c₂ * Q 1 j := by
    simp [Fin.sum_univ_three]
  linarith

private lemma gauge_block_zero_zero (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (c₁ c₂ c₃ : ℝ) :
    (typeCMatrix c₁ c₂ c₃ * liftNormalMatrix Q - liftNormalMatrix Q * bishopMatrix b) 0 0 = 0 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp [Fin.sum_univ_succ (n := 3)]

private lemma bishop_to_stdTypeC_gauge
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {B C : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {b : ℝ → Fin 3 → ℝ} {c₁ c₂ c₃ : ℝ → ℝ}
    (hB : IsBishopFrame γ B b) (hC : IsStdTypeCFrame γ C c₁ c₂ c₃) :
    ∃ (Gbar₀ : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ → ℝ),
      Gbar₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      θ 0 = 0 ∧
      (∀ s, HasDerivAt θ (c₃ s) s) ∧
      (∀ s, (Gbar₀ *ᵥ b s) 1 = c₂ s) ∧
      ∀ s, -Real.sin (θ s) * (Gbar₀ *ᵥ b s) 0 + Real.cos (θ s) * (Gbar₀ *ᵥ b s) 2 = 0 := by
  obtain ⟨hB_cf, _, hB_coeff⟩ := isBishopFrame_iff.mp hB
  have hB_on : IsCurveFrameOn γ B univ := (isCurveFrame_def γ B).mp hB_cf
  obtain ⟨_, hB_orth, _⟩ := isCurveFrame_iff.mp hB_cf
  obtain ⟨_, hB_deriv⟩ := hasFrameCoeffMatrix_iff.mp hB_coeff
  obtain ⟨hC_on, _, _, hc₃_sm, hC_coeff⟩ :=
    isStdTypeCFrameOn_iff.mp (isStdTypeCFrame_iff.mp hC)
  obtain ⟨_, hC_orth, _⟩ := isCurveFrameOn_iff.mp hC_on
  obtain ⟨_, hC_deriv⟩ := hasFrameCoeffMatrixOn_iff.mp hC_coeff
  have hc₃_cont : Continuous c₃ := (contDiffOn_univ.mp hc₃_sm).continuous
  have hG_lift := exists_liftNormalMatrix_frameTransform hB_on hC_on
  obtain ⟨_, hG_deriv⟩ := hasDerivAt_frameTransform
    (fun s _ ↦ hB_orth s) (fun s _ ↦ hB_deriv s) hC_orth hC_deriv
  let Gbar : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s ↦ Matrix.of fun i j ↦ (C s * (B s)⁻¹) i.succ j.succ
  have hG_eq : ∀ s, C s * (B s)⁻¹ = liftNormalMatrix (Gbar s) := fun s ↦ by
    obtain ⟨Q, _, hQ⟩ := hG_lift s (mem_univ s)
    have hQG : Gbar s = Q := by ext i j; simp [Gbar, hQ]
    rw [hQG, hQ]
  have hGbar_orth : ∀ s, Gbar s ∈ Matrix.orthogonalGroup (Fin 3) ℝ := fun s ↦ by
    obtain ⟨Q, hQ_orth, hQ⟩ := hG_lift s (mem_univ s)
    have hQG : Gbar s = Q := by ext i j; simp [Gbar, hQ]
    rwa [hQG]
  have hGbar_deriv : ∀ s, HasDerivAt Gbar (typeCNormalBlock (c₃ s) * Gbar s) s := fun s ↦ by
    refine hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦ ?_
    refine (hasDerivAt_matrix_iff_entrywise.mp
      (hG_deriv s (mem_univ s)) i.succ j.succ).congr_deriv ?_
    rw [hG_eq s, gauge_block_succ_succ]
  have hGbar_vec : ∀ s, Gbar s *ᵥ b s = ![c₁ s, c₂ s, 0] := fun s ↦ by
    ext i
    have h0_ev : (fun r ↦ (C r * (B r)⁻¹) i.succ 0) = fun _ ↦ (0 : ℝ) := by
      funext r; rw [hG_eq r, liftNormalMatrix_succ_zero]
    have h0 := (hasDerivAt_matrix_iff_entrywise.mp (hG_deriv s (mem_univ s)) i.succ 0).unique
      (h0_ev ▸ hasDerivAt_const s (0 : ℝ))
    rw [hG_eq s, gauge_block_succ_zero, sub_eq_zero] at h0
    exact h0
  let θ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, c₃ u
  have hθ_deriv : ∀ s, HasDerivAt θ (c₃ s) s := fun s ↦
    (hc₃_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  let Gbar₀ : Matrix (Fin 3) (Fin 3) ℝ := Gbar 0
  have hsol_deriv : ∀ s ∈ (univ : Set ℝ),
      HasDerivAt (fun r ↦ rotY3 (θ r) * Gbar₀)
        (typeCNormalBlock (c₃ s) * (rotY3 (θ s) * Gbar₀)) s := fun s _ ↦ by
    refine ((hasDerivAt_rotY3 (hθ_deriv s)).mul_const Gbar₀).congr_deriv ?_
    rw [Matrix.mul_assoc]
  have hX_cont : ContinuousOn (fun s ↦ typeCNormalBlock (c₃ s)) univ := by
    refine (contDiffOn_ofMatrix3 fun i j ↦ ?_).continuousOn
    fin_cases i <;> fin_cases j <;>
      simp [contDiffOn_const, hc₃_sm, hc₃_sm.neg]
  have hsol_eq : EqOn Gbar (fun r ↦ rotY3 (θ r) * Gbar₀) univ :=
    eqOn_of_hasDerivAt_matrix_mul_left isOpen_univ isConnected_univ.isPreconnected
      hX_cont (fun s _ ↦ hGbar_deriv s) hsol_deriv (mem_univ (0 : ℝ))
      (by simp [θ, rotY3_zero, Gbar₀])
  refine ⟨Gbar₀, θ, hGbar_orth 0, intervalIntegral.integral_same, hθ_deriv, fun s ↦ ?_, fun s ↦ ?_⟩
  · have h1 := congrFun (hGbar_vec s) 1
    rw [hsol_eq (mem_univ s), ← mulVec_mulVec, rotY3_mulVec_one] at h1
    exact h1
  · have h2 := congrFun (hGbar_vec s) 2
    rw [hsol_eq (mem_univ s), ← mulVec_mulVec, rotY3_mulVec_two] at h2
    exact h2

end NormalRotationGauge

/-! ### Non-existence of Type C generalized Bishop frames -/

section NonExistenceTypeC

/-- The smooth curvature vector $b = (b_1, b_2, b_3) : \mathbb{R} \to \mathbb{R}^3$ supported
sequentially on $(-\infty, 0) \cup (2, \infty)$, $(0, 1)$, and $(1, 2)$. -/
noncomputable def noTypeCCurvature (s : ℝ) : Fin 3 → ℝ :=
  ![expNegInvGlue (-s) + expNegInvGlue (s - 2),
    expNegInvGlue (s * (1 - s)),
    expNegInvGlue ((s - 1) * (2 - s))]

lemma noTypeCCurvature_def (s : ℝ) :
    noTypeCCurvature s =
      ![expNegInvGlue (-s) + expNegInvGlue (s - 2),
        expNegInvGlue (s * (1 - s)),
        expNegInvGlue ((s - 1) * (2 - s))] := by
  rfl

@[simp] lemma noTypeCCurvature_apply_zero (s : ℝ) :
    noTypeCCurvature s 0 = expNegInvGlue (-s) + expNegInvGlue (s - 2) := by
  simp [noTypeCCurvature_def]

@[simp] lemma noTypeCCurvature_apply_one (s : ℝ) :
    noTypeCCurvature s 1 = expNegInvGlue (s * (1 - s)) := by
  simp [noTypeCCurvature_def]

@[simp] lemma noTypeCCurvature_apply_two (s : ℝ) :
    noTypeCCurvature s 2 = expNegInvGlue ((s - 1) * (2 - s)) := by
  simp [noTypeCCurvature_def]

/-- The curvature vector `noTypeCCurvature` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_noTypeCCurvature : ContDiff ℝ ∞ noTypeCCurvature := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact (expNegInvGlue.contDiff.comp contDiff_neg).add
      (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))
  · exact expNegInvGlue.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))
  · exact expNegInvGlue.contDiff.comp
      ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id))

/-- There exists a unit-speed curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ admitting a global Bishop
frame with curvature `noTypeCCurvature`. -/
theorem exists_regularCurve_with_noTypeCCurvature :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (B : ℝ → Matrix (Fin 4) (Fin 4) ℝ),
      IsArcLengthCurve γ ∧ IsBishopFrame γ B noTypeCCurvature :=
  exists_arcLengthCurve_with_bishopCurvature contDiff_noTypeCCurvature

private lemma noTypeCCurvature_of_lt_zero {s : ℝ} (hs : s < 0) :
    noTypeCCurvature s = Real.exp s⁻¹ • Pi.single 0 1 := by
  have h0 : expNegInvGlue (-s) = Real.exp s⁻¹ := by
    simp [expNegInvGlue, not_le.mpr (neg_pos.mpr hs)]
  have h2 : expNegInvGlue (s - 2) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  have h12 : expNegInvGlue (s * (1 - s)) = 0 :=
    expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hs.le (by linarith))
  have h23 : expNegInvGlue ((s - 1) * (2 - s)) = 0 :=
    expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  ext i; fin_cases i <;> simp [h0, h2, h12, h23]

private lemma noTypeCCurvature_of_mem_Ioo_zero_one {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    noTypeCCurvature s = Real.exp (-(s * (1 - s))⁻¹) • Pi.single 1 1 := by
  have hpos : 0 < s * (1 - s) := mul_pos hs.1 (sub_pos.mpr hs.2)
  have h0 : expNegInvGlue (-s) = 0 := expNegInvGlue.zero_of_nonpos (by linarith [hs.1])
  have h2 : expNegInvGlue (s - 2) = 0 := expNegInvGlue.zero_of_nonpos (by linarith [hs.2])
  have h12 : expNegInvGlue (s * (1 - s)) = Real.exp (-(s * (1 - s))⁻¹) := by
    simp [expNegInvGlue, not_le.mpr hpos]
  have h23 : expNegInvGlue ((s - 1) * (2 - s)) = 0 :=
    expNegInvGlue.zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (by linarith [hs.2]))
  ext i; fin_cases i <;> simp [h0, h2, h12, h23]

private lemma noTypeCCurvature_of_mem_Ioo_one_two {s : ℝ} (hs : s ∈ Ioo (1 : ℝ) 2) :
    noTypeCCurvature s = Real.exp (-((s - 1) * (2 - s))⁻¹) • Pi.single 2 1 := by
  have hpos : 0 < (s - 1) * (2 - s) := mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
  have h0 : expNegInvGlue (-s) = 0 := expNegInvGlue.zero_of_nonpos (by linarith [hs.1])
  have h2 : expNegInvGlue (s - 2) = 0 := expNegInvGlue.zero_of_nonpos (by linarith [hs.2])
  have h12 : expNegInvGlue (s * (1 - s)) = 0 :=
    expNegInvGlue.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.1]) (by linarith [hs.1]))
  have h23 : expNegInvGlue ((s - 1) * (2 - s)) = Real.exp (-((s - 1) * (2 - s))⁻¹) := by
    simp [expNegInvGlue, not_le.mpr hpos]
  ext i; fin_cases i <;> simp [h0, h2, h12, h23]

private lemma noTypeCCurvature_of_two_lt {s : ℝ} (hs : 2 < s) :
    noTypeCCurvature s = Real.exp (-(s - 2)⁻¹) • Pi.single 0 1 := by
  have h0 : expNegInvGlue (-s) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  have h2 : expNegInvGlue (s - 2) = Real.exp (-(s - 2)⁻¹) := by
    simp [expNegInvGlue, not_le.mpr (sub_pos.mpr hs)]
  have h12 : expNegInvGlue (s * (1 - s)) = 0 :=
    expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  have h23 : expNegInvGlue ((s - 1) * (2 - s)) = 0 :=
    expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  ext i; fin_cases i <;> simp [h0, h2, h12, h23]

/-- For every $s > 2$, `noTypeCCurvature s` is not collinear with the third standard basis vector
$e_3$ (instead it is a positive multiple of $e_1$). -/
theorem noTypeCCurvature_two_lt_not_collinear_e3 {s : ℝ} (hs : 2 < s) :
    ¬ ∃ c : ℝ, noTypeCCurvature s = c • Pi.single 2 1 := by
  rintro ⟨c, hc⟩
  have h0 := congrFun hc 0
  rw [noTypeCCurvature_of_two_lt hs] at h0
  simp at h0

private lemma mulVec_smul_single_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ) (k i : Fin 3) :
    (M *ᵥ (β • Pi.single k 1)) i = β * M i k := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq', mul_comm]

private lemma const_angle_on_interval_of_single
    {Gbar₀ : Matrix (Fin 3) (Fin 3) ℝ} {b : ℝ → Fin 3 → ℝ} {θ c₃ : ℝ → ℝ}
    (hθ_deriv : ∀ s, HasDerivAt θ (c₃ s) s)
    (horth_eq : ∀ s, -Real.sin (θ s) * (Gbar₀ *ᵥ b s) 0 + Real.cos (θ s) * (Gbar₀ *ᵥ b s) 2 = 0)
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conn : IsPreconnected J)
    {k : Fin 3} {β : ℝ → ℝ}
    (hbJ : ∀ s ∈ J, b s = β s • Pi.single k 1)
    (hβJ : ∀ s ∈ J, 0 < β s)
    (hk_ne : Gbar₀ 0 k ≠ 0 ∨ Gbar₀ 2 k ≠ 0) :
    (∀ s ∈ J, c₃ s = 0) ∧ ∀ s₁ ∈ J, ∀ s₂ ∈ J, θ s₁ = θ s₂ := by
  have hlin : ∀ s ∈ J, -Real.sin (θ s) * Gbar₀ 0 k + Real.cos (θ s) * Gbar₀ 2 k = 0 := by
    intro s hs
    have h0 := horth_eq s
    rw [hbJ s hs, mulVec_smul_single_apply, mulVec_smul_single_apply] at h0
    have hfac : β s * (-Real.sin (θ s) * Gbar₀ 0 k + Real.cos (θ s) * Gbar₀ 2 k) = 0 := by
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left (hβJ s hs).ne'
  have hc₃ : ∀ s ∈ J, c₃ s = 0 := by
    intro s hs
    let f : ℝ → ℝ := fun r ↦ -Real.sin (θ r) * Gbar₀ 0 k + Real.cos (θ r) * Gbar₀ 2 k
    have hf_deriv : HasDerivAt f
        (-c₃ s * (Real.cos (θ s) * Gbar₀ 0 k + Real.sin (θ s) * Gbar₀ 2 k)) s := by
      have hd1 := (((Real.hasDerivAt_sin (θ s)).comp s (hθ_deriv s)).neg).mul_const (Gbar₀ 0 k)
      have hd2 := ((Real.hasDerivAt_cos (θ s)).comp s (hθ_deriv s)).mul_const (Gbar₀ 2 k)
      refine (hd1.add hd2).congr_deriv ?_; ring
    have hf_zero : f =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hJ_open.mem_nhds hs) hlin
    have hd_zero := hf_deriv.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hf_zero)
    have hA_ne : Real.cos (θ s) * Gbar₀ 0 k + Real.sin (θ s) * Gbar₀ 2 k ≠ 0 := by
      intro hA0
      have hB0 : -Real.sin (θ s) * Gbar₀ 0 k + Real.cos (θ s) * Gbar₀ 2 k = 0 := hlin s hs
      have hsq : Gbar₀ 0 k ^ 2 + Gbar₀ 2 k ^ 2 = 0 := by
        linear_combination (Gbar₀ 0 k ^ 2 + Gbar₀ 2 k ^ 2) * (Real.sin_sq_add_cos_sq (θ s)).symm +
          (Real.cos (θ s) * Gbar₀ 0 k + Real.sin (θ s) * Gbar₀ 2 k) * hA0 +
          (-Real.sin (θ s) * Gbar₀ 0 k + Real.cos (θ s) * Gbar₀ 2 k) * hB0
      rcases hk_ne with h0 | h2
      · exact h0 (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Gbar₀ 2 k)]))
      · exact h2 (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Gbar₀ 0 k)]))
    have hprod : c₃ s * (Real.cos (θ s) * Gbar₀ 0 k + Real.sin (θ s) * Gbar₀ 2 k) = 0 := by
      linarith
    exact (mul_eq_zero.mp hprod).resolve_right hA_ne
  refine ⟨hc₃, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  exact hJ_open.is_const_of_deriv_eq_zero hJ_conn
    (fun r _ ↦ (hθ_deriv r).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by simp [(hθ_deriv r).deriv, hc₃ r hr]) hs₁ hs₂

private lemma orth3_col_norm_sq {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (k : Fin 3) :
    G 0 k ^ 2 + G 1 k ^ 2 + G 2 k ^ 2 = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).mp hG) k) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at h
  linarith [sq (G 0 k), sq (G 1 k), sq (G 2 k)]

private lemma orth3_col_inner {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {j k : Fin 3} (hjk : j ≠ k) :
    G 0 j * G 0 k + G 1 j * G 1 k + G 2 j * G 2 k = 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).mp hG) j) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hjk,
    Fin.sum_univ_three] at h
  exact h

private lemma orth3_row2_norm_sq {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    G 2 0 ^ 2 + G 2 1 ^ 2 + G 2 2 ^ 2 = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ)).mp hG) 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at h
  linarith [sq (G 2 0), sq (G 2 1), sq (G 2 2)]

private lemma orth3_col_zero_two_implies {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {k j : Fin 3}
    (hk0 : G 0 k = 0) (hk2 : G 2 k = 0) (hjk : j ≠ k) :
    G 1 j = 0 ∧ (G 0 j ≠ 0 ∨ G 2 j ≠ 0) := by
  have hkn := orth3_col_norm_sq hG k
  rw [hk0, hk2] at hkn
  have hk1_ne : G 1 k ≠ 0 := fun h1 ↦ by rw [h1] at hkn; norm_num at hkn
  have hinner := orth3_col_inner hG hjk
  rw [hk0, hk2] at hinner
  have hj1 : G 1 j = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hk1_ne
  have hjn := orth3_col_norm_sq hG j
  rw [hj1] at hjn
  refine ⟨hj1, ?_⟩
  by_contra hnot
  push Not at hnot
  rw [hnot.1, hnot.2] at hjn
  norm_num at hjn

private lemma two_interval_orth_contradiction
    {Gbar₀ : Matrix (Fin 3) (Fin 3) ℝ} (hGbar₀ : Gbar₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {b : ℝ → Fin 3 → ℝ} {θ c₃ : ℝ → ℝ}
    (hθ_deriv : ∀ s, HasDerivAt θ (c₃ s) s)
    (horth_eq : ∀ s, -Real.sin (θ s) * (Gbar₀ *ᵥ b s) 0 + Real.cos (θ s) * (Gbar₀ *ᵥ b s) 2 = 0)
    {j₁ j₂ : Fin 3} (hj_ne : j₁ ≠ j₂)
    (hj₁_1 : Gbar₀ 1 j₁ = 0) (hj₂_1 : Gbar₀ 1 j₂ = 0)
    (hj₁_02 : Gbar₀ 0 j₁ ≠ 0 ∨ Gbar₀ 2 j₁ ≠ 0) (hj₂_02 : Gbar₀ 0 j₂ ≠ 0 ∨ Gbar₀ 2 j₂ ≠ 0)
    {J₁ J₂ : Set ℝ} (hJ₁_open : IsOpen J₁) (hJ₁_conn : IsPreconnected J₁)
    (hJ₂_open : IsOpen J₂) (hJ₂_conn : IsPreconnected J₂)
    {p s₁ s₂ : ℝ} (hp₁ : p ∈ closure J₁) (hp₂ : p ∈ closure J₂) (hs₁ : s₁ ∈ J₁) (hs₂ : s₂ ∈ J₂)
    {β₁ β₂ : ℝ → ℝ}
    (hb₁ : ∀ s ∈ J₁, b s = β₁ s • Pi.single j₁ 1) (hβ₁ : ∀ s ∈ J₁, 0 < β₁ s)
    (hb₂ : ∀ s ∈ J₂, b s = β₂ s • Pi.single j₂ 1) (hβ₂ : ∀ s ∈ J₂, 0 < β₂ s) :
    False := by
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun s ↦ (hθ_deriv s).continuousAt
  have hconst₁ := (const_angle_on_interval_of_single hθ_deriv horth_eq hJ₁_open hJ₁_conn
    hb₁ hβ₁ hj₁_02).2
  have hconst₂ := (const_angle_on_interval_of_single hθ_deriv horth_eq hJ₂_open hJ₂_conn
    hb₂ hβ₂ hj₂_02).2
  have hθ₁_eq : θ s₁ = θ p := by
    have hcl : p ∈ closure {s | θ s = θ s₁} :=
      closure_mono (fun s hs ↦ hconst₁ s hs s₁ hs₁) hp₁
    rw [(isClosed_eq hθ_cont continuous_const).closure_eq] at hcl
    exact hcl.symm
  have hθ₂_eq : θ s₂ = θ p := by
    have hcl : p ∈ closure {s | θ s = θ s₂} :=
      closure_mono (fun s hs ↦ hconst₂ s hs s₂ hs₂) hp₂
    rw [(isClosed_eq hθ_cont continuous_const).closure_eq] at hcl
    exact hcl.symm
  have heq₁ : -Real.sin (θ p) * Gbar₀ 0 j₁ + Real.cos (θ p) * Gbar₀ 2 j₁ = 0 := by
    have h0 := horth_eq s₁
    rw [hb₁ s₁ hs₁, mulVec_smul_single_apply, mulVec_smul_single_apply, hθ₁_eq] at h0
    exact (mul_eq_zero.mp (by linarith)).resolve_left (hβ₁ s₁ hs₁).ne'
  have heq₂ : -Real.sin (θ p) * Gbar₀ 0 j₂ + Real.cos (θ p) * Gbar₀ 2 j₂ = 0 := by
    have h0 := horth_eq s₂
    rw [hb₂ s₂ hs₂, mulVec_smul_single_apply, mulVec_smul_single_apply, hθ₂_eq] at h0
    exact (mul_eq_zero.mp (by linarith)).resolve_left (hβ₂ s₂ hs₂).ne'
  have hn₁ := orth3_col_norm_sq hGbar₀ j₁
  rw [hj₁_1] at hn₁
  have hn₂ := orth3_col_norm_sq hGbar₀ j₂
  rw [hj₂_1] at hn₂
  have hin := orth3_col_inner hGbar₀ hj_ne
  rw [hj₁_1, hj₂_1] at hin
  have htrig := Real.sin_sq_add_cos_sq (θ p)
  have hsq₁ : (Real.cos (θ p) * Gbar₀ 0 j₁ + Real.sin (θ p) * Gbar₀ 2 j₁) ^ 2 = 1 := by
    linear_combination (Gbar₀ 0 j₁ ^ 2 + Gbar₀ 2 j₁ ^ 2) * htrig + hn₁ -
      (-Real.sin (θ p) * Gbar₀ 0 j₁ + Real.cos (θ p) * Gbar₀ 2 j₁) * heq₁
  have hsq₂ : (Real.cos (θ p) * Gbar₀ 0 j₂ + Real.sin (θ p) * Gbar₀ 2 j₂) ^ 2 = 1 := by
    linear_combination (Gbar₀ 0 j₂ ^ 2 + Gbar₀ 2 j₂ ^ 2) * htrig + hn₂ -
      (-Real.sin (θ p) * Gbar₀ 0 j₂ + Real.cos (θ p) * Gbar₀ 2 j₂) * heq₂
  have hprod :
      (Real.cos (θ p) * Gbar₀ 0 j₁ + Real.sin (θ p) * Gbar₀ 2 j₁) *
        (Real.cos (θ p) * Gbar₀ 0 j₂ + Real.sin (θ p) * Gbar₀ 2 j₂) = 0 := by
    linear_combination (Gbar₀ 0 j₁ * Gbar₀ 0 j₂ + Gbar₀ 2 j₁ * Gbar₀ 2 j₂) * htrig + hin -
      (-Real.sin (θ p) * Gbar₀ 0 j₁ + Real.cos (θ p) * Gbar₀ 2 j₁) * heq₂
  have hsq_prod :
      ((Real.cos (θ p) * Gbar₀ 0 j₁ + Real.sin (θ p) * Gbar₀ 2 j₁) *
        (Real.cos (θ p) * Gbar₀ 0 j₂ + Real.sin (θ p) * Gbar₀ 2 j₂)) ^ 2 = 1 := by
    calc _ = (Real.cos (θ p) * Gbar₀ 0 j₁ + Real.sin (θ p) * Gbar₀ 2 j₁) ^ 2 *
            (Real.cos (θ p) * Gbar₀ 0 j₂ + Real.sin (θ p) * Gbar₀ 2 j₂) ^ 2 := by ring
      _ = 1 * 1 := by rw [hsq₁, hsq₂]
      _ = 1 := one_mul 1
  rw [hprod] at hsq_prod
  norm_num at hsq_prod

/-- No curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ admitting a global Bishop frame with curvature
`noTypeCCurvature` admits a global generalized Bishop frame of type C. -/
theorem not_admitsTypeCFrame_of_noTypeCCurvature
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {B : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    (hB : IsBishopFrame γ B noTypeCCurvature) :
    ¬ AdmitsTypeCFrame γ := by
  intro hTypeC
  obtain ⟨C, c₁, c₂, c₃, hC_on⟩ :=
    admitsTypeCFrameOn_iff_exists_isStdTypeCFrameOn.mp (admitsTypeCFrame_iff.mp hTypeC)
  have hC : IsStdTypeCFrame γ C c₁ c₂ c₃ := hC_on
  obtain ⟨Gbar₀, θ, hGbar₀, hθ0, hθ_deriv, _, horth_eq⟩ := bishop_to_stdTypeC_gauge hB hC
  by_cases hcol0 : Gbar₀ 0 0 = 0 ∧ Gbar₀ 2 0 = 0
  · obtain ⟨hj₁_1, hj₁_02⟩ :=
      orth3_col_zero_two_implies hGbar₀ hcol0.1 hcol0.2 (by decide : (1 : Fin 3) ≠ 0)
    obtain ⟨hj₂_1, hj₂_02⟩ :=
      orth3_col_zero_two_implies hGbar₀ hcol0.1 hcol0.2 (by decide : (2 : Fin 3) ≠ 0)
    exact two_interval_orth_contradiction hGbar₀ hθ_deriv horth_eq
      (by decide : (1 : Fin 3) ≠ 2) hj₁_1 hj₂_1 hj₁_02 hj₂_02
      isOpen_Ioo isPreconnected_Ioo isOpen_Ioo isPreconnected_Ioo
      (p := 1) (s₁ := 1 / 2) (s₂ := 3 / 2)
      (by rw [closure_Ioo (by norm_num)]; simp)
      (by rw [closure_Ioo (by norm_num)]; simp)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (fun _ hs ↦ noTypeCCurvature_of_mem_Ioo_zero_one hs) (fun _ _ ↦ Real.exp_pos _)
      (fun _ hs ↦ noTypeCCurvature_of_mem_Ioo_one_two hs) (fun _ _ ↦ Real.exp_pos _)
  by_cases hcol1 : Gbar₀ 0 1 = 0 ∧ Gbar₀ 2 1 = 0
  · obtain ⟨hj₁_1, hj₁_02⟩ :=
      orth3_col_zero_two_implies hGbar₀ hcol1.1 hcol1.2 (by decide : (2 : Fin 3) ≠ 1)
    obtain ⟨hj₂_1, hj₂_02⟩ :=
      orth3_col_zero_two_implies hGbar₀ hcol1.1 hcol1.2 (by decide : (0 : Fin 3) ≠ 1)
    exact two_interval_orth_contradiction hGbar₀ hθ_deriv horth_eq
      (by decide : (2 : Fin 3) ≠ 0) hj₁_1 hj₂_1 hj₁_02 hj₂_02
      isOpen_Ioo isPreconnected_Ioo isOpen_Ioi isPreconnected_Ioi
      (p := 2) (s₁ := 3 / 2) (s₂ := 3)
      (by rw [closure_Ioo (by norm_num)]; simp)
      (by rw [closure_Ioi]; simp)
      ⟨by norm_num, by norm_num⟩ (by norm_num)
      (fun _ hs ↦ noTypeCCurvature_of_mem_Ioo_one_two hs) (fun _ _ ↦ Real.exp_pos _)
      (fun _ hs ↦ noTypeCCurvature_of_two_lt hs) (fun _ _ ↦ Real.exp_pos _)
  by_cases hcol2 : Gbar₀ 0 2 = 0 ∧ Gbar₀ 2 2 = 0
  · obtain ⟨hj₁_1, hj₁_02⟩ :=
      orth3_col_zero_two_implies hGbar₀ hcol2.1 hcol2.2 (by decide : (0 : Fin 3) ≠ 2)
    obtain ⟨hj₂_1, hj₂_02⟩ :=
      orth3_col_zero_two_implies hGbar₀ hcol2.1 hcol2.2 (by decide : (1 : Fin 3) ≠ 2)
    exact two_interval_orth_contradiction hGbar₀ hθ_deriv horth_eq
      (by decide : (0 : Fin 3) ≠ 1) hj₁_1 hj₂_1 hj₁_02 hj₂_02
      isOpen_Iio isPreconnected_Iio isOpen_Ioo isPreconnected_Ioo
      (p := 0) (s₁ := -1) (s₂ := 1 / 2)
      (by rw [closure_Iio]; simp)
      (by rw [closure_Ioo (by norm_num)]; simp)
      (by norm_num) ⟨by norm_num, by norm_num⟩
      (fun _ hs ↦ noTypeCCurvature_of_lt_zero hs) (fun _ _ ↦ Real.exp_pos _)
      (fun _ hs ↦ noTypeCCurvature_of_mem_Ioo_zero_one hs) (fun _ _ ↦ Real.exp_pos _)
  have hk0_ne : Gbar₀ 0 0 ≠ 0 ∨ Gbar₀ 2 0 ≠ 0 := not_and_or.mp hcol0
  have hk1_ne : Gbar₀ 0 1 ≠ 0 ∨ Gbar₀ 2 1 ≠ 0 := not_and_or.mp hcol1
  have hk2_ne : Gbar₀ 0 2 ≠ 0 ∨ Gbar₀ 2 2 ≠ 0 := not_and_or.mp hcol2
  have hc₃_Iio : ∀ s < (0 : ℝ), c₃ s = 0 :=
    (const_angle_on_interval_of_single hθ_deriv horth_eq isOpen_Iio isPreconnected_Iio
      (fun _ hs ↦ noTypeCCurvature_of_lt_zero hs) (fun _ _ ↦ Real.exp_pos _) hk0_ne).1
  have hc₃_01 : ∀ s ∈ Ioo (0 : ℝ) 1, c₃ s = 0 :=
    (const_angle_on_interval_of_single hθ_deriv horth_eq isOpen_Ioo isPreconnected_Ioo
      (fun _ hs ↦ noTypeCCurvature_of_mem_Ioo_zero_one hs) (fun _ _ ↦ Real.exp_pos _) hk1_ne).1
  have hc₃_12 : ∀ s ∈ Ioo (1 : ℝ) 2, c₃ s = 0 :=
    (const_angle_on_interval_of_single hθ_deriv horth_eq isOpen_Ioo isPreconnected_Ioo
      (fun _ hs ↦ noTypeCCurvature_of_mem_Ioo_one_two hs) (fun _ _ ↦ Real.exp_pos _) hk2_ne).1
  have hc₃_Ioi : ∀ s > (2 : ℝ), c₃ s = 0 :=
    (const_angle_on_interval_of_single hθ_deriv horth_eq isOpen_Ioi isPreconnected_Ioi
      (fun _ hs ↦ noTypeCCurvature_of_two_lt hs) (fun _ _ ↦ Real.exp_pos _) hk0_ne).1
  have hc₃_cont : Continuous c₃ := (contDiffOn_univ.mp hC.2.2.2.1).continuous
  have hcl_eq : closure {r | c₃ r = 0} = {r | c₃ r = 0} :=
    (isClosed_eq hc₃_cont continuous_const).closure_eq
  have hc₃_zero : ∀ s, c₃ s = 0 := by
    intro s
    rcases lt_trichotomy s 0 with hs0 | rfl | hs0
    · exact hc₃_Iio s hs0
    · have hcl : (0 : ℝ) ∈ closure {r | c₃ r = 0} :=
        closure_mono (s := Iio (0 : ℝ)) (fun r hr ↦ hc₃_Iio r hr) (by rw [closure_Iio]; simp)
      rwa [hcl_eq] at hcl
    rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · exact hc₃_01 s ⟨hs0, hs1⟩
    · have hcl : (1 : ℝ) ∈ closure {r | c₃ r = 0} :=
        closure_mono (s := Ioo (0 : ℝ) 1) (fun r hr ↦ hc₃_01 r hr)
          (by rw [closure_Ioo (by norm_num)]; simp)
      rwa [hcl_eq] at hcl
    rcases lt_trichotomy s 2 with hs2 | rfl | hs2
    · exact hc₃_12 s ⟨hs1, hs2⟩
    · have hcl : (2 : ℝ) ∈ closure {r | c₃ r = 0} :=
        closure_mono (s := Ioo (1 : ℝ) 2) (fun r hr ↦ hc₃_12 r hr)
          (by rw [closure_Ioo (by norm_num)]; simp)
      rwa [hcl_eq] at hcl
    · exact hc₃_Ioi s hs2
  have hθ_zero : ∀ s, θ s = 0 := fun s ↦
    (is_const_of_deriv_eq_zero (fun r ↦ (hθ_deriv r).differentiableAt)
      (fun r ↦ by rw [(hθ_deriv r).deriv, hc₃_zero r]) s 0).trans hθ0
  have hrow2_zero : ∀ k : Fin 3, Gbar₀ 2 k = 0 := by
    intro k
    fin_cases k
    · have h0 := horth_eq (-1)
      rw [noTypeCCurvature_of_lt_zero (by norm_num), mulVec_smul_single_apply,
        mulVec_smul_single_apply, hθ_zero (-1), Real.sin_zero, Real.cos_zero] at h0
      have hfac : Real.exp (-1 : ℝ)⁻¹ * Gbar₀ 2 0 = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (Real.exp_pos _).ne'
    · have h0 := horth_eq (1 / 2)
      rw [noTypeCCurvature_of_mem_Ioo_zero_one ⟨by norm_num, by norm_num⟩,
        mulVec_smul_single_apply, mulVec_smul_single_apply, hθ_zero (1 / 2),
        Real.sin_zero, Real.cos_zero] at h0
      have hfac : Real.exp (-((1 / 2 : ℝ) * (1 - 1 / 2))⁻¹) * Gbar₀ 2 1 = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (Real.exp_pos _).ne'
    · have h0 := horth_eq (3 / 2)
      rw [noTypeCCurvature_of_mem_Ioo_one_two ⟨by norm_num, by norm_num⟩,
        mulVec_smul_single_apply, mulVec_smul_single_apply, hθ_zero (3 / 2),
        Real.sin_zero, Real.cos_zero] at h0
      have hfac : Real.exp (-((3 / 2 - 1 : ℝ) * (2 - 3 / 2))⁻¹) * Gbar₀ 2 2 = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (Real.exp_pos _).ne'
  have hr2 := orth3_row2_norm_sq hGbar₀
  rw [hrow2_zero 0, hrow2_zero 1, hrow2_zero 2] at hr2
  norm_num at hr2

/-- There exists a unit-speed curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ that admits no global
generalized Bishop frame of type C. -/
theorem exists_arcLengthCurve_not_admitsTypeC :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 4), IsArcLengthCurve γ ∧ ¬ AdmitsTypeCFrame γ := by
  obtain ⟨γ, B, hγ_arc, hB⟩ := exists_regularCurve_with_noTypeCCurvature
  exact ⟨γ, hγ_arc, not_admitsTypeCFrame_of_noTypeCCurvature hB⟩

/-- There exists a regular curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ that admits no global
generalized Bishop frame of type C. -/
theorem exists_regularCurve_not_admitsTypeC :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 4), IsRegularCurve γ ∧ ¬ AdmitsTypeCFrame γ := by
  obtain ⟨γ, hγ_arc, hnoC⟩ := exists_arcLengthCurve_not_admitsTypeC
  exact ⟨γ, hγ_arc.isRegularCurveOn, hnoC⟩

end NonExistenceTypeC

/-! ### Truncated curvature admitting a Type C generalized Bishop frame -/

section AdmissibleTypeCExample

/-- The smooth curvature vector $b = (b_1, b_2, b_3) : \mathbb{R} \to \mathbb{R}^3$ obtained by
restricting $b_1$ to $(-\infty, 0)$, $b_2$ to $(0, 1)$, and $b_3$ to $(1, 2)$. -/
noncomputable def admissibleTypeCCurvature (s : ℝ) : Fin 3 → ℝ :=
  ![expNegInvGlue (-s),
    expNegInvGlue (s * (1 - s)),
    expNegInvGlue ((s - 1) * (2 - s))]

lemma admissibleTypeCCurvature_def (s : ℝ) :
    admissibleTypeCCurvature s =
      ![expNegInvGlue (-s),
        expNegInvGlue (s * (1 - s)),
        expNegInvGlue ((s - 1) * (2 - s))] := by
  rfl

@[simp] lemma admissibleTypeCCurvature_apply_zero (s : ℝ) :
    admissibleTypeCCurvature s 0 = expNegInvGlue (-s) := by
  simp [admissibleTypeCCurvature_def]

@[simp] lemma admissibleTypeCCurvature_apply_one (s : ℝ) :
    admissibleTypeCCurvature s 1 = expNegInvGlue (s * (1 - s)) := by
  simp [admissibleTypeCCurvature_def]

@[simp] lemma admissibleTypeCCurvature_apply_two (s : ℝ) :
    admissibleTypeCCurvature s 2 = expNegInvGlue ((s - 1) * (2 - s)) := by
  simp [admissibleTypeCCurvature_def]

/-- The curvature vector `admissibleTypeCCurvature` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_admissibleTypeCCurvature : ContDiff ℝ ∞ admissibleTypeCCurvature := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact expNegInvGlue.contDiff.comp contDiff_neg
  · exact expNegInvGlue.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))
  · exact expNegInvGlue.contDiff.comp
      ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id))

/-- There exists a unit-speed curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ admitting a global Bishop
frame with curvature `admissibleTypeCCurvature`. -/
theorem exists_regularCurve_with_admissibleTypeCCurvature :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (B : ℝ → Matrix (Fin 4) (Fin 4) ℝ),
      IsArcLengthCurve γ ∧ IsBishopFrame γ B admissibleTypeCCurvature :=
  exists_arcLengthCurve_with_bishopCurvature contDiff_admissibleTypeCCurvature

/-- Any curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ admitting a global Bishop frame with
curvature `admissibleTypeCCurvature` admits a global generalized Bishop frame of type C. -/
theorem admitsTypeCFrame_of_admissibleTypeCCurvature
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {B : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    (hB : IsBishopFrame γ B admissibleTypeCCurvature) :
    AdmitsTypeCFrame γ := by
  let θ : ℝ → ℝ := fun s ↦ (Real.pi / 2) * Real.smoothTransition s
  have hθ_smooth : ContDiff ℝ ∞ θ := contDiff_const.mul Real.smoothTransition.contDiff
  have hθ_deriv : ∀ s, HasDerivAt θ (deriv θ s) s := fun s ↦
    ((hθ_smooth.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt
  have horth_eq : ∀ s,
      -Real.sin (θ s) * admissibleTypeCCurvature s 0 +
        Real.cos (θ s) * admissibleTypeCCurvature s 2 = 0 := by
    intro s
    rcases le_or_gt s 0 with hs0 | hs0
    · have hθ0 : θ s = 0 := by simp [θ, Real.smoothTransition.zero_of_nonpos hs0]
      have hb2 : admissibleTypeCCurvature s 2 = 0 := by
        rw [admissibleTypeCCurvature_apply_two]
        exact expNegInvGlue.zero_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      simp [hθ0, hb2]
    · rcases lt_or_ge s 1 with hs1 | hs1
      · have hb0 : admissibleTypeCCurvature s 0 = 0 := by
          rw [admissibleTypeCCurvature_apply_zero]
          exact expNegInvGlue.zero_of_nonpos (by linarith)
        have hb2 : admissibleTypeCCurvature s 2 = 0 := by
          rw [admissibleTypeCCurvature_apply_two]
          exact expNegInvGlue.zero_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        simp [hb0, hb2]
      · have hθ1 : θ s = Real.pi / 2 := by simp [θ, Real.smoothTransition.one_of_one_le hs1]
        have hb0 : admissibleTypeCCurvature s 0 = 0 := by
          rw [admissibleTypeCCurvature_apply_zero]
          exact expNegInvGlue.zero_of_nonpos (by linarith)
        simp [hθ1, hb0]
  let Gbar : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ rotY3 (θ s)
  let G : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ liftNormalMatrix (Gbar s)
  let C : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ G s * B s
  let c₁ : ℝ → ℝ := fun s ↦
    Real.cos (θ s) * admissibleTypeCCurvature s 0 +
      Real.sin (θ s) * admissibleTypeCCurvature s 2
  let c₂ : ℝ → ℝ := fun s ↦ admissibleTypeCCurvature s 1
  let c₃ : ℝ → ℝ := fun s ↦ deriv θ s
  have hB_on : IsCurveFrameOn γ B univ := hB.1
  have hC_curve : IsCurveFrame γ C := by
    rw [isCurveFrame_def]
    exact isCurveFrameOn_liftNormalMatrix_mul hB_on (contDiff_rotY3 hθ_smooth).contDiffOn
      fun s _ ↦ rotY3_mem_orthogonalGroup (θ s)
  have hGbar_vec : ∀ s, Gbar s *ᵥ admissibleTypeCCurvature s = ![c₁ s, c₂ s, 0] := fun s ↦ by
    ext i; fin_cases i
    · simpa [Gbar, c₁] using rotY3_mulVec_zero (θ s) (admissibleTypeCCurvature s)
    · simpa [Gbar, c₂] using rotY3_mulVec_one (θ s) (admissibleTypeCCurvature s)
    · simpa [Gbar] using (rotY3_mulVec_two (θ s) (admissibleTypeCCurvature s)).trans (horth_eq s)
  have hG_deriv : ∀ s ∈ (univ : Set ℝ),
      HasDerivAt G
        (typeCMatrix (c₁ s) (c₂ s) (c₃ s) * G s -
          G s * bishopMatrix (admissibleTypeCCurvature s)) s := by
    intro s _
    refine hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦ ?_
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [gauge_block_zero_zero]
      simpa [G] using hasDerivAt_const s (1 : ℝ)
    · rw [gauge_block_zero_succ (rotY3_mem_orthogonalGroup (θ s)) (hGbar_vec s) j']
      simpa [G] using hasDerivAt_const s (0 : ℝ)
    · rw [gauge_block_succ_zero, hGbar_vec s, sub_self]
      simpa [G] using hasDerivAt_const s (0 : ℝ)
    · rw [gauge_block_succ_succ]
      simpa [G, Gbar] using
        hasDerivAt_matrix_iff_entrywise.mp (hasDerivAt_rotY3 (hθ_deriv s)) i' j'
  obtain ⟨_, hC_deriv⟩ := hasDerivAt_mul_of_frameTransform
    hB.1.2.1 hB.2.2.2
    (fun s _ ↦ liftNormalMatrix_mem_orthogonalGroup_iff.mpr (rotY3_mem_orthogonalGroup (θ s)))
    hG_deriv
  have hc₁_smooth : ContDiff ℝ ∞ c₁ :=
    ((Real.contDiff_cos.comp hθ_smooth).mul
        (contDiff_pi.mp contDiff_admissibleTypeCCurvature 0)).add
      ((Real.contDiff_sin.comp hθ_smooth).mul
        (contDiff_pi.mp contDiff_admissibleTypeCCurvature 2))
  have hc₂_smooth : ContDiff ℝ ∞ c₂ := contDiff_pi.mp contDiff_admissibleTypeCCurvature 1
  have hc₃_smooth : ContDiff ℝ ∞ c₃ := (contDiff_infty_iff_deriv.mp hθ_smooth).2
  have hX_smooth : ContDiffOn ℝ ∞ (fun s ↦ typeCMatrix (c₁ s) (c₂ s) (c₃ s)) univ := by
    refine (contDiffOn_ofMatrix4 fun i j ↦ ?_).congr
      fun s _ ↦ typeCMatrix_def (c₁ s) (c₂ s) (c₃ s)
    fin_cases i <;> fin_cases j <;>
      simp [contDiffOn_const, hc₁_smooth.contDiffOn, hc₂_smooth.contDiffOn,
        hc₃_smooth.contDiffOn, hc₁_smooth.neg.contDiffOn, hc₂_smooth.neg.contDiffOn,
        hc₃_smooth.neg.contDiffOn]
  rw [admitsTypeCFrame_iff, admitsTypeCFrameOn_iff_exists_isStdTypeCFrameOn]
  exact ⟨C, c₁, c₂, c₃, hC_curve, hc₁_smooth.contDiffOn, hc₂_smooth.contDiffOn,
    hc₃_smooth.contDiffOn, hX_smooth, hC_deriv⟩

/-- There exists a regular curve $\gamma : \mathbb{R} \to \mathbb{R}^4$ admitting both a global
Bishop frame and a global generalized Bishop frame of type C. -/
theorem exists_regularCurve_admitsTypeB_and_TypeC :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 4),
      IsRegularCurve γ ∧ AdmitsTypeBFrame γ ∧ AdmitsTypeCFrame γ := by
  obtain ⟨γ, B, hγ_arc, hB⟩ := exists_regularCurve_with_admissibleTypeCCurvature
  exact ⟨γ, hγ_arc.isRegularCurveOn,
    admitsTypeBFrame_iff.mpr (admitsTypeBFrameOn_iff_admitsBishopFrameOn.mpr ⟨B, _, hB⟩),
    admitsTypeCFrame_of_admissibleTypeCCurvature hB⟩

end AdmissibleTypeCExample

end Papers.arxiv_2201_03022
