module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import Papers.arxiv_2201_10397.Discrete1D1V

/-!
# Discrete 1D1V Orthogonal Basis, Projections, and Conservative Decomposition

$w$-orthonormal polynomial basis (`V₁`, `V₂`, `V₃`), weighted orthogonal projections (`P₁`, `P₂`,
`P₃`), and the conservative discrete decomposition (`prop: f_decomp_d`) for the 1D1V
Vlasov–Poisson low-rank method (`algorithm.tex`).

## Main declarations

- **Orthogonal basis & projections**: `discV1`, `discV2`, `discOrthoConst`, `discV3`,
  `discRescale`, `discBasisVec`, `discOrthoBasisMat`, `isQOrthonormal_discOrthoBasisMat`,
  `discProjP1`, `discProjP2`, `discProjP3`, `discProjP3_eq_qOrthProj_mulVec`,
  `discWeightedInner_discProjP1_eq`, `discWeightedInner_discProjP2_eq`,
  `discWeightedInner_discProjP3_eq`.
- **Conservative decomposition**: `discLiftProj`, `discF1`, `discF2`, `discMacroM1`, `discMacroM2`,
  `discMacroM3`, `discF1_eq_lowRankMat`, `prop_f_decomp_d`.

## Source correspondence

- `algorithm.tex`:
  - `\label{eq: rescale}`, `\label{eq: proj}`, `\label{rem:35}`: `discRescale`, `discV1`,
    `discV2`, `discOrthoConst`, `discV3`, `discOrthoBasisMat`, `isQOrthonormal_discOrthoBasisMat`,
    `discProjP1`, `discProjP2`, `discProjP3`, `discProjP3_eq_qOrthProj_mulVec`,
    `discWeightedInner_discProjP1_eq`, `discWeightedInner_discProjP2_eq`,
    `discWeightedInner_discProjP3_eq`.
  - `\label{prop: f_decomp_d}`, `\label{eq: f_decom_d}`, `\label{eq:f1}`, `\label{eq: mM}`:
    `discLiftProj`, `discF1`, `discF2`, `discMacroM1`, `discMacroM2`, `discMacroM3`,
    `discF1_eq_lowRankMat`, `prop_f_decomp_d`.

## Source Notes

- Builds on the pointwise weight convention and explicit symmetry/positivity hypotheses recorded
  in `Discrete1D1V` (`Source Note 3` and `Source Note 4`).
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open scoped Matrix

/-! ### 1. Orthogonal Basis $\{V_1, V_2, V_3\}$, Projections $P_1, P_2, P_3$, and Decomposition -/

section BasisAndProj

private lemma smul_diagonal_eq {ιv : Type*} [DecidableEq ιv] (hv : ℝ) (w : ιv → ℝ) :
    hv • Matrix.diagonal w = Matrix.diagonal (fun j ↦ hv * w j) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma posSemidef_smul_diagonal {ιv : Type*} [DecidableEq ιv] {hv : ℝ} {w : ιv → ℝ}
    (hhv : 0 ≤ hv) (hw : ∀ j, 0 ≤ w j) : (hv • Matrix.diagonal w).PosSemidef := by
  rw [smul_diagonal_eq]; exact Matrix.PosSemidef.diagonal fun j ↦ mul_nonneg hhv (hw j)

private lemma isSymm_smul_diagonal {ιv : Type*} [DecidableEq ιv] (hv : ℝ) (w : ιv → ℝ) :
    (hv • Matrix.diagonal w).IsSymm := by
  rw [smul_diagonal_eq]; exact Matrix.isSymm_diagonal _

variable {ιx ιv : Type*}

/-- Constant basis vector $V_1 = \mathbf{1}_v$. -/
def discV1 : ιv → ℝ := 1
theorem discV1_def : (discV1 : ιv → ℝ) = 1 := rfl
@[simp, grind =] theorem discV1_apply (j : ιv) : (discV1 : ιv → ℝ) j = 1 := rfl

/-- Linear velocity basis vector $V_2 = v$. -/
def discV2 (v : ιv → ℝ) : ιv → ℝ := v
theorem discV2_def (v : ιv → ℝ) : discV2 v = v := rfl
@[simp, grind =] theorem discV2_apply (v : ιv → ℝ) (j : ιv) : discV2 v j = v j := rfl

/-- Rescaled distribution $\tilde{f}_{i,j} = f_{i,j} / w_j$. -/
noncomputable def discRescale (w : ιv → ℝ) (f : Matrix ιx ιv ℝ) : Matrix ιx ιv ℝ :=
  Matrix.of fun i j ↦ f i j / w j
theorem discRescale_def (w : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discRescale w f = Matrix.of fun i j ↦ f i j / w j := rfl
@[simp, grind =] theorem discRescale_apply (w : ιv → ℝ) (f : Matrix ιx ιv ℝ) (i : ιx) (j : ιv) :
    discRescale w f i j = f i j / w j := rfl

/-- Row-wise weighted lifting $w \star P(w^{-1} \star f)$ of a velocity projection `P`. -/
noncomputable def discLiftProj (P : (ιv → ℝ) → (ιv → ℝ)) (w : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    Matrix ιx ιv ℝ :=
  Matrix.of fun i j ↦ w j * P (discRescale w f i) j
theorem discLiftProj_def (P : (ιv → ℝ) → (ιv → ℝ)) (w : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discLiftProj P w f = Matrix.of fun i j ↦ w j * P (discRescale w f i) j := rfl
@[simp, grind =] theorem discLiftProj_apply (P : (ιv → ℝ) → (ιv → ℝ)) (w : ιv → ℝ)
    (f : Matrix ιx ιv ℝ) (i : ιx) (j : ιv) :
    discLiftProj P w f i j = w j * P (discRescale w f i) j := rfl

section NonemptyWitness

variable [Fintype ιv]

/-- Strict positivity of $\sum_j w_j v_j^2$ forces `Nonempty ιv`. -/
theorem nonempty_of_sum_mul_sq_pos {w v : ιv → ℝ} (hsum : 0 < ∑ j : ιv, w j * (v j) ^ 2) :
    Nonempty ιv := by
  by_contra hne
  have hempty : IsEmpty ιv := not_nonempty_iff.mp hne
  simp at hsum

end NonemptyWitness

variable [Fintype ιv] [DecidableEq ιv]

/-- Orthogonalization constant $c = \langle 1, v^2 \rangle_{\mathbf{w}} / \|1\|_{\mathbf{w}}^2$. -/
noncomputable def discOrthoConst (hv : ℝ) (w v : ιv → ℝ) : ℝ :=
  discWeightedInner hv w 1 (v ^ 2) / discWeightedInner hv w 1 1
theorem discOrthoConst_def (hv : ℝ) (w v : ιv → ℝ) :
    discOrthoConst hv w v = discWeightedInner hv w 1 (v ^ 2) / discWeightedInner hv w 1 1 := rfl

/-- Quadratic orthogonal basis vector $V_3 = v^2 - c \mathbf{1}_v$. -/
noncomputable def discV3 (hv : ℝ) (w v : ιv → ℝ) : ιv → ℝ :=
  fun j ↦ (v j) ^ 2 - discOrthoConst hv w v
theorem discV3_def (hv : ℝ) (w v : ιv → ℝ) :
    discV3 hv w v = fun j ↦ (v j) ^ 2 - discOrthoConst hv w v := rfl
@[simp, grind =] theorem discV3_apply (hv : ℝ) (w v : ιv → ℝ) (j : ιv) :
    discV3 hv w v j = (v j) ^ 2 - discOrthoConst hv w v := rfl
theorem discV3_eq_sub_smul (hv : ℝ) (w v : ιv → ℝ) :
    discV3 hv w v = v ^ 2 - discOrthoConst hv w v • (1 : ιv → ℝ) := by
  ext j; simp [discV3_apply]

/-- Indexed basis family `![V₁, V₂, V₃]`. -/
noncomputable def discBasisVec (hv : ℝ) (w v : ιv → ℝ) : Fin 3 → (ιv → ℝ) :=
  ![discV1, discV2 v, discV3 hv w v]
theorem discBasisVec_def (hv : ℝ) (w v : ιv → ℝ) :
    discBasisVec hv w v = ![discV1, discV2 v, discV3 hv w v] := rfl

/-- Normalized $w$-orthogonal basis matrix $V \in \mathbb{R}^{N_v \times 3}$ whose $k$-th column
is $V_k / \|V_k\|_{\mathbf{w}}$. -/
noncomputable def discOrthoBasisMat (hv : ℝ) (w v : ιv → ℝ) : Matrix ιv (Fin 3) ℝ :=
  Matrix.of fun j k ↦ discBasisVec hv w v k j / discWeightedNorm hv w (discBasisVec hv w v k)
theorem discOrthoBasisMat_def (hv : ℝ) (w v : ιv → ℝ) :
    discOrthoBasisMat hv w v = Matrix.of fun j k ↦
      discBasisVec hv w v k j / discWeightedNorm hv w (discBasisVec hv w v k) := rfl
@[simp, grind =] theorem discOrthoBasisMat_apply (hv : ℝ) (w v : ιv → ℝ) (j : ιv) (k : Fin 3) :
    discOrthoBasisMat hv w v j k =
      discBasisVec hv w v k j / discWeightedNorm hv w (discBasisVec hv w v k) := rfl

theorem discWeightedNormSq_discV1_pos {hv : ℝ} {w : ιv → ℝ} [Nonempty ιv]
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) : 0 < discWeightedNormSq hv w (discV1 : ιv → ℝ) := by
  refine discWeightedNormSq_pos hhv hw fun h0 ↦ ?_
  obtain ⟨j₀⟩ := ‹Nonempty ιv›; have hj := congr_fun h0 j₀; simp [discV1] at hj

theorem discWeightedNormSq_discV2_pos {hv : ℝ} {w v : ιv → ℝ} (hhv : 0 < hv)
    (hsum : 0 < ∑ j : ιv, w j * (v j) ^ 2) : 0 < discWeightedNormSq hv w (discV2 v) := by
  rw [discWeightedNormSq_def, discWeightedInner_eq_sum]
  exact mul_pos hhv (by simpa only [discV2_apply, ← sq, mul_comm (w _) (_ ^ 2)] using hsum)

theorem discWeightedInner_discV1_discV2 {hv : ℝ} {w v : ιv → ℝ}
    (h1v : discWeightedInner hv w 1 v = 0) :
    discWeightedInner hv w discV1 (discV2 v) = 0 := h1v

theorem discWeightedInner_discV1_discV3 {hv : ℝ} {w v : ιv → ℝ}
    (h11 : discWeightedInner hv w 1 1 ≠ 0) :
    discWeightedInner hv w discV1 (discV3 hv w v) = 0 := by
  rw [discV1_def, discV3_eq_sub_smul, discWeightedInner_sub_right, discWeightedInner_smul_right,
    discOrthoConst_def, div_mul_cancel₀ _ h11, sub_self]

theorem discWeightedInner_discV2_discV3 {hv : ℝ} {w v : ιv → ℝ}
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0) :
    discWeightedInner hv w (discV2 v) (discV3 hv w v) = 0 := by
  rw [discV2_def, discV3_eq_sub_smul, discWeightedInner_sub_right, discWeightedInner_smul_right,
    discWeightedInner_comm hv w v (v ^ 2), discWeightedInner_comm hv w v 1, hv2v, h1v,
    mul_zero, sub_zero]

private lemma discWeightedInner_discBasisVec_of_ne {hv : ℝ} {w v : ιv → ℝ}
    (h11 : discWeightedInner hv w 1 1 ≠ 0) (h1v : discWeightedInner hv w 1 v = 0)
    (hv2v : discWeightedInner hv w (v ^ 2) v = 0) {k l : Fin 3} (hkl : k ≠ l) :
    discWeightedInner hv w (discBasisVec hv w v k) (discBasisVec hv w v l) = 0 := by
  fin_cases k <;> fin_cases l <;>
    simp only [ne_eq, not_true_eq_false, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, not_false_eq_true] at hkl
  · exact discWeightedInner_discV1_discV2 h1v
  · exact discWeightedInner_discV1_discV3 h11
  · rw [discWeightedInner_comm]; exact discWeightedInner_discV1_discV2 h1v
  · exact discWeightedInner_discV2_discV3 h1v hv2v
  · rw [discWeightedInner_comm]; exact discWeightedInner_discV1_discV3 h11
  · rw [discWeightedInner_comm]; exact discWeightedInner_discV2_discV3 h1v hv2v

private lemma discWeightedNormSq_discBasisVec_pos {hv : ℝ} {w v : ιv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : ιv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v)) (k : Fin 3) :
    0 < discWeightedNormSq hv w (discBasisVec hv w v k) := by
  have : Nonempty ιv := nonempty_of_sum_mul_sq_pos hsum
  fin_cases k
  · exact discWeightedNormSq_discV1_pos hhv hw
  · exact discWeightedNormSq_discV2_pos hhv hsum
  · exact hv3

/-- **Weighted $Q$-orthonormality of the 3-vector basis matrix** `discOrthoBasisMat hv w v` with
respect to `Q = hv • Matrix.diagonal w` under the Source Note 4 symmetry and positivity
hypotheses. -/
theorem isQOrthonormal_discOrthoBasisMat {hv : ℝ} {w v : ιv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : ιv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0) :
    Matrix.IsQOrthonormal (hv • Matrix.diagonal w) (discOrthoBasisMat hv w v) := by
  have : Nonempty ιv := nonempty_of_sum_mul_sq_pos hsum
  have h11 : discWeightedInner hv w 1 1 ≠ 0 := (discWeightedNormSq_discV1_pos hhv hw).ne'
  rw [Matrix.isQOrthonormal_def]; ext k l
  have hmul : ((discOrthoBasisMat hv w v)ᵀ * (hv • Matrix.diagonal w) * discOrthoBasisMat hv w v) k
      l = discWeightedInner hv w (fun j ↦ discOrthoBasisMat hv w v j k)
        (fun j ↦ discOrthoBasisMat hv w v j l) := by
    rw [discWeightedInner_eq_qInner, Matrix.qInner_def, dotProduct, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  have hk : (fun j ↦ discOrthoBasisMat hv w v j k) =
      (discWeightedNorm hv w (discBasisVec hv w v k))⁻¹ • discBasisVec hv w v k := by
    ext j; simp [discOrthoBasisMat_apply, div_eq_inv_mul]
  have hl : (fun j ↦ discOrthoBasisMat hv w v j l) =
      (discWeightedNorm hv w (discBasisVec hv w v l))⁻¹ • discBasisVec hv w v l := by
    ext j; simp [discOrthoBasisMat_apply, div_eq_inv_mul]
  rw [hmul, hk, hl, discWeightedInner_smul_left, discWeightedInner_smul_right]
  by_cases hkl : k = l
  · subst hkl
    have hpos := discWeightedNormSq_discBasisVec_pos hhv hw hsum hv3 k
    have hsq := discWeightedNorm_sq hhv.le (fun j ↦ (hw j).le) (discBasisVec hv w v k)
    rw [Matrix.one_apply_eq, ← mul_assoc, ← mul_inv, ← sq, hsq, ← discWeightedNormSq_def,
      inv_mul_cancel₀ hpos.ne']
  · rw [Matrix.one_apply_ne hkl, discWeightedInner_discBasisVec_of_ne h11 h1v hv2v hkl,
      mul_zero, mul_zero]

/-- Symmetry-involution corollary: any weight-preserving sign-reversal equivalence `σ : ιv ≃ ιv`
together with the positivity hypotheses yields `Matrix.IsQOrthonormal` for
`discOrthoBasisMat hv w v`. -/
theorem isQOrthonormal_discOrthoBasisMat_of_equiv {σ : ιv ≃ ιv} {hv : ℝ} {w v : ιv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : ιv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (hw_sym : ∀ j, w (σ j) = w j) (hv_neg : ∀ j, v (σ j) = -v j) :
    Matrix.IsQOrthonormal (hv • Matrix.diagonal w) (discOrthoBasisMat hv w v) :=
  isQOrthonormal_discOrthoBasisMat hhv hw hsum hv3
    (discWeightedInner_one_right_eq_zero_of_equiv hv hw_sym hv_neg)
    (discWeightedInner_sq_right_eq_zero_of_equiv hv hw_sym hv_neg)

/-- Weighted orthogonal projection $P_1$ onto $\mathrm{span}\{\mathbf{1}_v\}$. -/
noncomputable def discProjP1 (hv : ℝ) (w x : ιv → ℝ) : ιv → ℝ :=
  (discWeightedInner hv w x discV1 / discWeightedInner hv w discV1 discV1) • discV1
theorem discProjP1_def (hv : ℝ) (w x : ιv → ℝ) :
    discProjP1 hv w x =
      (discWeightedInner hv w x discV1 / discWeightedInner hv w discV1 discV1) • discV1 := rfl
@[simp, grind =] theorem discProjP1_apply (hv : ℝ) (w x : ιv → ℝ) (j : ιv) :
    discProjP1 hv w x j = discWeightedInner hv w x discV1 / discWeightedInner hv w discV1 discV1 :=
  by simp [discProjP1_def]

/-- Weighted orthogonal projection $P_2$ onto $\mathrm{span}\{\mathbf{1}_v, v\}$. -/
noncomputable def discProjP2 (hv : ℝ) (w v x : ιv → ℝ) : ιv → ℝ :=
  discProjP1 hv w x +
    (discWeightedInner hv w x (discV2 v) / discWeightedInner hv w (discV2 v) (discV2 v)) •
      discV2 v
theorem discProjP2_def (hv : ℝ) (w v x : ιv → ℝ) :
    discProjP2 hv w v x = discProjP1 hv w x +
      (discWeightedInner hv w x (discV2 v) / discWeightedInner hv w (discV2 v) (discV2 v)) •
        discV2 v := rfl
@[simp, grind =] theorem discProjP2_apply (hv : ℝ) (w v x : ιv → ℝ) (j : ιv) :
    discProjP2 hv w v x j = discProjP1 hv w x j +
      (discWeightedInner hv w x (discV2 v) / discWeightedInner hv w (discV2 v) (discV2 v)) *
        discV2 v j := rfl

/-- Weighted orthogonal projection $P_3$ onto $\mathrm{span}\{\mathbf{1}_v, v, v^2\}$. -/
noncomputable def discProjP3 (hv : ℝ) (w v x : ιv → ℝ) : ιv → ℝ :=
  discProjP2 hv w v x +
    (discWeightedInner hv w x (discV3 hv w v) /
      discWeightedInner hv w (discV3 hv w v) (discV3 hv w v)) • discV3 hv w v
theorem discProjP3_def (hv : ℝ) (w v x : ιv → ℝ) :
    discProjP3 hv w v x = discProjP2 hv w v x +
      (discWeightedInner hv w x (discV3 hv w v) /
        discWeightedInner hv w (discV3 hv w v) (discV3 hv w v)) • discV3 hv w v := rfl
@[simp, grind =] theorem discProjP3_apply (hv : ℝ) (w v x : ιv → ℝ) (j : ιv) :
    discProjP3 hv w v x j = discProjP2 hv w v x j +
      (discWeightedInner hv w x (discV3 hv w v) /
        discWeightedInner hv w (discV3 hv w v) (discV3 hv w v)) * discV3 hv w v j := rfl

/-- Agreement between `discProjP3` and
`Matrix.qOrthProj (hv • Matrix.diagonal w) (discOrthoBasisMat hv w v) *ᵥ ·` whenever `0 ≤ hv`
and `∀ j, 0 ≤ w j`. -/
theorem discProjP3_eq_qOrthProj_mulVec {hv : ℝ} {w : ιv → ℝ} (hhv : 0 ≤ hv) (hw : ∀ j, 0 ≤ w j)
    (v x : ιv → ℝ) :
    discProjP3 hv w v x =
      Matrix.qOrthProj (hv • Matrix.diagonal w) (discOrthoBasisMat hv w v) *ᵥ x := by
  ext j
  rw [Matrix.qOrthProj_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hterm_step : ∀ y : ιv → ℝ,
      (discOrthoBasisMat hv w v *ᵥ ((discOrthoBasisMat hv w v)ᵀ *ᵥ y)) j =
        ∑ l : Fin 3, discOrthoBasisMat hv w v j l *
          ∑ i : ιv, discOrthoBasisMat hv w v i l * y i :=
    fun y ↦ by simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hterm : ((discOrthoBasisMat hv w v) *ᵥ ((discOrthoBasisMat hv w v)ᵀ *ᵥ
      ((hv • Matrix.diagonal w) *ᵥ x))) j =
      ∑ l : Fin 3, (discWeightedInner hv w x (discBasisVec hv w v l) /
        discWeightedInner hv w (discBasisVec hv w v l) (discBasisVec hv w v l)) *
        discBasisVec hv w v l j := by
    rw [hterm_step ((hv • Matrix.diagonal w) *ᵥ x)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsum : ∑ i : ιv, discOrthoBasisMat hv w v i l * ((hv • Matrix.diagonal w) *ᵥ x) i =
        discWeightedInner hv w x (discBasisVec hv w v l) /
          discWeightedNorm hv w (discBasisVec hv w v l) := by
      have h1 : ∑ i : ιv, discOrthoBasisMat hv w v i l * ((hv • Matrix.diagonal w) *ᵥ x) i =
          (discWeightedNorm hv w (discBasisVec hv w v l))⁻¹ *
            Matrix.qInner (hv • Matrix.diagonal w) (discBasisVec hv w v l) x := by
        rw [Matrix.qInner_def, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [discOrthoBasisMat_apply, div_eq_inv_mul]; ring
      rw [h1, Matrix.qInner_symm (isSymm_smul_diagonal hv w), ← discWeightedInner_eq_qInner,
        div_eq_inv_mul]
    have hsq : discWeightedNorm hv w (discBasisVec hv w v l) *
        discWeightedNorm hv w (discBasisVec hv w v l) =
        discWeightedInner hv w (discBasisVec hv w v l) (discBasisVec hv w v l) := by
      rw [← sq, discWeightedNorm_sq hhv hw, discWeightedNormSq_def]
    rw [hsum, discOrthoBasisMat_apply, div_mul_div_comm, hsq]; ring
  rw [hterm, Fin.sum_univ_three]
  simp [discProjP3_apply, discProjP2_apply, discProjP1_apply, discBasisVec_def]

theorem discProjP1_mem_span (hv : ℝ) (w x : ιv → ℝ) :
    discProjP1 hv w x ∈ Submodule.span ℝ {(1 : ιv → ℝ)} :=
  Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton (1 : ιv → ℝ)))

theorem discProjP2_mem_span (hv : ℝ) (w v x : ιv → ℝ) :
    discProjP2 hv w v x ∈ Submodule.span ℝ {(1 : ιv → ℝ), v} := by
  rw [discProjP2_def, discV2_def]
  exact Submodule.add_mem _ (Submodule.span_mono (by simp) (discProjP1_mem_span hv w x))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem discProjP3_mem_span (hv : ℝ) (w v x : ιv → ℝ) :
    discProjP3 hv w v x ∈ Submodule.span ℝ {(1 : ιv → ℝ), v, v ^ 2} := by
  rw [discProjP3_def]
  have hsub : ({(1 : ιv → ℝ), v} : Set (ιv → ℝ)) ⊆ {(1 : ιv → ℝ), v, v ^ 2} := fun y hy ↦ by
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact Set.mem_insert _ _
    · rw [Set.mem_singleton_iff.mp hy]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hp2 := Submodule.span_mono hsub (discProjP2_mem_span hv w v x)
  have hv3 : discV3 hv w v ∈ Submodule.span ℝ {(1 : ιv → ℝ), v, v ^ 2} := by
    rw [discV3_eq_sub_smul]
    exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact Submodule.add_mem _ hp2 (Submodule.smul_mem _ _ hv3)

/-- Variational characterization of $P_1$: $\langle P_1(x), g \rangle_{\mathbf{w}} =
\langle x, g \rangle_{\mathbf{w}}$ for every $g \in \mathrm{span}\{1\}$. -/
theorem discWeightedInner_discProjP1_eq {hv : ℝ} {w : ιv → ℝ}
    (h11 : discWeightedInner hv w 1 1 ≠ 0) (x : ιv → ℝ)
    {g : ιv → ℝ} (hg : g ∈ Submodule.span ℝ {(1 : ιv → ℝ)}) :
    discWeightedInner hv w (discProjP1 hv w x) g = discWeightedInner hv w x g := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
      rcases Set.mem_singleton_iff.mp hy with rfl
      rw [discProjP1_def, discWeightedInner_smul_left, discV1_def, div_mul_cancel₀ _ h11]
  | zero => simp
  | add y z _ _ hy hz => rw [discWeightedInner_add_right, discWeightedInner_add_right, hy, hz]
  | smul c y _ hy => rw [discWeightedInner_smul_right, discWeightedInner_smul_right, hy]

/-- Variational characterization of $P_2$: $\langle P_2(x), g \rangle_{\mathbf{w}} =
\langle x, g \rangle_{\mathbf{w}}$ for every $g \in \mathrm{span}\{1, v\}$. -/
theorem discWeightedInner_discProjP2_eq {hv : ℝ} {w v : ιv → ℝ}
    (h11 : discWeightedInner hv w 1 1 ≠ 0) (hv22 : discWeightedInner hv w v v ≠ 0)
    (h1v : discWeightedInner hv w 1 v = 0) (x : ιv → ℝ)
    {g : ιv → ℝ} (hg : g ∈ Submodule.span ℝ {(1 : ιv → ℝ), v}) :
    discWeightedInner hv w (discProjP2 hv w v x) g = discWeightedInner hv w x g := by
  have hp2_1 : discWeightedInner hv w (discProjP2 hv w v x) 1 = discWeightedInner hv w x 1 := by
    rw [discProjP2_def, discWeightedInner_add_left, discWeightedInner_smul_left,
      discWeightedInner_discProjP1_eq h11 x (Submodule.subset_span (Set.mem_singleton 1)),
      discV2_def, discWeightedInner_comm hv w v 1, h1v, mul_zero, add_zero]
  have hp2_v : discWeightedInner hv w (discProjP2 hv w v x) v = discWeightedInner hv w x v := by
    rw [discProjP2_def, discWeightedInner_add_left, discProjP1_def, discWeightedInner_smul_left,
      discV1_def, h1v, mul_zero, zero_add, discWeightedInner_smul_left, discV2_def,
      div_mul_cancel₀ _ hv22]
  induction hg using Submodule.span_induction with
  | mem y hy => rcases hy with rfl | rfl <;> [exact hp2_1; exact hp2_v]
  | zero => simp
  | add y z _ _ hy hz => rw [discWeightedInner_add_right, discWeightedInner_add_right, hy, hz]
  | smul c y _ hy => rw [discWeightedInner_smul_right, discWeightedInner_smul_right, hy]

/-- Variational characterization of $P_3$: $\langle P_3(x), g \rangle_{\mathbf{w}} =
\langle x, g \rangle_{\mathbf{w}}$ for every $g \in \mathrm{span}\{1, v, v^2\}$. -/
theorem discWeightedInner_discProjP3_eq {hv : ℝ} {w v : ιv → ℝ}
    (h11 : discWeightedInner hv w 1 1 ≠ 0) (hv22 : discWeightedInner hv w v v ≠ 0)
    (hv33 : discWeightedInner hv w (discV3 hv w v) (discV3 hv w v) ≠ 0)
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (x : ιv → ℝ) {g : ιv → ℝ} (hg : g ∈ Submodule.span ℝ {(1 : ιv → ℝ), v, v ^ 2}) :
    discWeightedInner hv w (discProjP3 hv w v x) g = discWeightedInner hv w x g := by
  have hp2_1 : discWeightedInner hv w (discProjP2 hv w v x) 1 = discWeightedInner hv w x 1 :=
    discWeightedInner_discProjP2_eq h11 hv22 h1v x (Submodule.subset_span (by simp))
  have hp2_v : discWeightedInner hv w (discProjP2 hv w v x) v = discWeightedInner hv w x v :=
    discWeightedInner_discProjP2_eq h11 hv22 h1v x (Submodule.subset_span (by simp))
  have hp2_v3 : discWeightedInner hv w (discProjP2 hv w v x) (discV3 hv w v) = 0 := by
    rw [discProjP2_def, discWeightedInner_add_left, discProjP1_def, discWeightedInner_smul_left,
      discWeightedInner_discV1_discV3 h11, mul_zero, zero_add, discWeightedInner_smul_left,
      discWeightedInner_discV2_discV3 h1v hv2v, mul_zero]
  have hp3_1 : discWeightedInner hv w (discProjP3 hv w v x) 1 = discWeightedInner hv w x 1 := by
    rw [discProjP3_def, discWeightedInner_add_left, hp2_1, discWeightedInner_smul_left,
      discWeightedInner_comm hv w (discV3 hv w v) 1, ← discV1_def,
      discWeightedInner_discV1_discV3 h11, mul_zero, add_zero]
  have hp3_v : discWeightedInner hv w (discProjP3 hv w v x) v = discWeightedInner hv w x v := by
    have hv32 : discWeightedInner hv w (discV3 hv w v) v = 0 := by
      rw [discWeightedInner_comm]; exact discWeightedInner_discV2_discV3 h1v hv2v
    rw [discProjP3_def, discWeightedInner_add_left, hp2_v, discWeightedInner_smul_left, hv32,
      mul_zero, add_zero]
  have hp3_v2 :
      discWeightedInner hv w (discProjP3 hv w v x) (v ^ 2) = discWeightedInner hv w x (v ^ 2) := by
    have hv2_decomp : v ^ 2 = discV3 hv w v + discOrthoConst hv w v • (1 : ιv → ℝ) := by
      rw [discV3_eq_sub_smul]; abel
    have hp3_v3 : discWeightedInner hv w (discProjP3 hv w v x) (discV3 hv w v) =
        discWeightedInner hv w x (discV3 hv w v) := by
      rw [discProjP3_def, discWeightedInner_add_left, hp2_v3, zero_add,
        discWeightedInner_smul_left, div_mul_cancel₀ _ hv33]
    rw [hv2_decomp, discWeightedInner_add_right, discWeightedInner_add_right,
      discWeightedInner_smul_right, discWeightedInner_smul_right, hp3_1, hp3_v3]
  induction hg using Submodule.span_induction with
  | mem y hy => rcases hy with rfl | rfl | rfl <;> [exact hp3_1; exact hp3_v; exact hp3_v2]
  | zero => simp
  | add y z _ _ hy hz => rw [discWeightedInner_add_right, discWeightedInner_add_right, hy, hz]
  | smul c y _ hy => rw [discWeightedInner_smul_right, discWeightedInner_smul_right, hy]

/-- Best-approximation optimality of `discProjP3` in `discWeightedNorm`. -/
theorem discWeightedNorm_sub_discProjP3_le {hv : ℝ} {w v : ιv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : ιv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (x : ιv → ℝ) (a : Fin 3 → ℝ) :
    discWeightedNorm hv w (x - discProjP3 hv w v x) ≤
      discWeightedNorm hv w (x - discOrthoBasisMat hv w v *ᵥ a) := by
  rw [discWeightedNorm_eq_qNorm, discWeightedNorm_eq_qNorm,
    discProjP3_eq_qOrthProj_mulVec hhv.le (fun j ↦ (hw j).le)]
  exact (isQOrthonormal_discOrthoBasisMat hhv hw hsum hv3 h1v hv2v).qNorm_sub_qOrthProj_le
    (posSemidef_smul_diagonal hhv.le fun j ↦ (hw j).le) x a

/-- Conservative rank-3 macroscopic component
$\mathbf{f}_1 = \mathbf{w} \star P_3(\tilde{\mathbf{f}})$. -/
noncomputable def discF1 (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ) : Matrix ιx ιv ℝ :=
  discLiftProj (discProjP3 hv w v) w f
theorem discF1_def (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discF1 hv w v f = discLiftProj (discProjP3 hv w v) w f := rfl
@[simp, grind =] theorem discF1_apply (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ)
    (i : ιx) (j : ιv) :
    discF1 hv w v f i j = w j * discProjP3 hv w v (discRescale w f i) j := rfl

/-- Conservative decomposition remainder $\mathbf{f}_2 = \mathbf{f} - \mathbf{f}_1$. -/
noncomputable def discF2 (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ) : Matrix ιx ιv ℝ :=
  f - discF1 hv w v f
theorem discF2_def (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discF2 hv w v f = f - discF1 hv w v f := rfl
@[simp, grind =] theorem discF2_apply (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ)
    (i : ιx) (j : ιv) : discF2 hv w v f i j = f i j - discF1 hv w v f i j := rfl
theorem discF1_add_discF2 (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    f = discF1 hv w v f + discF2 hv w v f := by rw [discF2_def, add_sub_cancel]

/-- Macroscopic coefficient $\mathcal{M}_1(i) = \boldsymbol{\rho}_i / \|1\|_{\mathbf{w}}^2$. -/
noncomputable def discMacroM1 (hv : ℝ) (w : ιv → ℝ) (f : Matrix ιx ιv ℝ) : ιx → ℝ :=
  fun i ↦ discRho hv f i / discWeightedInner hv w discV1 discV1
theorem discMacroM1_def (hv : ℝ) (w : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discMacroM1 hv w f = fun i ↦ discRho hv f i / discWeightedInner hv w discV1 discV1 := rfl
@[simp, grind =] theorem discMacroM1_apply (hv : ℝ) (w : ιv → ℝ) (f : Matrix ιx ιv ℝ) (i : ιx) :
    discMacroM1 hv w f i = discRho hv f i / discWeightedInner hv w discV1 discV1 := rfl

/-- Macroscopic coefficient $\mathcal{M}_2(i) = \mathbf{J}_i / \|v\|_{\mathbf{w}}^2$. -/
noncomputable def discMacroM2 (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ) : ιx → ℝ :=
  fun i ↦ discJ hv v f i / discWeightedInner hv w (discV2 v) (discV2 v)
theorem discMacroM2_def (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discMacroM2 hv w v f =
      fun i ↦ discJ hv v f i / discWeightedInner hv w (discV2 v) (discV2 v) := rfl
@[simp, grind =] theorem discMacroM2_apply (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ)
    (i : ιx) :
    discMacroM2 hv w v f i = discJ hv v f i / discWeightedInner hv w (discV2 v) (discV2 v) := rfl

/-- Macroscopic coefficient
$\mathcal{M}_3(i) = (2\boldsymbol{\kappa}_i - c\boldsymbol{\rho}_i) / \|V_3\|_{\mathbf{w}}^2$. -/
noncomputable def discMacroM3 (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ) : ιx → ℝ :=
  fun i ↦ (2 * discKappa hv v f i - discOrthoConst hv w v * discRho hv f i) /
    discWeightedInner hv w (discV3 hv w v) (discV3 hv w v)
theorem discMacroM3_def (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discMacroM3 hv w v f = fun i ↦
      (2 * discKappa hv v f i - discOrthoConst hv w v * discRho hv f i) /
        discWeightedInner hv w (discV3 hv w v) (discV3 hv w v) := rfl
@[simp, grind =] theorem discMacroM3_apply (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ)
    (i : ιx) :
    discMacroM3 hv w v f i = (2 * discKappa hv v f i - discOrthoConst hv w v * discRho hv f i) /
      discWeightedInner hv w (discV3 hv w v) (discV3 hv w v) := rfl

/-- Explicit rank-3 representation $\mathbf{f}_1 = \sum_{k=1}^3 \mathcal{M}_k \otimes
(\mathbf{w} \star V_k)$ whenever `∀ j, w j ≠ 0`. -/
theorem discF1_eq_lowRankMat (hv : ℝ) {w : ιv → ℝ} (hw : ∀ j, w j ≠ 0) (v : ιv → ℝ)
    (f : Matrix ιx ιv ℝ) :
    discF1 hv w v f =
      lowRankMat (fun _ : Fin 3 ↦ (1 : ℝ))
        ![discMacroM1 hv w f, discMacroM2 hv w v f, discMacroM3 hv w v f]
        ![fun j ↦ w j * discV1 j, fun j ↦ w j * discV2 v j,
          fun j ↦ w j * discV3 hv w v j] := by
  ext i j
  have hrow : discRescale w f i = fun k ↦ f i k / w k := rfl
  have h1 : discWeightedInner hv w (discRescale w f i) discV1 = discRho hv f i := by
    rw [hrow, discV1_def, discWeightedInner_div_left hv hw, discRho_apply]
  have h2 : discWeightedInner hv w (discRescale w f i) (discV2 v) = discJ hv v f i := by
    rw [hrow, discV2_def, discWeightedInner_div_left hv hw, discJ_apply]
  have h3 : discWeightedInner hv w (discRescale w f i) (discV3 hv w v) =
      2 * discKappa hv v f i - discOrthoConst hv w v * discRho hv f i := by
    rw [hrow, discV3_eq_sub_smul, discWeightedInner_sub_right, discWeightedInner_smul_right,
      discWeightedInner_div_left hv hw, discWeightedInner_div_left hv hw,
      ← discSigma_apply, discSigma_eq_two_mul_discKappa, discRho_apply]
  rw [discF1_apply, discProjP3_apply, discProjP2_apply, discProjP1_apply, h1, h2, h3,
    lowRankMat_apply, Fin.sum_univ_three]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one]
  change w j * (discRho hv f i / discWeightedInner hv w discV1 discV1 +
      discJ hv v f i / discWeightedInner hv w (discV2 v) (discV2 v) * discV2 v j +
      (2 * discKappa hv v f i - discOrthoConst hv w v * discRho hv f i) /
        discWeightedInner hv w (discV3 hv w v) (discV3 hv w v) * discV3 hv w v j) =
    1 * (discMacroM1 hv w f i * (w j * discV1 j)) +
      1 * (discMacroM2 hv w v f i * (w j * discV2 v j)) +
      1 * (discMacroM3 hv w v f i * (w j * discV3 hv w v j))
  simp only [discMacroM1_apply, discMacroM2_apply, discMacroM3_apply, discV1_apply]; ring

/-- General moment-preservation theorem for `discLiftProj P w f`: if `∀ j, w j ≠ 0` and
`P` preserves the `g`-pairing in `discWeightedInner hv w`, then `discLiftProj P w f` preserves
the discrete `g`-moment at every spatial point `i`. -/
theorem discInner_discLiftProj_eq {P : (ιv → ℝ) → (ιv → ℝ)} (hv : ℝ) {w : ιv → ℝ}
    (hw : ∀ j, w j ≠ 0) {g : ιv → ℝ}
    (hP : ∀ x : ιv → ℝ, discWeightedInner hv w (P x) g = discWeightedInner hv w x g)
    (f : Matrix ιx ιv ℝ) (i : ιx) :
    discInner hv (discLiftProj P w f i) g = discInner hv (f i) g := by
  have hrow : discLiftProj P w f i = fun j ↦ w j * P (discRescale w f i) j := rfl
  have hres : discRescale w f i = fun j ↦ f i j / w j := rfl
  rw [hrow, ← discWeightedInner_eq_discInner_mul, hP, hres, discWeightedInner_div_left hv hw]

theorem discRho_discLiftProj_P1 {hv : ℝ} {w : ιv → ℝ} (hw : ∀ j, w j ≠ 0)
    (h11 : discWeightedInner hv w 1 1 ≠ 0) (f : Matrix ιx ιv ℝ) :
    discRho hv (discLiftProj (discProjP1 hv w) w f) = discRho hv f :=
  funext fun i ↦ discInner_discLiftProj_eq hv hw
    (fun x ↦ discWeightedInner_discProjP1_eq h11 x (Submodule.subset_span (Set.mem_singleton 1)))
    f i

theorem discMoments_discLiftProj_P2 {hv : ℝ} {w v : ιv → ℝ} (hw : ∀ j, w j ≠ 0)
    (h11 : discWeightedInner hv w 1 1 ≠ 0) (hv22 : discWeightedInner hv w v v ≠ 0)
    (h1v : discWeightedInner hv w 1 v = 0) (f : Matrix ιx ιv ℝ) :
    discRho hv (discLiftProj (discProjP2 hv w v) w f) = discRho hv f ∧
    discJ hv v (discLiftProj (discProjP2 hv w v) w f) = discJ hv v f :=
  ⟨funext fun i ↦ discInner_discLiftProj_eq hv hw
      (fun x ↦ discWeightedInner_discProjP2_eq h11 hv22 h1v x
        (Submodule.subset_span (by simp))) f i,
   funext fun i ↦ discInner_discLiftProj_eq hv hw
      (fun x ↦ discWeightedInner_discProjP2_eq h11 hv22 h1v x
        (Submodule.subset_span (by simp))) f i⟩

private lemma discInner_discF1_eq_of_mem_span {hv : ℝ} {w v : ιv → ℝ} (hw : ∀ j, w j ≠ 0)
    (h11 : discWeightedInner hv w 1 1 ≠ 0) (hv22 : discWeightedInner hv w v v ≠ 0)
    (hv33 : discWeightedInner hv w (discV3 hv w v) (discV3 hv w v) ≠ 0)
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    {g : ιv → ℝ} (hg : g ∈ Submodule.span ℝ {(1 : ιv → ℝ), v, v ^ 2})
    (f : Matrix ιx ιv ℝ) (i : ιx) :
    discInner hv (discF1 hv w v f i) g = discInner hv (f i) g :=
  discInner_discLiftProj_eq hv hw
    (fun x ↦ discWeightedInner_discProjP3_eq h11 hv22 hv33 h1v hv2v x hg) f i

/-- `discF1` preserves `(discRho, discJ, discKappa)` and `discF2` vanishes on them under the
non-degeneracy and odd-moment assumptions. -/
theorem discF1_discF2_moments_eq {hv : ℝ} {w v : ιv → ℝ} (hw : ∀ j, w j ≠ 0)
    (h11 : discWeightedInner hv w 1 1 ≠ 0) (hv22 : discWeightedInner hv w v v ≠ 0)
    (hv33 : discWeightedInner hv w (discV3 hv w v) (discV3 hv w v) ≠ 0)
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (f : Matrix ιx ιv ℝ) :
    discRho hv (discF1 hv w v f) = discRho hv f ∧
    discJ hv v (discF1 hv w v f) = discJ hv v f ∧
    discKappa hv v (discF1 hv w v f) = discKappa hv v f ∧
    discRho hv (discF2 hv w v f) = 0 ∧
    discJ hv v (discF2 hv w v f) = 0 ∧
    discKappa hv v (discF2 hv w v f) = 0 := by
  have hrho : discRho hv (discF1 hv w v f) = discRho hv f := funext fun i ↦
    discInner_discF1_eq_of_mem_span hw h11 hv22 hv33 h1v hv2v (Submodule.subset_span (by simp)) f i
  have hJ : discJ hv v (discF1 hv w v f) = discJ hv v f := funext fun i ↦
    discInner_discF1_eq_of_mem_span hw h11 hv22 hv33 h1v hv2v (Submodule.subset_span (by simp)) f i
  have hK : discKappa hv v (discF1 hv w v f) = discKappa hv v f := funext fun i ↦
    discInner_discF1_eq_of_mem_span hw h11 hv22 hv33 h1v hv2v
      (Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.subset_span (by simp))) f i
  refine ⟨hrho, hJ, hK, ?_, ?_, ?_⟩
  · rw [discF2_def, discRho_sub, hrho, sub_self]
  · rw [discF2_def, discJ_sub, hJ, sub_self]
  · rw [discF2_def, discKappa_sub, hK, sub_self]

/-- **Conservative discrete decomposition**: under the Source Note 4 positivity and symmetry
hypotheses, `f = discF1 hv w v f + discF2 hv w v f`, `discF1` has the explicit rank-3 form with
macroscopic coefficients `discMacroM1`, `discMacroM2`, `discMacroM3`, `discF1` preserves
`(discRho, discJ, discKappa)`, and `discF2` has zero `(discRho, discJ, discKappa)` (and zero
`discSigma`). -/
theorem prop_f_decomp_d {hv : ℝ} {w v : ιv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : ιv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (f : Matrix ιx ιv ℝ) :
    f = discF1 hv w v f + discF2 hv w v f ∧
    discF1 hv w v f = lowRankMat (fun _ : Fin 3 ↦ (1 : ℝ))
      ![discMacroM1 hv w f, discMacroM2 hv w v f, discMacroM3 hv w v f]
      ![fun j ↦ w j * discV1 j, fun j ↦ w j * discV2 v j, fun j ↦ w j * discV3 hv w v j] ∧
    discRho hv (discF1 hv w v f) = discRho hv f ∧
    discJ hv v (discF1 hv w v f) = discJ hv v f ∧
    discKappa hv v (discF1 hv w v f) = discKappa hv v f ∧
    discRho hv (discF2 hv w v f) = 0 ∧
    discJ hv v (discF2 hv w v f) = 0 ∧
    discKappa hv v (discF2 hv w v f) = 0 ∧
    discSigma hv v (discF2 hv w v f) = 0 := by
  have : Nonempty ιv := nonempty_of_sum_mul_sq_pos hsum
  have hw0 : ∀ j, w j ≠ 0 := fun j ↦ (hw j).ne'
  have h11 : discWeightedInner hv w 1 1 ≠ 0 := (discWeightedNormSq_discV1_pos hhv hw).ne'
  have hv22 : discWeightedInner hv w v v ≠ 0 := (discWeightedNormSq_discV2_pos hhv hsum).ne'
  have hv33 : discWeightedInner hv w (discV3 hv w v) (discV3 hv w v) ≠ 0 := hv3.ne'
  obtain ⟨hr1, hj1, hk1, hr2, hj2, hk2⟩ :=
    discF1_discF2_moments_eq hw0 h11 hv22 hv33 h1v hv2v f
  exact ⟨discF1_add_discF2 hv w v f, discF1_eq_lowRankMat hv hw0 v f, hr1, hj1, hk1, hr2, hj2, hk2,
    funext fun i ↦ by rw [discSigma_eq_two_mul_discKappa, hk2, Pi.zero_apply, mul_zero]⟩

end BasisAndProj

end Papers.arxiv_2201_10397
