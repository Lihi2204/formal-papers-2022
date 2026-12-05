module

public import Papers.arxiv_2208_09875.StrongRRQR
public import Papers.arxiv_2208_09875.TensorDeim

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Farazmand, Arvind K. Saibaba,
   "Tensor-based flow reconstruction from optimally located sensor measurements",
   arXiv:2208.09875 (v1), https://arxiv.org/abs/2208.09875, DOI:
   https://doi.org/10.1017/jfm.2023.269. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Main Training Error Bounds (Theorem 1, Eq. 2.7, Eq. 2.9, Appendix A)

Formalization of Theorem 1 (`thm:mainten`, Eq. 2.7 `eq:err_tensor`), its Appendix A proof via
Szyld (2006, Theorem 2.1) and Vannieuwenhoven et al. (2012, Corollary 5.2), its `f = 2`
strong rank-revealing QR specialization Eq. (2.9) via Drmač–Saibaba (2018, Lemma 2.1), and
concrete non-degenerate order-`(2 + 1)` non-vacuity and sharpness witnesses.
-/

public section

namespace Papers.arxiv_2208_09875

open Matrix
open scoped Kronecker

/-! ### 1. Training Error Bound (Theorem 1 / Eq. 2.7) and Appendix A Proof -/

section MainTheoremSec

private lemma isTopLeftSingularBasis_of_submatrix_col {m : ℕ} {c b : Type*}
    [Fintype c] [DecidableEq c] [Fintype b] [DecidableEq b]
    (e : c ≃ b) {A : Matrix (Fin m) c ℝ} {r : ℕ} {Φ : Matrix (Fin m) (Fin r) ℝ}
    (hΦ : (A.submatrix id e.symm).IsTopLeftSingularBasis r Φ) :
    A.IsTopLeftSingularBasis r Φ := by
  let A' := A.submatrix id e.symm
  let U₁ : Matrix (Fin m) (Fin m) ℝ := 1
  let V₁ : Matrix c b ℝ := Matrix.of fun i j ↦ if i = e.symm j then 1 else 0
  have hU₁ : U₁.IsOrthonormalCols := Matrix.isOrthonormalCols_one
  have hV₁ : V₁.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext j₁ j₂
    simp only [V₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm j₁) (fun x _ hx ↦ by simp [hx])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [e.symm.injective.eq_iff]
  have hsand : U₁ * A' * V₁ᵀ = A := by
    rw [Matrix.one_mul]
    ext i x
    simp only [A', V₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (e x) (fun j _ hj ↦ by
      have hne : x ≠ e.symm j := fun h ↦ hj (by simpa using (congrArg e h).symm)
      simp [hne]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  have hΦeq : U₁ * Φ = Φ := Matrix.one_mul Φ
  rw [← hsand, ← hΦeq]
  exact hΦ.orthonormal_mul hU₁ hV₁

/-- **Appendix A intermediate error reduction**: for `1 ≤ d`, `1 ≤ r n < N n`, and any
orthonormal mode bases `Φ n` with invertible `S_nᵀ * Φ_n`,
`‖I - ⨂ Π_n‖_2 = ∏ n, ‖(S_nᵀ Φ_n)⁻¹‖_2` (Szyld 2006, Theorem 2.1) and
`‖G - G ×_{n=1}^d Π_n‖_F ≤ (∏ n, ‖(S_nᵀ Φ_n)⁻¹‖_2) * ‖G - G ×_{n=1}^d Φ_n Φ_nᵀ‖_F`. -/
theorem theorem_1_appendixA_szyld_step {d : ℕ} (hd : 1 ≤ d) {N r : Fin d → ℕ} {T : ℕ}
    (hr_pos : ∀ n : Fin d, 1 ≤ r n) (hr_lt : ∀ n : Fin d, r n < N n)
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ)
    {Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ}
    (hΦ : ∀ n : Fin d, (Φ n).IsOrthonormalCols)
    {σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)}
    (hInv : ∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)) :
    let P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ :=
      fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))
    let Φproj : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ := fun n ↦ Φ n * (Φ n)ᵀ
    Matrix.spectralNorm (1 - Matrix.modeKronOp P) =
        ∏ n : Fin d, Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹ ∧
      Matrix.frobeniusNorm (G - Matrix.multilinearContract (liftSpatialEndo (T := T) P) G) ≤
        (∏ n : Fin d, Matrix.spectralNorm
            ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹) *
          Matrix.frobeniusNorm
            (G - Matrix.multilinearContract (liftSpatialEndo (T := T) Φproj) G) := by
  intro P Φproj
  have hszyld := spectralNorm_one_sub_modeKronOp_deimProj_eq hd hr_pos hr_lt hΦ hInv
  refine ⟨hszyld, ?_⟩
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_sub_spatialContract_eq P G, frobeniusNorm_sub_spatialContract_eq Φproj G]
  have hfac : (1 - Matrix.modeKronOp P) * snapshotMatrix G =
      (1 - Matrix.modeKronOp P) * ((1 - Matrix.modeKronOp Φproj) * snapshotMatrix G) := by
    rw [← Matrix.mul_assoc, one_sub_modeKronOp_deimProj_mul_one_sub_orth hInv]
  rw [hfac, ← hszyld, Matrix.spectralNorm_def]
  exact Matrix.frobenius_norm_mul_le_opNorm_mul _ _

/-- **General Tensor-DEIM training error bound (Eq. 2.7)**:
for any spatial top-`r_n` left singular bases `Φ n` of `spatialModeUnfold G n` and sensor
selections `σ n` (`1 ≤ r n`) with invertible `S_nᵀ * Φ_n`,
`‖G - G ×_{n=1}^d Π_n‖_F ≤ (∏ n, ‖(S_nᵀ Φ_n)⁻¹‖_2) * (∑ n, ∑_{k ≥ r_n} σ_k(G_{(n)})^2)^{1/2}`. -/
theorem tensorDeim_training_error_le {d : ℕ} {N r : Fin d → ℕ} {T : ℕ}
    (hr_pos : ∀ n : Fin d, 1 ≤ r n)
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ)
    {Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ}
    (hΦ : ∀ n : Fin d, (spatialModeUnfold G n).IsTopLeftSingularBasis (r n) (Φ n))
    {σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)}
    (hInv : ∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)) :
    let P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ :=
      fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))
    Matrix.frobeniusNorm (G - Matrix.multilinearContract (liftSpatialEndo (T := T) P) G) ≤
      (∏ n : Fin d, Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹) *
        Real.sqrt (∑ n : Fin d, ∑ k ∈ Finset.Ico (r n) (N n),
          (Matrix.modeUnfold n.castSucc G).singularValue k ^ 2) := by
  intro P
  let Φproj : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ := fun n ↦ Φ n * (Φ n)ᵀ
  have hΦ_orth : ∀ n : Fin d, (Φ n).IsOrthonormalCols := fun n ↦ (hΦ n).1
  have hstep1 :
      Matrix.frobeniusNorm (G - Matrix.multilinearContract (liftSpatialEndo (T := T) P) G) ≤
        (∏ n : Fin d, Matrix.spectralNorm
            ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹) *
          Matrix.frobeniusNorm
            (G - Matrix.multilinearContract (liftSpatialEndo (T := T) Φproj) G) := by
    open scoped Matrix.Norms.Frobenius in
    rw [frobeniusNorm_sub_spatialContract_eq P G, frobeniusNorm_sub_spatialContract_eq Φproj G]
    have hfac : (1 - Matrix.modeKronOp P) * snapshotMatrix G =
        (1 - Matrix.modeKronOp P) * ((1 - Matrix.modeKronOp Φproj) * snapshotMatrix G) := by
      rw [← Matrix.mul_assoc, one_sub_modeKronOp_deimProj_mul_one_sub_orth hInv]
    rw [hfac]
    have hmul := Matrix.frobenius_norm_mul_le_opNorm_mul
      (1 - Matrix.modeKronOp P) ((1 - Matrix.modeKronOp Φproj) * snapshotMatrix G)
    rw [← Matrix.spectralNorm_def] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right
      (spectralNorm_one_sub_modeKronOp_deimProj_le hr_pos hΦ_orth hInv) (norm_nonneg _))
  have htail_sq := sq_frobeniusNorm_sub_spatialProj_le_sum G Φ hΦ
  have htail_eq :
      (∑ n : Fin d, ∑ k ∈ Finset.Ico (r n) (N n),
          (spatialModeUnfold G n).singularValue k ^ 2) =
        ∑ n : Fin d, ∑ k ∈ Finset.Ico (r n) (N n),
          (Matrix.modeUnfold n.castSucc G).singularValue k ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [spatialModeUnfold_singularValue]
  rw [htail_eq] at htail_sq
  have htail :
      Matrix.frobeniusNorm
          (G - Matrix.multilinearContract (liftSpatialEndo (T := T) Φproj) G) ≤
        Real.sqrt (∑ n : Fin d, ∑ k ∈ Finset.Ico (r n) (N n),
          (Matrix.modeUnfold n.castSucc G).singularValue k ^ 2) :=
    Real.le_sqrt_of_sq_le htail_sq
  have hprod_nn : 0 ≤ ∏ n : Fin d,
      Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹ :=
    Finset.prod_nonneg fun n _ ↦ Matrix.spectralNorm_nonneg _
  exact hstep1.trans (mul_le_mul_of_nonneg_left htail hprod_nn)

/-- **Theorem 1 (`thm:mainten`, Eq. 2.7 `eq:err_tensor`) with CPQR sensor selection**:
when `1 ≤ d`, `1 ≤ r n < N n`, `Φ n` is a top-`r_n` left singular basis of `spatialModeUnfold G n`,
and `(Φ n)ᵀ.IsColPivotedQR (π n) (Q n) (R n)`, the CPQR sensor selection
`σ n = Matrix.pivotedRowEmbed (hr_lt n).le (π n)` guarantees invertibility `IsUnit (S_nᵀ * Φ_n)`
and the error bound Eq. (2.7). -/
theorem theorem_1_tensor_deim_error_cpqr {d : ℕ} (hd : 1 ≤ d) {N r : Fin d → ℕ} {T : ℕ}
    (hr_pos : ∀ n : Fin d, 1 ≤ r n) (hr_lt : ∀ n : Fin d, r n < N n)
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ)
    {Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ}
    (hΦ : ∀ n : Fin d, (spatialModeUnfold G n).IsTopLeftSingularBasis (r n) (Φ n))
    {π : (n : Fin d) → Equiv.Perm (Fin (N n))}
    {Q : (n : Fin d) → Matrix (Fin (r n)) (Fin (r n)) ℝ}
    {R : (n : Fin d) → Matrix (Fin (r n)) (Fin (N n)) ℝ}
    (hQR : ∀ n : Fin d, (Φ n)ᵀ.IsColPivotedQR (π n) (Q n) (R n)) :
    let σ : (n : Fin d) → Fin (r n) ↪ Fin (N n) :=
      fun n ↦ Matrix.pivotedRowEmbed (hr_lt n).le (π n)
    let P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ :=
      fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))
    (∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)) ∧
      Matrix.frobeniusNorm (G - Matrix.multilinearContract (liftSpatialEndo (T := T) P) G) ≤
        (∏ n : Fin d, Matrix.spectralNorm
            ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹) *
          Real.sqrt (∑ n : Fin d, ∑ k ∈ Finset.Ico (r n) (N n),
            (Matrix.modeUnfold n.castSucc G).singularValue k ^ 2) := by
  intro σ P
  have hInv : ∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n) := fun n ↦
    isUnit_transpose_colSelectMatrix_mul_pivotedRowEmbed_of_isOrthonormalCols
      (hr_lt n).le (hΦ n).1 (hQR n)
  refine ⟨hInv, ?_⟩
  have hszyld := (theorem_1_appendixA_szyld_step hd hr_pos hr_lt G (fun n ↦ (hΦ n).1) hInv).2
  have htail_sq := sq_frobeniusNorm_sub_spatialProj_le_sum G Φ hΦ
  have htail_eq :
      (∑ n : Fin d, ∑ k ∈ Finset.Ico (r n) (N n),
          (spatialModeUnfold G n).singularValue k ^ 2) =
        ∑ n : Fin d, ∑ k ∈ Finset.Ico (r n) (N n),
          (Matrix.modeUnfold n.castSucc G).singularValue k ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [spatialModeUnfold_singularValue]
  rw [htail_eq] at htail_sq
  have htail := Real.le_sqrt_of_sq_le htail_sq
  have hprod_nn : 0 ≤ ∏ n : Fin d,
      Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹ :=
    Finset.prod_nonneg fun n _ ↦ Matrix.spectralNorm_nonneg _
  exact hszyld.trans (mul_le_mul_of_nonneg_left htail hprod_nn)

/-- **Theorem 1 (`thm:mainten`, Eq. 2.7) constructed from explicit ordered thin SVDs** `D n` of
each reindexed mode unfolding `spatialModeUnfold G n` and CPQR on `(D n.U[:, 0..r_n))ᵀ`. -/
theorem theorem_1_tensor_deim_error_orderedThinSVD {d : ℕ} (hd : 1 ≤ d) {N r : Fin d → ℕ} {T : ℕ}
    (hr_pos : ∀ n : Fin d, 1 ≤ r n) (hr_lt : ∀ n : Fin d, r n < N n)
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ)
    (eCol : (n : Fin d) →
      ((j : {j : Fin (d + 1) // j ≠ n.castSucc}) → Fin (snapDims N T j)) ≃
        Fin (Fintype.card ((j : {j : Fin (d + 1) // j ≠ n.castSucc}) → Fin (snapDims N T j))))
    (hr_col : ∀ n : Fin d, r n ≤
      Fintype.card ((j : {j : Fin (d + 1) // j ≠ n.castSucc}) → Fin (snapDims N T j)))
    {D : (n : Fin d) → Matrix.CompactSVD (N n)
      (Fintype.card ((j : {j : Fin (d + 1) // j ≠ n.castSucc}) → Fin (snapDims N T j)))
      (min (N n)
        (Fintype.card ((j : {j : Fin (d + 1) // j ≠ n.castSucc}) → Fin (snapDims N T j))))}
    (hD : ∀ n : Fin d,
      (D n).IsOrderedThinSVD ((spatialModeUnfold G n).submatrix id (eCol n).symm)) :
    let Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ := fun n ↦
      (D n).U.submatrix id (Fin.castLE (le_min (hr_lt n).le (hr_col n)))
    ∃ σ : (n : Fin d) → Fin (r n) ↪ Fin (N n),
      (∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)) ∧
      Matrix.frobeniusNorm
          (G - Matrix.multilinearContract (liftSpatialEndo (T := T) fun n ↦
            Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))) G) ≤
        (∏ n : Fin d, Matrix.spectralNorm
            ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹) *
          Real.sqrt (∑ n : Fin d, ∑ k ∈ Finset.Ico (r n) (N n),
            (Matrix.modeUnfold n.castSucc G).singularValue k ^ 2) := by
  intro Φ
  have hΦ : ∀ n : Fin d, (spatialModeUnfold G n).IsTopLeftSingularBasis (r n) (Φ n) := fun n ↦
    isTopLeftSingularBasis_of_submatrix_col (eCol n)
      ((hD n).isTopLeftSingularBasis_submatrix (le_min (hr_lt n).le (hr_col n)))
  have hex : ∀ n : Fin d, ∃ π Q R, (Φ n)ᵀ.IsColPivotedQR π Q R := fun n ↦
    Matrix.exists_colPivoted_qr (Φ n)ᵀ
  let π : (n : Fin d) → Equiv.Perm (Fin (N n)) := fun n ↦ (hex n).choose
  let Q : (n : Fin d) → Matrix (Fin (r n)) (Fin (r n)) ℝ := fun n ↦ (hex n).choose_spec.choose
  let R : (n : Fin d) → Matrix (Fin (r n)) (Fin (N n)) ℝ :=
    fun n ↦ (hex n).choose_spec.choose_spec.choose
  have hQR : ∀ n : Fin d, (Φ n)ᵀ.IsColPivotedQR (π n) (Q n) (R n) := fun n ↦
    (hex n).choose_spec.choose_spec.choose_spec
  refine ⟨fun n ↦ Matrix.pivotedRowEmbed (hr_lt n).le (π n), ?_⟩
  exact theorem_1_tensor_deim_error_cpqr hd hr_pos hr_lt G hΦ hQR

/-- **Coordinate-free end-to-end Theorem 1 (`thm:mainten`, Eq. 2.7)**: given any snapshot tensor
`G` (`1 ≤ d`, `1 ≤ r n < N n`), there exist spatial top-`r_n` left singular bases `Φ n` and CPQR
sensor selections `σ n` satisfying Eq. (2.7). -/
theorem theorem_1_tensor_deim_error {d : ℕ} (hd : 1 ≤ d) {N r : Fin d → ℕ} {T : ℕ}
    (hr_pos : ∀ n : Fin d, 1 ≤ r n) (hr_lt : ∀ n : Fin d, r n < N n)
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ) :
    ∃ (Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ)
      (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)),
      (∀ n : Fin d, (spatialModeUnfold G n).IsTopLeftSingularBasis (r n) (Φ n) ∧
        IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)) ∧
      Matrix.frobeniusNorm
          (G - Matrix.multilinearContract (liftSpatialEndo (T := T) fun n ↦
            Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))) G) ≤
        (∏ n : Fin d, Matrix.spectralNorm
            ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹) *
          Real.sqrt (∑ n : Fin d, ∑ k ∈ Finset.Ico (r n) (N n),
            (Matrix.modeUnfold n.castSucc G).singularValue k ^ 2) := by
  have hexΦ : ∀ n : Fin d, ∃ Φn : Matrix (Fin (N n)) (Fin (r n)) ℝ,
      (spatialModeUnfold G n).IsTopLeftSingularBasis (r n) Φn := fun n ↦
    Matrix.exists_isTopLeftSingularBasis (spatialModeUnfold G n)
      (by simpa only [Fintype.card_fin] using (hr_lt n).le)
  let Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ := fun n ↦ (hexΦ n).choose
  have hΦ : ∀ n : Fin d, (spatialModeUnfold G n).IsTopLeftSingularBasis (r n) (Φ n) := fun n ↦
    (hexΦ n).choose_spec
  have hexQR : ∀ n : Fin d, ∃ π Q R, (Φ n)ᵀ.IsColPivotedQR π Q R := fun n ↦
    Matrix.exists_colPivoted_qr (Φ n)ᵀ
  let π : (n : Fin d) → Equiv.Perm (Fin (N n)) := fun n ↦ (hexQR n).choose
  let Q : (n : Fin d) → Matrix (Fin (r n)) (Fin (r n)) ℝ := fun n ↦ (hexQR n).choose_spec.choose
  let R : (n : Fin d) → Matrix (Fin (r n)) (Fin (N n)) ℝ :=
    fun n ↦ (hexQR n).choose_spec.choose_spec.choose
  have hQR : ∀ n : Fin d, (Φ n)ᵀ.IsColPivotedQR (π n) (Q n) (R n) := fun n ↦
    (hexQR n).choose_spec.choose_spec.choose_spec
  obtain ⟨hInv, hbound⟩ := theorem_1_tensor_deim_error_cpqr hd hr_pos hr_lt G hΦ hQR
  exact ⟨Φ, fun n ↦ Matrix.pivotedRowEmbed (hr_lt n).le (π n), fun n ↦ ⟨hΦ n, hInv n⟩, hbound⟩

end MainTheoremSec

/-! ### 2. Strong Rank-Revealing QR Error Bound (Eq. 2.9, Parameter `f = 2`) -/

section SRRQRError

/-- **Tensor-DEIM sRRQR training error bound (Section 2.3, Eq. 2.9)**:
when Gu–Eisenstat Algorithm 4 sRRQR with parameter `f = 2` is used on `(Φ n)ᵀ` for each mode `n`,
`‖G - G ×_{n=1}^d Π_n‖_F ≤ (∏ n, √(1 + 4 r_n (N_n - r_n))) *
  (∑ n, ∑_{k ≥ r_n} σ_k(G_{(n)})^2)^{1/2}`.
-/
theorem tensorDeim_srrqr_f_two_error_le {d : ℕ} {N r : Fin d → ℕ} {T : ℕ}
    (hr_pos : ∀ n : Fin d, 1 ≤ r n) (hr_lt : ∀ n : Fin d, r n < N n)
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ)
    {Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ}
    (hΦ : ∀ n : Fin d, (spatialModeUnfold G n).IsTopLeftSingularBasis (r n) (Φ n))
    {π : (n : Fin d) → Equiv.Perm (Fin (N n))}
    {Q : (n : Fin d) → Matrix (Fin (r n)) (Fin (r n)) ℝ}
    {R : (n : Fin d) → Matrix (Fin (r n)) (Fin (N n)) ℝ}
    (hQR : ∀ n : Fin d, IsStrongRankRevealingQR (Φ n)ᵀ (hr_lt n).le 2 (π n) (Q n) (R n)) :
    let σ : (n : Fin d) → Fin (r n) ↪ Fin (N n) :=
      fun n ↦ Matrix.pivotedRowEmbed (hr_lt n).le (π n)
    let P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ :=
      fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))
    (∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)) ∧
      Matrix.frobeniusNorm (G - Matrix.multilinearContract (liftSpatialEndo (T := T) P) G) ≤
        (∏ n : Fin d, Real.sqrt (1 + 4 * (r n : ℝ) * ((N n : ℝ) - (r n : ℝ)))) *
          Real.sqrt (∑ n : Fin d, ∑ k ∈ Finset.Ico (r n) (N n),
            (Matrix.modeUnfold n.castSucc G).singularValue k ^ 2) := by
  intro σ P
  have hmode : ∀ n : Fin d,
      IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n) ∧
        Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹ ≤
          Real.sqrt (1 + 4 * (r n : ℝ) * ((N n : ℝ) - (r n : ℝ))) := fun n ↦ by
    obtain ⟨hu, hle⟩ := srrqr_inv_l2_opNorm_le (hr_lt n).le (hΦ n).1 (hQR n)
    refine ⟨hu, hle.trans_eq ?_⟩
    congr 1
    ring
  have hInv : ∀ n : Fin d, IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n) :=
    fun n ↦ (hmode n).1
  refine ⟨hInv, ?_⟩
  have hbase := tensorDeim_training_error_le hr_pos G hΦ hInv
  have hprod :
      (∏ n : Fin d, Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)⁻¹) ≤
        ∏ n : Fin d, Real.sqrt (1 + 4 * (r n : ℝ) * ((N n : ℝ) - (r n : ℝ))) :=
    Finset.prod_le_prod₀ (fun n _ ↦ Matrix.spectralNorm_nonneg _) (fun n _ ↦ (hmode n).2)
  exact hbase.trans (mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg _))

/-- Existence form of Eq. (2.9): for any snapshot tensor `G` (`1 ≤ r n < N n`), there exist
top-`r_n` left singular bases `Φ n` and `f = 2` sRRQR sensor selections `σ n` satisfying
Eq. (2.9). -/
theorem exists_srrqr_tensorDeim_error_f_two {d : ℕ} {N r : Fin d → ℕ} {T : ℕ}
    (hr_pos : ∀ n : Fin d, 1 ≤ r n) (hr_lt : ∀ n : Fin d, r n < N n)
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ) :
    ∃ (Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ)
      (σ : (n : Fin d) → Fin (r n) ↪ Fin (N n)),
      (∀ n : Fin d, (spatialModeUnfold G n).IsTopLeftSingularBasis (r n) (Φ n) ∧
        IsUnit ((Matrix.colSelectMatrix (Fin (N n)) (σ n))ᵀ * Φ n)) ∧
      Matrix.frobeniusNorm
          (G - Matrix.multilinearContract (liftSpatialEndo (T := T) fun n ↦
            Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin (N n)) (σ n))) G) ≤
        (∏ n : Fin d, Real.sqrt (1 + 4 * (r n : ℝ) * ((N n : ℝ) - (r n : ℝ)))) *
          Real.sqrt (∑ n : Fin d, ∑ k ∈ Finset.Ico (r n) (N n),
            (Matrix.modeUnfold n.castSucc G).singularValue k ^ 2) := by
  have hexΦ : ∀ n : Fin d, ∃ Φn : Matrix (Fin (N n)) (Fin (r n)) ℝ,
      (spatialModeUnfold G n).IsTopLeftSingularBasis (r n) Φn := fun n ↦
    Matrix.exists_isTopLeftSingularBasis (spatialModeUnfold G n)
      (by simpa only [Fintype.card_fin] using (hr_lt n).le)
  let Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ := fun n ↦ (hexΦ n).choose
  have hΦ : ∀ n : Fin d, (spatialModeUnfold G n).IsTopLeftSingularBasis (r n) (Φ n) := fun n ↦
    (hexΦ n).choose_spec
  have hexS : ∀ n : Fin d, ∃ π Q R,
      IsStrongRankRevealingQR (Φ n)ᵀ (hr_lt n).le 2 π Q R := fun n ↦
    exists_strongRankRevealingQR_of_isOrthonormalCols (hr_lt n).le (hΦ n).1 (by norm_num)
  let π : (n : Fin d) → Equiv.Perm (Fin (N n)) := fun n ↦ (hexS n).choose
  let Q : (n : Fin d) → Matrix (Fin (r n)) (Fin (r n)) ℝ := fun n ↦ (hexS n).choose_spec.choose
  let R : (n : Fin d) → Matrix (Fin (r n)) (Fin (N n)) ℝ :=
    fun n ↦ (hexS n).choose_spec.choose_spec.choose
  have hQR : ∀ n : Fin d, IsStrongRankRevealingQR (Φ n)ᵀ (hr_lt n).le 2 (π n) (Q n) (R n) :=
    fun n ↦ (hexS n).choose_spec.choose_spec.choose_spec
  obtain ⟨hInv, hbound⟩ := tensorDeim_srrqr_f_two_error_le hr_pos hr_lt G hΦ hQR
  exact ⟨Φ, fun n ↦ Matrix.pivotedRowEmbed (hr_lt n).le (π n), fun n ↦ ⟨hΦ n, hInv n⟩, hbound⟩

end SRRQRError

/-! ### 3. Concrete Non-Degenerate Order-`(2 + 1)` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Primary rotated unit mode `(3/5, 4/5)` for the `2 × 2 × 2` non-vacuity witness. -/
noncomputable def witnessVec0 : Fin 2 → ℝ := ![3 / 5, 4 / 5]

/-- Definitional unfolding of `witnessVec0`. -/
theorem witnessVec0_def : witnessVec0 = ![3 / 5, 4 / 5] := by rfl

/-- Secondary orthogonal unit mode `(-4/5, 3/5)` for the `2 × 2 × 2` non-vacuity witness. -/
noncomputable def witnessVec1 : Fin 2 → ℝ := ![-4 / 5, 3 / 5]

/-- Definitional unfolding of `witnessVec1`. -/
theorem witnessVec1_def : witnessVec1 = ![-4 / 5, 3 / 5] := by rfl

private noncomputable def witnessU2 : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]

private noncomputable def witnessV42 : Matrix (Fin 4) (Fin 2) ℝ :=
  !![3 / 5, 0; 4 / 5, 0; 0, -4 / 5; 0, 3 / 5]

/-- Concrete rank-2 order-`(2 + 1)` snapshot tensor `(2 × 2 × 2)` combining two rotated
orthonormal modes with singular values `4` and `1`. -/
noncomputable def witnessTensor :
    ((k : Fin 3) → Fin (snapDims (fun _ : Fin 2 ↦ 2) 2 k)) → ℝ := fun idx ↦
  let i0 : Fin 2 := Fin.cast (by decide) (idx 0)
  let i1 : Fin 2 := Fin.cast (by decide) (idx 1)
  if (idx (Fin.last 2)).1 = 0 then 4 * witnessVec0 i0 * witnessVec0 i1
  else witnessVec1 i0 * witnessVec1 i1

/-- Definitional unfolding of `witnessTensor`. -/
theorem witnessTensor_def :
    witnessTensor = fun idx ↦
      let i0 : Fin 2 := Fin.cast (by decide) (idx 0)
      let i1 : Fin 2 := Fin.cast (by decide) (idx 1)
      if (idx (Fin.last 2)).1 = 0 then 4 * witnessVec0 i0 * witnessVec0 i1
      else witnessVec1 i0 * witnessVec1 i1 := by rfl

private lemma witness_snapDims_eq (j : Fin 3) : 2 = snapDims (fun _ : Fin 2 ↦ 2) 2 j := by
  fin_cases j <;> rfl

private def witnessColEquiv0 :
    ((j : {j : Fin 3 // j ≠ (0 : Fin 2).castSucc}) →
      Fin (snapDims (fun _ : Fin 2 ↦ 2) 2 j.1)) ≃ Fin 4 where
  toFun f := ⟨2 * (f ⟨Fin.last 2, by decide⟩).1 + (f ⟨1, by decide⟩).1, by
    have h1 : (f ⟨Fin.last 2, by decide⟩).1 < 2 :=
      (f ⟨Fin.last 2, by decide⟩).2.trans_eq (snapDims_last _ _)
    have h2 : (f ⟨1, by decide⟩).1 < 2 :=
      (f ⟨1, by decide⟩).2.trans_eq (snapDims_castSucc _ _ 1)
    omega⟩
  invFun k j :=
    if j.1.1 = 1 then
      Fin.cast (witness_snapDims_eq j.1) (⟨k.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
    else Fin.cast (witness_snapDims_eq j.1)
      (⟨k.1 / 2, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by have := k.2; omega)⟩ : Fin 2)
  left_inv f := by
    ext j
    have h1 : (f ⟨Fin.last 2, by decide⟩).1 < 2 :=
      (f ⟨Fin.last 2, by decide⟩).2.trans_eq (snapDims_last _ _)
    have h2 : (f ⟨1, by decide⟩).1 < 2 :=
      (f ⟨1, by decide⟩).2.trans_eq (snapDims_castSucc _ _ 1)
    rcases j with ⟨j, hj⟩
    fin_cases j
    · exact False.elim (hj rfl)
    · dsimp; omega
    · dsimp; omega
  right_inv k := by
    fin_cases k <;> rfl

private def witnessColEquiv1 :
    ((j : {j : Fin 3 // j ≠ (1 : Fin 2).castSucc}) →
      Fin (snapDims (fun _ : Fin 2 ↦ 2) 2 j.1)) ≃ Fin 4 where
  toFun f := ⟨2 * (f ⟨Fin.last 2, by decide⟩).1 + (f ⟨0, by decide⟩).1, by
    have h1 : (f ⟨Fin.last 2, by decide⟩).1 < 2 :=
      (f ⟨Fin.last 2, by decide⟩).2.trans_eq (snapDims_last _ _)
    have h2 : (f ⟨0, by decide⟩).1 < 2 :=
      (f ⟨0, by decide⟩).2.trans_eq (snapDims_castSucc _ _ 0)
    omega⟩
  invFun k j :=
    if j.1.1 = 0 then
      Fin.cast (witness_snapDims_eq j.1) (⟨k.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
    else Fin.cast (witness_snapDims_eq j.1)
      (⟨k.1 / 2, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by have := k.2; omega)⟩ : Fin 2)
  left_inv f := by
    ext j
    have h1 : (f ⟨Fin.last 2, by decide⟩).1 < 2 :=
      (f ⟨Fin.last 2, by decide⟩).2.trans_eq (snapDims_last _ _)
    have h2 : (f ⟨0, by decide⟩).1 < 2 :=
      (f ⟨0, by decide⟩).2.trans_eq (snapDims_castSucc _ _ 0)
    rcases j with ⟨j, hj⟩
    fin_cases j
    · dsimp; omega
    · exact False.elim (hj rfl)
    · dsimp; omega
  right_inv k := by
    fin_cases k <;> rfl

private lemma witnessSVD0_isOrderedThinSVD :
    let D : Matrix.CompactSVD 2 4 (min 2 4) := ⟨witnessU2, ![4, 1], witnessV42⟩
    D.IsOrderedThinSVD
      ((spatialModeUnfold witnessTensor 0).submatrix id witnessColEquiv0.symm) := by
  intro D
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, witnessU2, Matrix.mul_apply] <;> norm_num
  · rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, witnessV42, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · intro i
    fin_cases i <;> norm_num [D]
  · ext i k
    rw [Matrix.submatrix_apply, spatialModeUnfold_def, Matrix.submatrix_apply,
      Matrix.modeUnfold_apply, Matrix.CompactSVD.eval_apply]
    fin_cases i <;> fin_cases k <;>
      simp [D, witnessColEquiv0, witnessTensor_def, witnessVec0_def, witnessVec1_def,
        witnessU2, witnessV42, Nat.min_def] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      [norm_num [D]; norm_num [D]; norm_num at hij; norm_num [D]]

private lemma witnessSVD1_isOrderedThinSVD :
    let D : Matrix.CompactSVD 2 4 (min 2 4) := ⟨witnessU2, ![4, 1], witnessV42⟩
    D.IsOrderedThinSVD
      ((spatialModeUnfold witnessTensor 1).submatrix id witnessColEquiv1.symm) := by
  intro D
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, witnessU2, Matrix.mul_apply] <;> norm_num
  · rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, witnessV42, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · intro i
    fin_cases i <;> norm_num [D]
  · ext i k
    rw [Matrix.submatrix_apply, spatialModeUnfold_def, Matrix.submatrix_apply,
      Matrix.modeUnfold_apply, Matrix.CompactSVD.eval_apply]
    fin_cases i <;> fin_cases k <;>
      simp [D, witnessColEquiv1, witnessTensor_def, witnessVec0_def, witnessVec1_def,
        witnessU2, witnessV42, Nat.min_def] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      [norm_num [D]; norm_num [D]; norm_num at hij; norm_num [D]]

private lemma spectralNorm_one_by_one (c : ℝ) :
    Matrix.spectralNorm (Matrix.of fun (_ _ : Fin 1) ↦ c) = |c| := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_le_iff (abs_nonneg c)]
    intro x
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, toEuclideanLin,
      ofLp_toLpLin, toLin'_apply, mulVec, dotProduct, of_apply, Finset.sum_singleton, norm_mul,
      Real.norm_eq_abs, Finset.sum_const, Finset.card_singleton, one_smul, sq_abs]
    rw [Real.sqrt_sq (mul_nonneg (abs_nonneg _) (abs_nonneg _)), Real.sqrt_sq_eq_abs]
  · have hx := Matrix.norm_toEuclideanLin_le_spectralNorm
      (Matrix.of fun (_ _ : Fin 1) ↦ c) (WithLp.toLp 2 (fun _ ↦ 1))
    simp only [toEuclideanLin, toLpLin_toLp, toLin'_apply, EuclideanSpace.norm_eq,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, mulVec, dotProduct, of_apply,
      mul_one, Finset.sum_const, Finset.card_singleton, one_smul, Real.norm_eq_abs, sq_abs,
      norm_one, one_pow, Real.sqrt_one] at hx
    rwa [Real.sqrt_sq_eq_abs] at hx

open scoped Matrix.Norms.Frobenius in
private lemma witness_frobenius_sq_eq :
    let Φ : (n : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun i _ ↦ witnessVec0 i
    let π : (n : Fin 2) → Equiv.Perm (Fin 2) := fun _ ↦ Equiv.swap 0 1
    let σ : (n : Fin 2) → Fin 1 ↪ Fin 2 := fun n ↦ Matrix.pivotedRowEmbed (by decide : 1 ≤ 2) (π n)
    let P : (n : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin 2) (σ n))
    Matrix.frobeniusNorm (witnessTensor -
        Matrix.multilinearContract (liftSpatialEndo (T := 2) P) witnessTensor) ^ 2 =
      337 / 256 := by
  intro Φ π σ P
  have hσ0 : ∀ n : Fin 2, σ n 0 = 1 := fun _ ↦ by
    rw [Matrix.pivotedRowEmbed_apply]
    decide
  have hinv_mat : ∀ n : Fin 2,
      ((Matrix.colSelectMatrix (Fin 2) (σ n))ᵀ * Φ n)⁻¹ = Matrix.of fun _ _ ↦ (5 / 4 : ℝ) := by
    intro n
    have hmat : (Matrix.colSelectMatrix (Fin 2) (σ n))ᵀ * Φ n =
        Matrix.of fun _ _ ↦ (4 / 5 : ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp [Φ, witnessVec0, Matrix.mul_apply, Matrix.colSelectMatrix_apply, hσ0 n]
    apply Matrix.inv_eq_right_inv
    rw [hmat]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hP : ∀ n : Fin 2, P n =
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ j.1 = 1 then (3 / 4 : ℝ)
        else if i.1 = 1 ∧ j.1 = 1 then 1 else 0 := fun n ↦ by
    rw [show P n = Φ n * ((Matrix.colSelectMatrix (Fin 2) (σ n))ᵀ * Φ n)⁻¹ *
        (Matrix.colSelectMatrix (Fin 2) (σ n))ᵀ from Matrix.deimProj_def _ _]
    rw [hinv_mat n]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.colSelectMatrix_apply, Fin.sum_univ_one, hσ0 n, Φ, witnessVec0]; norm_num)
  have hPu0 : ∀ n : Fin 2, P n *ᵥ witnessVec0 = witnessVec0 := fun n ↦ by
    ext i; fin_cases i <;> simp [hP, Matrix.mulVec, dotProduct, witnessVec0]; norm_num
  have hPu1 : ∀ n : Fin 2, P n *ᵥ witnessVec1 = (3 / 4 : ℝ) • witnessVec0 := fun n ↦ by
    ext i; fin_cases i <;> simp [hP, Matrix.mulVec, dotProduct, witnessVec0, witnessVec1]; norm_num
  let M : Matrix ((n : Fin 2) → Fin 2) (Fin 2) ℝ :=
    (1 - Matrix.modeKronOp P) * snapshotMatrix witnessTensor
  rw [frobeniusNorm_sub_spatialContract_eq P witnessTensor, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul]
  let v0 : (n : Fin 2) → Fin 2 → ℝ := fun _ ↦ witnessVec0
  let v1 : (n : Fin 2) → Fin 2 → ℝ := fun _ ↦ witnessVec1
  have hs0 : ∀ (y : Fin 2 → Fin 2) (t : Fin 2),
      Fin.cast (by decide : snapDims (fun _ : Fin 2 ↦ 2) 2 0 = 2) (snocIndex y t 0) = y 0 :=
    fun y t ↦ Fin.ext (by rw [Fin.val_cast, ← Fin.castSucc_zero, snocIndex_castSucc, Fin.val_cast])
  have hs1 : ∀ (y : Fin 2 → Fin 2) (t : Fin 2),
      Fin.cast (by decide : snapDims (fun _ : Fin 2 ↦ 2) 2 1 = 2) (snocIndex y t 1) = y 1 :=
    fun y t ↦ Fin.ext (by rw [Fin.val_cast, ← Fin.castSucc_one, snocIndex_castSucc, Fin.val_cast])
  have hsl : ∀ (y : Fin 2 → Fin 2) (t : Fin 2),
      (snocIndex y t (Fin.last 2)).1 = t.1 :=
    fun y t ↦ by rw [snocIndex_last, Fin.val_cast]
  have hcol0 : ∀ x : Fin 2 → Fin 2, M x 0 = 0 := fun x ↦ by
    have hsnap0 : (fun y ↦ snapshotMatrix witnessTensor y 0) = (4 : ℝ) • Matrix.outerProd v0 := by
      ext y
      simp only [snapshotMatrix_apply, witnessTensor_def, Pi.smul_apply, smul_eq_mul,
        Matrix.outerProd_apply, Fin.prod_univ_two, v0]
      rw [hsl, hs0, hs1]
      simp only [Fin.val_zero, ↓reduceIte]
      ring
    have hmv : M x 0 =
        ((1 - Matrix.modeKronOp P) *ᵥ fun y ↦ snapshotMatrix witnessTensor y 0) x := by
      simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmv, hsnap0, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.modeKronOp_mulVec, Matrix.multilinearContract_outerProd]
    have heq : (fun n ↦ P n *ᵥ v0 n) = v0 := funext fun n ↦ hPu0 n
    rw [heq, sub_self, Pi.smul_apply, Pi.zero_apply, smul_zero]
  have hcol1 : ∀ x : Fin 2 → Fin 2, M x 1 =
      Matrix.outerProd v1 x - (9 / 16 : ℝ) * Matrix.outerProd v0 x := fun x ↦ by
    have hsnap1 : (fun y ↦ snapshotMatrix witnessTensor y 1) = Matrix.outerProd v1 := by
      ext y
      simp only [snapshotMatrix_apply, witnessTensor_def, Matrix.outerProd_apply,
        Fin.prod_univ_two, v1]
      rw [hsl, hs0, hs1]
      simp
    have hmv : M x 1 =
        ((1 - Matrix.modeKronOp P) *ᵥ fun y ↦ snapshotMatrix witnessTensor y 1) x := by
      simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmv, hsnap1, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.modeKronOp_mulVec,
      Matrix.multilinearContract_outerProd]
    have heq : (fun n ↦ P n *ᵥ v1 n) = fun n ↦ (3 / 4 : ℝ) • v0 n := funext fun n ↦ hPu1 n
    rw [heq, Pi.sub_apply]
    simp only [Matrix.outerProd_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_two]
    ring
  change (∑ x : Fin 2 → Fin 2, ∑ j : Fin 2, M x j * M x j) = 337 / 256
  simp only [Fin.sum_univ_two, hcol0, mul_zero, zero_add, hcol1]
  let e2 : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p n ↦ if n = 0 then p.1 else p.2
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun n ↦ by fin_cases n <;> rfl }
  let g : (Fin 2 → Fin 2) → ℝ := fun x ↦
    (Matrix.outerProd v1 x - 9 / 16 * Matrix.outerProd v0 x) *
      (Matrix.outerProd v1 x - 9 / 16 * Matrix.outerProd v0 x)
  change (∑ x : Fin 2 → Fin 2, g x) = 337 / 256
  rw [← Fintype.sum_equiv e2 (fun p ↦ g (e2 p)) g (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [g, e2, v0, v1, Matrix.outerProd_apply, Fin.prod_univ_two, Fin.sum_univ_two]
  norm_num [witnessVec0, witnessVec1]

/-- **Concrete non-degenerate order-`(2+1)` non-vacuity and sharpness witness**:
on `d = 2`, `N = fun _ ↦ 2`, `r = fun _ ↦ 1`, `T = 2` with rank-2 rotated orthogonal snapshot modes
`(3/5, 4/5)` (singular value `4`) and `(-4/5, 3/5)` (singular value `1`), CPQR and `f = 2` sRRQR
select sensor `1` in each mode, giving genuine non-orthogonal projectors with
`‖(S_nᵀ Φ_n)⁻¹‖_2 = 5/4`, exact reconstruction error `√337 / 16 > 0`, Theorem 1 bound `(25/16) √2`,
and Eq. (2.9) `f = 2` bound `5 √2`. -/
theorem theorem_1_non_degenerate_witness_fin_two :
    let Φ : (n : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun i _ ↦ witnessVec0 i
    let π : (n : Fin 2) → Equiv.Perm (Fin 2) := fun _ ↦ Equiv.swap 0 1
    let σ : (n : Fin 2) → Fin 1 ↪ Fin 2 := fun n ↦ Matrix.pivotedRowEmbed (by decide : 1 ≤ 2) (π n)
    let P : (n : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun n ↦ Matrix.deimProj (Φ n) (Matrix.colSelectMatrix (Fin 2) (σ n))
    (∀ n : Fin 2, (spatialModeUnfold witnessTensor n).IsTopLeftSingularBasis 1 (Φ n)) ∧
      (∀ n : Fin 2, IsUnit ((Matrix.colSelectMatrix (Fin 2) (σ n))ᵀ * Φ n)) ∧
      (∀ n : Fin 2, Matrix.spectralNorm
        ((Matrix.colSelectMatrix (Fin 2) (σ n))ᵀ * Φ n)⁻¹ = 5 / 4) ∧
      Matrix.frobeniusNorm
          (witnessTensor - Matrix.multilinearContract (liftSpatialEndo (T := 2) P) witnessTensor) =
        Real.sqrt 337 / 16 ∧
      (0 : ℝ) < Real.sqrt 337 / 16 ∧
      Real.sqrt 337 / 16 < (25 / 16) * Real.sqrt 2 ∧
      (25 / 16) * Real.sqrt 2 < 5 * Real.sqrt 2 ∧
      Real.sqrt (∑ n : Fin 2, ∑ k ∈ Finset.Ico 1 2,
        (Matrix.modeUnfold n.castSucc witnessTensor).singularValue k ^ 2) = Real.sqrt 2 := by
  intro Φ π σ P
  have htop : ∀ n : Fin 2,
      (spatialModeUnfold witnessTensor n).IsTopLeftSingularBasis 1 (Φ n) := fun n ↦ by
    fin_cases n
    · change (spatialModeUnfold witnessTensor 0).IsTopLeftSingularBasis 1 (Φ 0)
      have hsub :=
        witnessSVD0_isOrderedThinSVD.isTopLeftSingularBasis_submatrix (n := 1) (by decide)
      have hcol := isTopLeftSingularBasis_of_submatrix_col witnessColEquiv0 hsub
      have hU : witnessU2.submatrix id (Fin.castLE (by decide : 1 ≤ min 2 4)) = Φ 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [witnessU2, Φ, witnessVec0]
      rwa [hU] at hcol
    · change (spatialModeUnfold witnessTensor 1).IsTopLeftSingularBasis 1 (Φ 1)
      have hsub :=
        witnessSVD1_isOrderedThinSVD.isTopLeftSingularBasis_submatrix (n := 1) (by decide)
      have hcol := isTopLeftSingularBasis_of_submatrix_col witnessColEquiv1 hsub
      have hU : witnessU2.submatrix id (Fin.castLE (by decide : 1 ≤ min 2 4)) = Φ 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [witnessU2, Φ, witnessVec0]
      rwa [hU] at hcol
  have hQR : ∀ n : Fin 2, ∃ (Q : Matrix (Fin 1) (Fin 1) ℝ) (R : Matrix (Fin 1) (Fin 2) ℝ),
      (Φ n)ᵀ.IsColPivotedQR (π n) Q R := fun _ ↦ by
    refine ⟨1, Matrix.of fun _ j ↦ if j.1 = 0 then (4 / 5 : ℝ) else (3 / 5 : ℝ),
      Matrix.isColPivotedQR_iff.mpr ⟨Submonoid.one_mem _, ?_, ?_, ?_, ?_⟩⟩
    · rw [Matrix.isUpperTrapezoidal_iff]; intro i j hij; fin_cases i; norm_num at hij
    · intro i j hij; fin_cases i; fin_cases j <;> [norm_num; norm_num at hij]
    · ext i j; fin_cases i; fin_cases j <;> simp [Φ, π, witnessVec0, Function.swap]
    · intro i j k hij hjk
      fin_cases i; fin_cases j <;> [fin_cases k <;> norm_num; norm_num at hij]
  have hInv : ∀ n : Fin 2, IsUnit ((Matrix.colSelectMatrix (Fin 2) (σ n))ᵀ * Φ n) := fun n ↦
    let ⟨_, _, hq⟩ := hQR n
    isUnit_transpose_colSelectMatrix_mul_pivotedRowEmbed_of_isOrthonormalCols
      (by decide) (htop n).1 hq
  have hinv_mat : ∀ n : Fin 2,
      ((Matrix.colSelectMatrix (Fin 2) (σ n))ᵀ * Φ n)⁻¹ = Matrix.of fun _ _ ↦ (5 / 4 : ℝ) := by
    intro n
    have hmat : (Matrix.colSelectMatrix (Fin 2) (σ n))ᵀ * Φ n =
        Matrix.of fun _ _ ↦ (4 / 5 : ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp [σ, π, Φ, witnessVec0, Matrix.mul_apply, colSelectMatrix_eq_deimSelectionMatrix,
        Matrix.deimSelectionMatrix_apply]
    apply Matrix.inv_eq_right_inv
    rw [hmat]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hnorm : ∀ n : Fin 2,
      Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin 2) (σ n))ᵀ * Φ n)⁻¹ = 5 / 4 := fun n ↦ by
    rw [hinv_mat n, spectralNorm_one_by_one]
    norm_num
  have hfrob :
      Matrix.frobeniusNorm
          (witnessTensor - Matrix.multilinearContract (liftSpatialEndo (T := 2) P) witnessTensor) =
        Real.sqrt 337 / 16 := by
    have hsq := witness_frobenius_sq_eq
    have hs : Real.sqrt (337 / 256) = Real.sqrt 337 / 16 := by
      rw [Real.sqrt_div (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [← hs]
    exact (sq_eq_sq₀ (Matrix.frobeniusNorm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hsq.trans (Real.sq_sqrt (by norm_num)).symm)
  have htail_sv : Real.sqrt (∑ n : Fin 2, ∑ k ∈ Finset.Ico 1 2,
      (Matrix.modeUnfold n.castSucc witnessTensor).singularValue k ^ 2) = Real.sqrt 2 := by
    have hsv1 : ∀ n : Fin 2, (Matrix.modeUnfold n.castSucc witnessTensor).singularValue 1 = 1 := by
      intro n
      rw [← spatialModeUnfold_singularValue witnessTensor n 1]
      fin_cases n
      · dsimp
        have heq : ((spatialModeUnfold witnessTensor 0).submatrix id
              witnessColEquiv0.symm).singularValue 1 =
            (spatialModeUnfold witnessTensor 0).singularValue 1 := by
          rw [Matrix.singularValue_def, Matrix.singularValue_def]
          exact congrArg (fun f ↦ f 1)
            (Matrix.singularValues_toEuclideanLin_submatrix_equiv
              (spatialModeUnfold witnessTensor 0) (Equiv.refl _) witnessColEquiv0.symm)
        rw [← heq, Matrix.singularValue_def]
        simpa using witnessSVD0_isOrderedThinSVD.singularValues_eq ⟨1, by decide⟩ |>.symm
      · dsimp
        have heq : ((spatialModeUnfold witnessTensor 1).submatrix id
              witnessColEquiv1.symm).singularValue 1 =
            (spatialModeUnfold witnessTensor 1).singularValue 1 := by
          rw [Matrix.singularValue_def, Matrix.singularValue_def]
          exact congrArg (fun f ↦ f 1)
            (Matrix.singularValues_toEuclideanLin_submatrix_equiv
              (spatialModeUnfold witnessTensor 1) (Equiv.refl _) witnessColEquiv1.symm)
        rw [← heq, Matrix.singularValue_def]
        simpa using witnessSVD1_isOrderedThinSVD.singularValues_eq ⟨1, by decide⟩ |>.symm
    have hsum : (∑ n : Fin 2, ∑ k ∈ Finset.Ico 1 2,
        (Matrix.modeUnfold n.castSucc witnessTensor).singularValue k ^ 2) = 2 := by
      have hterm : ∀ n : Fin 2, (∑ k ∈ Finset.Ico 1 2,
          (Matrix.modeUnfold n.castSucc witnessTensor).singularValue k ^ 2) = 1 := fun n ↦ by
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton, hsv1 n, one_pow]
      rw [Fin.sum_univ_two, hterm 0, hterm 1]
      norm_num
    rw [hsum]
  have hpos : (0 : ℝ) < Real.sqrt 337 / 16 := by positivity
  have hlt1 : Real.sqrt 337 / 16 < (25 / 16) * Real.sqrt 2 := by
    have hsq1 : (Real.sqrt 337 / 16) ^ 2 < ((25 / 16) * Real.sqrt 2) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 337, Real.sqrt_nonneg 2]
  have hlt2 : (25 / 16 : ℝ) * Real.sqrt 2 < 5 * Real.sqrt 2 := by
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    nlinarith
  exact ⟨htop, hInv, hnorm, hfrob, hpos, hlt1, hlt2, htail_sv⟩

/-- **Hypothesis sharpness witness (`r n = 0` boundary)**: the `1 ≤ r n` assumption cannot be
dropped from Eq. (2.8) or Theorem 1 (`tensorDeim_test_frobenius_error_le`), because at `r = 0`
and `F = 1`, the amplification factor vanishes (`∏ ‖(0 : Matrix (Fin 0) (Fin 0) ℝ)⁻¹‖_2 = 0`)
while the tensor reconstruction error equals `1`. -/
theorem tensorDeim_rank_zero_boundary_witness :
    let Φ : (n : Fin 1) → Matrix (Fin 1) (Fin 0) ℝ := fun _ ↦ 0
    let σ : (n : Fin 1) → Fin 0 ↪ Fin 1 := fun _ ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
    let F : ((n : Fin 1) → Fin 1) → ℝ := fun _ ↦ 1
    (∀ n : Fin 1, (Φ n).IsOrthonormalCols) ∧
      (∀ n : Fin 1, IsUnit ((Matrix.colSelectMatrix (Fin 1) (σ n))ᵀ * Φ n)) ∧
      (∏ n : Fin 1, Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin 1) (σ n))ᵀ * Φ n)⁻¹) *
          Matrix.frobeniusNorm (F - Matrix.multilinearContract (fun n ↦ Φ n * (Φ n)ᵀ) F) <
        Matrix.frobeniusNorm (F - tensorDeimRecon Φ σ (tensorDeimCompressed F σ)) := by
  intro Φ σ F
  refine ⟨fun _ ↦ ?_, fun _ ↦ isUnit_of_subsingleton _, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]; ext i; exact Fin.elim0 i
  · have hzero : Matrix.spectralNorm ((Matrix.colSelectMatrix (Fin 1) (σ 0))ᵀ * Φ 0)⁻¹ = 0 :=
      (Matrix.spectralNorm_eq_zero_iff _).mpr (Subsingleton.elim _ _)
    have h1 : Matrix.frobeniusNorm (F - tensorDeimRecon Φ σ (tensorDeimCompressed F σ)) = 1 := by
      have hsq : Matrix.frobeniusNorm
            (F - tensorDeimRecon Φ σ (tensorDeimCompressed F σ)) ^ 2 = 1 := by
        rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
        let e1 : Unit ≃ ((n : Fin 1) → Fin 1) :=
          ⟨fun _ _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun x ↦ funext fun n ↦ Fin.ext (by omega)⟩
        let g : ((n : Fin 1) → Fin 1) → ℝ := fun i ↦
          (F - tensorDeimRecon Φ σ (tensorDeimCompressed F σ)) i *
            (F - tensorDeimRecon Φ σ (tensorDeimCompressed F σ)) i
        change (∑ i : (n : Fin 1) → Fin 1, g i) = 1
        rw [← Fintype.sum_equiv e1 (fun u ↦ g (e1 u)) g (fun _ ↦ rfl)]
        simp [g, F, tensorDeimRecon_def, Matrix.multilinearContract_apply]
      nlinarith [Matrix.frobeniusNorm_nonneg
        (F - tensorDeimRecon Φ σ (tensorDeimCompressed F σ))]
    simp only [Fin.prod_univ_one]
    rw [hzero, zero_mul, h1]
    norm_num

end Witnesses

end Papers.arxiv_2208_09875
