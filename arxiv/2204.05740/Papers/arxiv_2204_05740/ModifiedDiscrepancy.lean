module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mach, Lothar Reichel, and Marc Van
   Barel, "Adaptive cross approximation for Tikhonov regularization in general form",
   arXiv:2204.05740 (v1), https://arxiv.org/abs/2204.05740 (2022-04-12). Original paper copyright
   (c) 2022 Thomas Mach, Lothar Reichel, and Marc Van Barel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2204_05740.DiscrepancyPrinciple
public import Papers.arxiv_2204_05740.SkinnyQRReduction

/-!
# Modified Discrepancy Principle for ACA Skinny QR Approximations

Formalization of Section 3.2 of Thomas Mach, Lothar Reichel, and Marc Van Barel,
*Adaptive cross approximation for Tikhonov regularization in general form*, `arXiv:2204.05740v1`:
projection invariance of general-form Tikhonov regularization onto the ACA column space
`\mathcal{R}(M_k) = \mathcal{R}(Q_c)`, reduced discrepancy norm identities, and existence and
uniqueness of the regularization parameter `μ > 0` for the modified discrepancy principle in both
the full-space, general-form subspace (allowing singular `R_L`), and standard-form reduced
settings. All results are proved under standard Lean axioms.

## Main declarations

- **Column-space projector absorption and Tikhonov invariance**:
  `Papers.arxiv_2204_05740.transpose_mul_acaColProj_eq`,
  `Papers.arxiv_2204_05740.acaTikhonovSol_acaColProj_eq`.
- **Full-space modified discrepancy solvability**:
  `Papers.arxiv_2204_05740.existsUnique_modifiedDiscrepancy_acaTikhonovSol`.
- **Subspace and standard-form reduced discrepancy residual identities and solvability**:
  `Papers.arxiv_2204_05740.norm_acaReducedSubspaceSol_sub_acaColProj_eq`,
  `Papers.arxiv_2204_05740.norm_subspaceSol_sub_acaColProj_eq`,
  `Papers.arxiv_2204_05740.existsUnique_modifiedDiscrepancy_acaReducedSubspaceSol`,
  `Papers.arxiv_2204_05740.existsUnique_modifiedDiscrepancy_acaSubspaceSol`.

## Source correspondence

- `paper15.tex`, Section 3.2 (, `\eqref{discr2}`,
  lines 496–520):
  - Projector absorption and invariance under `Q_c Q_cᵀ`:
    `Papers.arxiv_2204_05740.transpose_mul_acaColProj_eq`,
    `Papers.arxiv_2204_05740.acaTikhonovSol_acaColProj_eq`.
  - Unique solvability of the modified discrepancy equation `\eqref{discr2}` for the full-space
    ACA Tikhonov solution:
    `Papers.arxiv_2204_05740.existsUnique_modifiedDiscrepancy_acaTikhonovSol`.
  - Compressed residual norm identities and unique solvability of `\eqref{discr2}` for both the
    general-form subspace solution (`\eqref{tikhonov4}`, without assuming `R_L` nonsingular) and
    the standard-form reduced solution (`\eqref{reduced}`, when `R_L` is nonsingular):
    `Papers.arxiv_2204_05740.norm_acaReducedSubspaceSol_sub_acaColProj_eq`,
    `Papers.arxiv_2204_05740.norm_subspaceSol_sub_acaColProj_eq`,
    `Papers.arxiv_2204_05740.existsUnique_modifiedDiscrepancy_acaReducedSubspaceSol`,
    `Papers.arxiv_2204_05740.existsUnique_modifiedDiscrepancy_acaSubspaceSol`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05740

open Matrix
open scoped InnerProductSpace Matrix

section Helpers

private lemma transpose_mul_self_of_isUnitaryCols {m ι : Type*} [Fintype m] [DecidableEq ι]
    {Q : Matrix m ι ℝ} (hQ : Q.IsUnitaryCols) : Qᵀ * Q = 1 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ

private lemma norm_one_sub_mul_pinv_eq_residual {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (g : EuclideanSpace ℝ m) :
    ‖(1 - A * A.pinv).toEuclideanLin g‖ = ‖A.toEuclideanLin (A.pinv.toEuclideanLin g) - g‖ := by
  have hvec : A.toEuclideanLin (A.pinv.toEuclideanLin g) - g =
      -((1 - A * A.pinv).toEuclideanLin g) := by
    simp only [map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
      ← LinearMap.comp_apply, ← toLpLin_mul_same]; abel
  rw [hvec, norm_neg]

end Helpers

/-! ### Modified discrepancy principle for ACA skinny QR approximations -/

section ModifiedDiscrepancy

/-- **Right-absorption of the column projector `acaColProj`**: when
`M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` and `Q_c.IsUnitaryCols`, `M_kᵀ * acaColProj Q_c = M_kᵀ`. -/
theorem transpose_mul_acaColProj_eq {m n : Type*} [Fintype m] {k : ℕ}
    {M_k : Matrix m n ℝ} {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ}
    {R_c R_r : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ) (hQc : Q_c.IsUnitaryCols) :
    M_kᵀ * acaColProj Q_c = M_kᵀ := by
  have hMk' : M_k = Q_c * (R_c * R_rᵀ * Q_rᵀ) := by simp only [hMk, Matrix.mul_assoc]
  rw [hMk', transpose_mul, acaColProj_def, Matrix.mul_assoc _ Q_cᵀ (Q_c * Q_cᵀ),
    ← Matrix.mul_assoc Q_cᵀ Q_c Q_cᵀ, transpose_mul_self_of_isUnitaryCols hQc, Matrix.one_mul]

/-- **Invariance of `acaTikhonovSol` under `acaColProj` projection of `g`**: when
`M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` and `Q_c.IsUnitaryCols`, replacing `g` by `(acaColProj Q_c) g`
leaves `acaTikhonovSol M_k L g μ` unchanged for every `μ : ℝ`. -/
theorem acaTikhonovSol_acaColProj_eq {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype n] [DecidableEq n] {k : ℕ}
    {M_k : Matrix m n ℝ} {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ}
    {R_c R_r : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ) (hQc : Q_c.IsUnitaryCols)
    (L : Matrix p n ℝ) (g : EuclideanSpace ℝ m) (μ : ℝ) :
    acaTikhonovSol M_k L ((acaColProj Q_c).toEuclideanLin g) μ = acaTikhonovSol M_k L g μ := by
  rw [acaTikhonovSol_def, acaTikhonovSol_def, toEuclideanLin, ← LinearMap.comp_apply,
    ← toLpLin_mul_same, Matrix.mul_assoc, transpose_mul_acaColProj_eq hMk hQc]

/-- **Modified discrepancy solvability for `acaTikhonovSol`**: when
`M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` with `Q_c.IsUnitaryCols`, `Q_r.IsUnitaryCols`, `IsUnit R_c`,
`IsUnit R_r`, and `HasJointTrivialKernel M_k L`, if `0 < η * δ` and
`η * δ < ‖M_k z - (acaColProj Q_c) g‖` for every `z ∈ ker L`, there exists a unique `μ > 0`
solving `‖M_k (acaTikhonovSol M_k L g μ) - (acaColProj Q_c) g‖ = η * δ`. -/
theorem existsUnique_modifiedDiscrepancy_acaTikhonovSol {m n p : Type*}
    [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n] {k : ℕ}
    {M_k : Matrix m n ℝ} {L : Matrix p n ℝ}
    {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ}
    {R_c R_r : Matrix (Fin k) (Fin k) ℝ}
    {g : EuclideanSpace ℝ m} {η δ : ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols)
    (hRc : IsUnit R_c) (hRr : IsUnit R_r)
    (hker : HasJointTrivialKernel M_k L) (hpos : 0 < η * δ)
    (hhigh : ∀ z : EuclideanSpace ℝ n, L.toEuclideanLin z = 0 →
      η * δ < ‖M_k.toEuclideanLin z - (acaColProj Q_c).toEuclideanLin g‖) :
    ∃! μ : ℝ, 0 < μ ∧
      ‖M_k.toEuclideanLin (acaTikhonovSol M_k L g μ) -
        (acaColProj Q_c).toEuclideanLin g‖ = η * δ := by
  let gProj : EuclideanSpace ℝ m := (acaColProj Q_c).toEuclideanLin g
  obtain ⟨x₀, hx₀⟩ := acaColProj_toEuclideanLin_mem_range hMk hQc hQr hRc hRr g
  have hlow : ‖(1 - M_k * M_k.pinv).toEuclideanLin gProj‖ < η * δ := by
    have hle := isLeastSquaresSol_pinv M_k gProj x₀
    rw [hx₀, sub_self, norm_zero] at hle
    have hzero : ‖(1 - M_k * M_k.pinv).toEuclideanLin gProj‖ = 0 := by
      rw [norm_one_sub_mul_pinv_eq_residual]
      exact le_antisymm hle (norm_nonneg _)
    rwa [hzero]
  have hex := existsUnique_discrepancy_acaTikhonovSol hker hlow hhigh
  simpa only [gProj, acaTikhonovSol_acaColProj_eq hMk hQc L g] using hex

/-- **Modified discrepancy residual norm for `acaReducedSubspaceSol`**: when
`M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` with `Q_c.IsUnitaryCols` and `Q_r.IsUnitaryCols`, the projected
discrepancy norm of `acaReducedSubspaceSol` equals the `k`-dimensional standard-form residual norm
`‖(R_c * R_rᵀ * R_L⁻¹) (acaReducedStdSol R_c R_r R_L Q_c g μ) - Q_cᵀ g‖`. -/
theorem norm_acaReducedSubspaceSol_sub_acaColProj_eq {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    {M_k : Matrix m n ℝ} {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ}
    {R_c R_r : Matrix (Fin k) (Fin k) ℝ} (R_L : Matrix (Fin k) (Fin k) ℝ)
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols)
    (g : EuclideanSpace ℝ m) (μ : ℝ) :
    ‖M_k.toEuclideanLin (acaReducedSubspaceSol Q_r R_c R_r R_L Q_c g μ) -
        (acaColProj Q_c).toEuclideanLin g‖ =
      ‖(R_c * R_rᵀ * R_L⁻¹).toEuclideanLin (acaReducedStdSol R_c R_r R_L Q_c g μ) -
        Q_cᵀ.toEuclideanLin g‖ := by
  rw [acaReducedSubspaceSol_def, norm_subspace_sub_acaColProj_eq hMk hQc hQr,
    toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

/-- **Modified discrepancy residual norm for the subspace solution `Q_r y_μ`**: when
`M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` and `L * Q_r = Q_L * R_L` with `Q_c, Q_r, Q_L` having orthonormal
columns, `IsUnit R_L`, and `0 < μ`, the projected discrepancy norm of
`Q_r (acaTikhonovSol (M_k * Q_r) (L * Q_r) g μ)` equals the `k`-dimensional standard-form residual
norm `‖(R_c * R_rᵀ * R_L⁻¹) (acaReducedStdSol R_c R_r R_L Q_c g μ) - Q_cᵀ g‖`. -/
theorem norm_subspaceSol_sub_acaColProj_eq {m n p : Type*}
    [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n] {k : ℕ}
    {M_k : Matrix m n ℝ} {L : Matrix p n ℝ}
    {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ} {Q_L : Matrix p (Fin k) ℝ}
    {R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ) (hLQ : L * Q_r = Q_L * R_L)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols) (hQL : Q_L.IsUnitaryCols)
    (hRL : IsUnit R_L) (g : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 < μ) :
    ‖M_k.toEuclideanLin (Q_r.toEuclideanLin (acaTikhonovSol (M_k * Q_r) (L * Q_r) g μ)) -
        (acaColProj Q_c).toEuclideanLin g‖ =
      ‖(R_c * R_rᵀ * R_L⁻¹).toEuclideanLin (acaReducedStdSol R_c R_r R_L Q_c g μ) -
        Q_cᵀ.toEuclideanLin g‖ := by
  rw [← inv_toEuclideanLin_acaReducedStdSol_eq_subspace hMk hLQ hQc hQr hQL hRL g hμ,
    ← acaReducedSubspaceSol_def,
    norm_acaReducedSubspaceSol_sub_acaColProj_eq R_L hMk hQc hQr g μ]

/-- **Modified discrepancy solvability for the subspace-reduced solution `acaReducedSubspaceSol`**:
when `M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` with `Q_c.IsUnitaryCols`, `Q_r.IsUnitaryCols`, `IsUnit R_c`,
`IsUnit R_r`, `IsUnit R_L`, and `0 < η * δ < ‖Q_cᵀ g‖`, there exists a unique `μ > 0` solving
`‖M_k (acaReducedSubspaceSol Q_r R_c R_r R_L Q_c g μ) - (acaColProj Q_c) g‖ = η * δ`. -/
theorem existsUnique_modifiedDiscrepancy_acaReducedSubspaceSol {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
    {M_k : Matrix m n ℝ} {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ}
    {R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols)
    (hRc : IsUnit R_c) (hRr : IsUnit R_r) (hRL : IsUnit R_L)
    {g : EuclideanSpace ℝ m} {η δ : ℝ}
    (hlow : 0 < η * δ) (hhigh : η * δ < ‖Q_cᵀ.toEuclideanLin g‖) :
    ∃! μ : ℝ, 0 < μ ∧
      ‖M_k.toEuclideanLin (acaReducedSubspaceSol Q_r R_c R_r R_L Q_c g μ) -
        (acaColProj Q_c).toEuclideanLin g‖ = η * δ := by
  let A_red : Matrix (Fin k) (Fin k) ℝ := R_c * R_rᵀ * R_L⁻¹
  let b_red : EuclideanSpace ℝ (Fin k) := Q_cᵀ.toEuclideanLin g
  have hRrT : IsUnit R_rᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]; exact hRr
  have hRL_inv : IsUnit R_L⁻¹ := by
    rw [isUnit_iff_isUnit_det, det_nonsing_inv, Ring.inverse_eq_inv', isUnit_iff_ne_zero]
    exact inv_ne_zero (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hRL))
  have hA_unit : IsUnit A_red := (hRc.mul hRrT).mul hRL_inv
  have hA_det : IsUnit A_red.det := (isUnit_iff_isUnit_det _).mp hA_unit
  have hlow_red : ‖(1 - A_red * A_red.pinv).toEuclideanLin b_red‖ < η * δ := by
    rw [IsUnit.pinv_eq_inv hA_unit, mul_nonsing_inv _ hA_det, sub_self, map_zero,
      LinearMap.zero_apply, norm_zero]
    exact hlow
  have hex := existsUnique_discrepancy_acaTikhonovSol_one (A := A_red) (g := b_red) hlow_red hhigh
  have hsol_eq : ∀ μ : ℝ,
      ‖M_k.toEuclideanLin (acaReducedSubspaceSol Q_r R_c R_r R_L Q_c g μ) -
          (acaColProj Q_c).toEuclideanLin g‖ =
        ‖A_red.toEuclideanLin (acaTikhonovSol A_red (1 : Matrix (Fin k) (Fin k) ℝ) b_red μ) -
          b_red‖ := fun μ ↦ by
    rw [norm_acaReducedSubspaceSol_sub_acaColProj_eq R_L hMk hQc hQr g μ,
      acaTikhonovSol_one_eq_tikhonovMatrix, ← acaReducedStdSol_def]
  simpa only [hsol_eq] using hex

/-- **General-form subspace modified discrepancy solvability (allowing singular `R_L`)**: when
`M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` and `L * Q_r = Q_L * R_L` with `Q_c.IsUnitaryCols`,
`Q_r.IsUnitaryCols`, `Q_L.IsUnitaryCols`, `IsUnit R_c`, and `IsUnit R_r`, if `0 < η * δ` and
`η * δ < ‖(R_c * R_rᵀ) z - Q_cᵀ g‖` for every `z ∈ ker R_L`, then there exists a unique `μ > 0`
solving `‖M_k (Q_r (acaTikhonovSol (M_k * Q_r) (L * Q_r) g μ)) - (acaColProj Q_c) g‖ = η * δ`. -/
theorem existsUnique_modifiedDiscrepancy_acaSubspaceSol {m n p : Type*}
    [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n] {k : ℕ}
    {M_k : Matrix m n ℝ} {L : Matrix p n ℝ}
    {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ} {Q_L : Matrix p (Fin k) ℝ}
    {R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ) (hLQ : L * Q_r = Q_L * R_L)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols) (hQL : Q_L.IsUnitaryCols)
    (hRc : IsUnit R_c) (hRr : IsUnit R_r)
    {g : EuclideanSpace ℝ m} {η δ : ℝ}
    (hlow : 0 < η * δ)
    (hhigh : ∀ z : EuclideanSpace ℝ (Fin k), R_L.toEuclideanLin z = 0 →
      η * δ < ‖(R_c * R_rᵀ).toEuclideanLin z - Q_cᵀ.toEuclideanLin g‖) :
    ∃! μ : ℝ, 0 < μ ∧
      ‖M_k.toEuclideanLin (Q_r.toEuclideanLin (acaTikhonovSol (M_k * Q_r) (L * Q_r) g μ)) -
        (acaColProj Q_c).toEuclideanLin g‖ = η * δ := by
  let A_comp : Matrix (Fin k) (Fin k) ℝ := R_c * R_rᵀ
  let b_comp : EuclideanSpace ℝ (Fin k) := Q_cᵀ.toEuclideanLin g
  have hker_sub : HasJointTrivialKernel (M_k * Q_r) (L * Q_r) :=
    (hasJointTrivialKernel_subspace_of_isUnit_qr L hMk hQc hQr hRc hRr).2.2
  have hker_comp : HasJointTrivialKernel A_comp R_L :=
    (hasJointTrivialKernel_subspace_iff_compressed hMk hLQ hQc hQr hQL).mp hker_sub
  have hRrT : IsUnit R_rᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]; exact hRr
  have hA_unit : IsUnit A_comp := hRc.mul hRrT
  have hA_det : IsUnit A_comp.det := (isUnit_iff_isUnit_det _).mp hA_unit
  have hlow_comp : ‖(1 - A_comp * A_comp.pinv).toEuclideanLin b_comp‖ < η * δ := by
    rw [IsUnit.pinv_eq_inv hA_unit, mul_nonsing_inv _ hA_det, sub_self, map_zero,
      LinearMap.zero_apply, norm_zero]
    exact hlow
  have hex := existsUnique_discrepancy_acaTikhonovSol hker_comp hlow_comp hhigh
  have hequiv : ∀ μ : ℝ,
      (0 < μ ∧ ‖M_k.toEuclideanLin
          (Q_r.toEuclideanLin (acaTikhonovSol (M_k * Q_r) (L * Q_r) g μ)) -
          (acaColProj Q_c).toEuclideanLin g‖ = η * δ) ↔
      (0 < μ ∧ ‖A_comp.toEuclideanLin (acaTikhonovSol A_comp R_L b_comp μ) -
          b_comp‖ = η * δ) := fun μ ↦
    and_congr_right fun hμ ↦ by
      rw [acaTikhonovSol_subspace_eq_compressed hMk hLQ hQc hQr hQL hker_sub g hμ,
        norm_subspace_sub_acaColProj_eq hMk hQc hQr g]
  simpa only [hequiv] using hex

end ModifiedDiscrepancy

end Papers.arxiv_2204_05740
