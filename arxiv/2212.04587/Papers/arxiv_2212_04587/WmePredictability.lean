module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587 (v3), https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04587.LinearGaussianDefs
public import Papers.arxiv_2212_04587.WeightedMeanError

/-!
# Linear WME Affine Form, Predicted Covariance, and Predictability Threshold (`arXiv:2212.04587`)

Formalization of Section 3.1 of Michael Pilosov, Carlos del-Castillo-Negrete, Tian Yu Yen,
Troy Butler, and Clint Dawson, *Parameter Estimation with Maximal Updated Densities*
(`arXiv:2212.04587`, `main.tex`), bridging the weighted mean error
map `Papers.arxiv_2212_04587.wmeMap` from `Papers/arxiv_2212_04587/WeightedMeanError.lean` with
the linear-Gaussian affine map `Papers.arxiv_2212_04587.qoiAffine` and predicted covariance
`Papers.arxiv_2212_04587.predCov` from `Papers/arxiv_2212_04587/LinearGaussianDefs.lean`.
All results in this module rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_04587.wmeMap_linear_eq` and `Papers.arxiv_2212_04587.wmeMap_eq_qoiAffine`:
  unconditional affine representation `Q_WME(λ) = A(N) λ + b(N)` for
  linear forward maps `M_j(λ) = (M λ)_j`.
- `Papers.arxiv_2212_04587.wmePredCov_apply` and
  `Papers.arxiv_2212_04587.wmePredCov_apply_diag`:
  entrywise and diagonal formulas for the WME predicted covariance
  `Σ_pred(N) = A(N) Σ_init A(N)ᵀ`, showing `(Σ_pred(N))_{j,j} = (N_j / σ_j^2) (M Σ_init Mᵀ)_{j,j}`.
- `Papers.arxiv_2212_04587.wmeLinearMatrix_vecMul_injective` and
  `Papers.arxiv_2212_04587.posDef_wmePredCov`: preservation of row linear independence and
  positive definiteness of `Σ_pred(N)` under positive sample counts `N_j > 0` and nonzero scales
  `σ_j ≠ 0`.
- `Papers.arxiv_2212_04587.exists_wme_sampleCount_posDef_sub_one` and
  `Papers.arxiv_2212_04587.exists_wme_sampleCount_posDef_sub_one_witness`: existence of a sample
  count threshold `N_min` above which `Σ_pred(N) - I_m` is positive definite and every eigenvalue of
  `Σ_pred(N)` exceeds `1` (the predictability assumption of Section 3.1), together with a concrete
  `2 × 2` non-vacuity witness.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_04587

open MeasureTheory Matrix ProbabilityTheory Real
open scoped BigOperators NNReal RealInnerProductSpace

section LinearWME

/-- Linear WME representation: when the forward measurement maps are
rows of `M : Matrix (Fin m) (Fin p) ℝ`, `wmeMap` equals the affine map
`(wmeLinearMatrix M N σ).toEuclideanLin lam + wmeBiasVec N σ d` unconditionally for all sample
counts `N` and noise scales `σ`. -/
theorem wmeMap_linear_eq {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (N : Fin m → ℕ)
    (σ : Fin m → ℝ) (d : ∀ j : Fin m, Fin (N j) → ℝ) (lam : EuclideanSpace ℝ (Fin p)) :
    wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d lam =
      (wmeLinearMatrix M N σ).toEuclideanLin lam + wmeBiasVec N σ d := by
  ext j
  by_cases hNj : N j = 0
  · simp [wmeMap_apply, wmeBiasVec_apply, wmeLinearMatrix_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, hNj]
  · by_cases hσj : σ j = 0
    · simp [wmeMap_apply, wmeBiasVec_apply, wmeLinearMatrix_apply, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, hσj]
    · have hNj_pos : (0 : ℝ) < N j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNj)
      have hsqrt_ne : Real.sqrt (N j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNj_pos).ne'
      have hlin : (wmeLinearMatrix M N σ).toEuclideanLin lam j =
          (Real.sqrt (N j : ℝ) / σ j) * (M.toEuclideanLin lam j) := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      simp only [wmeMap_apply, PiLp.add_apply, wmeBiasVec_apply, hlin, sub_div,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hσj, hsqrt_ne]
      rw [Real.sq_sqrt hNj_pos.le]
      ring

/-- Affine QoI form of the linear WME map: `wmeMap` coincides
unconditionally with `qoiAffine (wmeLinearMatrix M N σ) (wmeBiasVec N σ d)`. -/
theorem wmeMap_eq_qoiAffine {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (N : Fin m → ℕ)
    (σ : Fin m → ℝ) (d : ∀ j : Fin m, Fin (N j) → ℝ) :
    wmeMap (fun j lam ↦ M.toEuclideanLin lam j) N σ d =
      qoiAffine (wmeLinearMatrix M N σ) (wmeBiasVec N σ d) := by
  funext lam
  rw [qoiAffine_apply]
  exact wmeMap_linear_eq M N σ d lam

/-- General `(j, k)` entry of the linear WME predicted covariance matrix
`A(N) S_init A(N)ᵀ`. -/
theorem wmePredCov_apply {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) (N : Fin m → ℕ) (σ : Fin m → ℝ) (j k : Fin m) :
    (wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ) j k =
      (Real.sqrt (N j : ℝ) / σ j) * (Real.sqrt (N k : ℝ) / σ k) * (M * S_init * Mᵀ) j k := by
  rw [wmeLinearMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
  rw [← Matrix.mul_assoc _ Mᵀ, Matrix.mul_diagonal]
  simp only [Matrix.mul_assoc, Matrix.diagonal_mul]
  ring

/-- Diagonal entry formula: the `j`-th diagonal entry of the WME
predicted covariance `A(N) S_init A(N)ᵀ` equals `(N_j / σ_j^2) * (M S_init Mᵀ)_{j,j}`. -/
theorem wmePredCov_apply_diag {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) (N : Fin m → ℕ) (σ : Fin m → ℝ) (j : Fin m) :
    (wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ) j j =
      ((N j : ℝ) / (σ j) ^ 2) * (M * S_init * Mᵀ) j j := by
  rw [wmePredCov_apply]
  have hsq : Real.sqrt (N j : ℝ) ^ 2 = (N j : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  calc
    (Real.sqrt (N j : ℝ) / σ j) * (Real.sqrt (N j : ℝ) / σ j) * (M * S_init * Mᵀ) j j
        = (Real.sqrt (N j : ℝ) ^ 2 / (σ j) ^ 2) * (M * S_init * Mᵀ) j j := by ring
    _ = ((N j : ℝ) / (σ j) ^ 2) * (M * S_init * Mᵀ) j j := by rw [hsq]

/-- Left-row linear independence (`Function.Injective M.vecMul`) is preserved by the WME row
scaling `wmeLinearMatrix M N σ` whenever `0 < N j` and `σ j ≠ 0` for all `j`. -/
theorem wmeLinearMatrix_vecMul_injective {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {N : Fin m → ℕ} (hN : ∀ j, 0 < N j)
    {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    Function.Injective (wmeLinearMatrix M N σ).vecMul := by
  intro x y hxy
  dsimp only at hxy
  rw [wmeLinearMatrix_def, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at hxy
  have hdiag : x ᵥ* Matrix.diagonal (fun j ↦ Real.sqrt (N j : ℝ) / σ j) =
      y ᵥ* Matrix.diagonal (fun j ↦ Real.sqrt (N j : ℝ) / σ j) := hM hxy
  ext j
  have hj := congrFun hdiag j
  simp only [Matrix.vecMul_diagonal] at hj
  have hw : Real.sqrt (N j : ℝ) / σ j ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hN j))).ne' (hσ j)
  exact mul_right_cancel₀ hw hj

/-- Positive definiteness of the WME predicted covariance `A(N) S_init A(N)ᵀ` when the rows of
`M` are linearly independent, `S_init` is positive definite, `0 < N j`, and `σ j ≠ 0`. -/
theorem posDef_wmePredCov {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ}
    (hS : S_init.PosDef) {N : Fin m → ℕ} (hN : ∀ j, 0 < N j)
    {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    (wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same (wmeLinearMatrix_vecMul_injective hM hN hσ)

/-- Helper: a positive-definite real matrix `G` admits a positive constant `c > 0` such that
`c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G *ᵥ y)` for every `y`. -/
private lemma exists_pos_dotProduct_le_posDef {m : ℕ} (hm : 0 < m)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Fin m → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G *ᵥ y) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let eig_min : ℝ := Finset.univ.inf' Finset.univ_nonempty hG.1.eigenvalues
  have heig_pos : 0 < eig_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hG.eigenvalues_pos i
  let c : ℝ := eig_min / 2
  have hc_pos : 0 < c := half_pos heig_pos
  have hc_lt : ∀ i : Fin m, c < hG.1.eigenvalues i := fun i ↦ by
    have hle : eig_min ≤ hG.1.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
    dsimp only [c]
    linarith [heig_pos]
  have hsub : (G - c • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
    have hdiag : G - c • (1 : Matrix (Fin m) (Fin m) ℝ) =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ) hG.1.eigenvectorUnitary
          (Matrix.diagonal fun i ↦ hG.1.eigenvalues i - c) := by
      conv_lhs => rw [hG.1.spectral_theorem]
      rw [← map_one (Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ)
        hG.1.eigenvectorUnitary),
        ← map_smul (Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ)
        hG.1.eigenvectorUnitary),
        ← map_sub]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Unitary.conjStarAlgAut_apply,
      Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe,
      Matrix.posDef_diagonal_iff]
    exact fun i ↦ sub_pos.mpr (hc_lt i)
  refine ⟨c, hc_pos, fun y ↦ ?_⟩
  have hnonneg := hsub.posSemidef.dotProduct_mulVec_nonneg y
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hnonneg
  exact hnonneg

/-- **Predictability threshold for linear WME maps**: if the rows of `M` are linearly
independent (`Function.Injective M.vecMul`), the initial covariance `S_init` is positive definite,
and `σ j > 0` for all `j`, then there exists a sample-count threshold `N_min : Fin m → ℕ` (with
`0 < N_min j`) such that for every `N ≥ N_min` pointwise, the predicted covariance
`S_pred = wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ` satisfies:
1. `(S_pred - 1).PosDef`,
2. every sorted eigenvalue of `S_pred` is strictly greater than `1`, and
3. `x ⬝ᵥ x < x ⬝ᵥ (S_pred *ᵥ x)` for every nonzero `x : Fin m → ℝ`. -/
theorem exists_wme_sampleCount_posDef_sub_one {m p : ℕ}
    {M : Matrix (Fin m) (Fin p) ℝ} (hM : Function.Injective M.vecMul)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    {σ : Fin m → ℝ} (hσ : ∀ j, 0 < σ j) :
    ∃ N_min : Fin m → ℕ, (∀ j, 0 < N_min j) ∧
      ∀ N : Fin m → ℕ, (∀ j, N_min j ≤ N j) →
        ∃ hpred : (wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ).PosDef,
          (wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ - 1).PosDef ∧
            (∀ k : Fin (Fintype.card (Fin m)), 1 < hpred.isHermitian.eigenvalues₀ k) ∧
            (∀ x : Fin m → ℝ, x ≠ 0 →
              x ⬝ᵥ x < x ⬝ᵥ ((wmeLinearMatrix M N σ * S_init *
                (wmeLinearMatrix M N σ)ᵀ) *ᵥ x)) := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun N _ ↦ ?_⟩
    have hpred : (wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ).PosDef :=
      posDef_wmePredCov hM hS (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
    refine ⟨hpred, ?_, fun k ↦ ?_, fun x hx ↦ ?_⟩
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (hpred.isHermitian.sub Matrix.isHermitian_one) fun x hx ↦ ?_
      exact (hx (Subsingleton.elim x 0)).elim
    · exact Fin.elim0 (k.cast (Fintype.card_fin 0))
    · exact (hx (Subsingleton.elim x 0)).elim
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hG : (M * S_init * Mᵀ).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same hM
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_dotProduct_le_posDef hm_pos hG
  let N_min : Fin m → ℕ := fun j ↦ Nat.floor ((σ j) ^ 2 / c) + 1
  refine ⟨N_min, fun j ↦ Nat.succ_pos _, fun N hN ↦ ?_⟩
  have hN_pos : ∀ j, 0 < N j := fun j ↦ lt_of_lt_of_le (Nat.succ_pos _) (hN j)
  have hσ_ne : ∀ j, σ j ≠ 0 := fun j ↦ (hσ j).ne'
  have hpred : (wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ).PosDef :=
    posDef_wmePredCov hM hS hN_pos hσ_ne
  have hquad : ∀ x : Fin m → ℝ, x ≠ 0 →
      x ⬝ᵥ x < x ⬝ᵥ ((wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ) *ᵥ x) := by
    intro x hx
    let w : Fin m → ℝ := fun j ↦ Real.sqrt (N j : ℝ) / σ j
    let y : Fin m → ℝ := fun j ↦ w j * x j
    have hfactor : wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ =
        Matrix.diagonal w * (M * S_init * Mᵀ) * Matrix.diagonal w := by
      rw [wmeLinearMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
      simp only [w, Matrix.mul_assoc]
    have hxy : x ⬝ᵥ ((wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ) *ᵥ x) =
        y ⬝ᵥ ((M * S_init * Mᵀ) *ᵥ y) := by
      rw [hfactor, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hy_vec : x ᵥ* Matrix.diagonal w = y :=
        funext fun j ↦ by simp only [Matrix.vecMul_diagonal, y, mul_comm]
      have hy_mul : Matrix.diagonal w *ᵥ x = y :=
        funext fun j ↦ by simp only [Matrix.mulVec_diagonal, y]
      rw [hy_vec, hy_mul]
    have hy_norm : c * (y ⬝ᵥ y) = ∑ j : Fin m, (c * ((N j : ℝ) / (σ j) ^ 2)) * (x j) ^ 2 := by
      simp only [dotProduct, y, w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : Real.sqrt (N j : ℝ) ^ 2 = (N j : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      calc
        c * ((Real.sqrt (N j : ℝ) / σ j * x j) * (Real.sqrt (N j : ℝ) / σ j * x j))
            = c * ((Real.sqrt (N j : ℝ) ^ 2 / (σ j) ^ 2) * (x j) ^ 2) := by ring
        _ = (c * ((N j : ℝ) / (σ j) ^ 2)) * (x j) ^ 2 := by rw [hsq]; ring
    have hcoeff_gt : ∀ j : Fin m, 1 < c * ((N j : ℝ) / (σ j) ^ 2) := fun j ↦ by
      have hfloor : (σ j) ^ 2 / c < (N_min j : ℝ) := by
        simpa [N_min] using Nat.lt_floor_add_one ((σ j) ^ 2 / c)
      have hle : (N_min j : ℝ) ≤ (N j : ℝ) := Nat.cast_le.mpr (hN j)
      have hlt : (σ j) ^ 2 / c < (N j : ℝ) := hfloor.trans_le hle
      have hσsq : 0 < (σ j) ^ 2 := sq_pos_of_pos (hσ j)
      have hmul_gt : (σ j) ^ 2 < c * (N j : ℝ) :=
        (div_lt_iff₀ hc_pos).mp hlt |>.trans_eq (mul_comm _ _)
      rw [← mul_div_assoc, lt_div_iff₀ hσsq, one_mul]
      exact hmul_gt
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, x j₀ ≠ 0 := Function.ne_iff.mp hx
    have hsum_lt : ∑ j : Fin m, (x j) ^ 2 <
        ∑ j : Fin m, (c * ((N j : ℝ) / (σ j) ^ 2)) * (x j) ^ 2 := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      · exact le_mul_of_one_le_left (sq_nonneg _) (hcoeff_gt j).le
      · exact lt_mul_of_one_lt_left (sq_pos_of_ne_zero hj₀) (hcoeff_gt j₀)
    have hxx : x ⬝ᵥ x = ∑ j : Fin m, (x j) ^ 2 := by
      simp [dotProduct, sq]
    calc
      x ⬝ᵥ x = ∑ j : Fin m, (x j) ^ 2 := hxx
      _ < ∑ j : Fin m, (c * ((N j : ℝ) / (σ j) ^ 2)) * (x j) ^ 2 := hsum_lt
      _ = c * (y ⬝ᵥ y) := hy_norm.symm
      _ ≤ y ⬝ᵥ ((M * S_init * Mᵀ) *ᵥ y) := hc_bound y
      _ = x ⬝ᵥ ((wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ) *ᵥ x) := hxy.symm
  have hsub : (wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ - 1).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (hpred.isHermitian.sub Matrix.isHermitian_one) fun x hx ↦ ?_
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_pos]
    exact hquad x hx
  have heig : ∀ k : Fin (Fintype.card (Fin m)), 1 < hpred.isHermitian.eigenvalues₀ k := by
    intro k
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    have heig_eq : hpred.isHermitian.eigenvalues₀ k = hpred.isHermitian.eigenvalues (e k) := by
      dsimp only [Matrix.IsHermitian.eigenvalues, e]
      rw [Equiv.symm_apply_apply]
    let v : Fin m → ℝ := ⇑(hpred.isHermitian.eigenvectorBasis (e k))
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : ⟪hpred.isHermitian.eigenvectorBasis (e k),
          hpred.isHermitian.eigenvectorBasis (e k)⟫ = 1 :=
        hpred.isHermitian.eigenvectorBasis.inner_eq_one (e k)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
      exact h1
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, dotProduct_zero] at hv_norm
      exact zero_ne_one hv_norm
    have hmul : (wmeLinearMatrix M N σ * S_init * (wmeLinearMatrix M N σ)ᵀ) *ᵥ v =
        (hpred.isHermitian.eigenvalues (e k)) • v :=
      hpred.isHermitian.mulVec_eigenvectorBasis (e k)
    have hlt := hquad v hv_ne
    rw [hmul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hlt
    rwa [heig_eq]
  exact ⟨hpred, hsub, heig, hquad⟩

end LinearWME

section Witnesses

/-- Concrete `m = 2, p = 2` non-vacuity witness for `exists_wme_sampleCount_posDef_sub_one`:
on `M = 1`, `Σ_init = 1`, and `σ = ![1, 2]`, the predictability threshold `N_min` is inhabited and
produces a positive-definite `Σ_pred - 1` with all eigenvalues strictly exceeding `1`. -/
theorem exists_wme_sampleCount_posDef_sub_one_witness :
    ∃ N_min : Fin 2 → ℕ, (∀ j, 0 < N_min j) ∧
      ∀ N : Fin 2 → ℕ, (∀ j, N_min j ≤ N j) →
        (wmeLinearMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) N ![1, 2] *
          (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          (wmeLinearMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) N ![1, 2])ᵀ - 1).PosDef := by
  have hM : Function.Injective (1 : Matrix (Fin 2) (Fin 2) ℝ).vecMul := by
    intro x y hxy
    simpa using hxy
  have hσ : ∀ j : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) j := by
    intro j
    fin_cases j <;> norm_num
  obtain ⟨N_min, hNmin, hspec⟩ :=
    exists_wme_sampleCount_posDef_sub_one hM Matrix.PosDef.one hσ
  refine ⟨N_min, hNmin, fun N hN ↦ ?_⟩
  obtain ⟨_, hsub, _, _⟩ := hspec N hN
  exact hsub

end Witnesses

end Papers.arxiv_2212_04587
