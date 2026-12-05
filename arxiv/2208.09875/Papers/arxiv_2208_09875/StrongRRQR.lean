module

public import Papers.arxiv_2208_09875.Prelims
public import PaperLib.NumericalAnalysis.LinearAlgebra.PivotedQR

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
# Gu–Eisenstat Strong Rank-Revealing QR and Drmač–Saibaba Conditioning Bound

Self-contained proofs under standard Lean axioms of:
1. The Gu–Eisenstat (1996) strong rank-revealing QR property `IsStrongRankRevealingQR` for
   `A : Matrix (Fin r) (Fin N) ℝ` (`r ≤ N`),
2. Existence of a strong rank-revealing QR factorization for any full-row-rank matrix
   (`A.rank = r`) and any parameter `f ≥ 1` via maximum-volume (`D`-optimal) subset selection and
   single-column replacement determinants (Gu–Eisenstat Algorithm 4), and
3. Drmač–Saibaba (2018, Lemma 2.1): for `Φ : Matrix (Fin N) (Fin r) ℝ` with orthonormal columns,
   any sRRQR selection `S` satisfies `‖(Sᵀ * Φ)⁻¹‖_2 ≤ √(1 + f^2 * r * (N - r))`
   (yielding `√(1 + 4 * r * (N - r))` at `f = 2` for Eq. (2.9)).
-/

public section

namespace Papers.arxiv_2208_09875

open Matrix

/-! ### 1. Gu–Eisenstat sRRQR Definition and Column-Replacement Determinants -/

section SRRQRDef

/-- Trailing column index embedding `k ↦ r + k` from `Fin (N - r)` into `Fin N` for `hr : r ≤ N`.
-/
def trailingColIdx {r N : ℕ} (hr : r ≤ N) (k : Fin (N - r)) : Fin N := ⟨r + k.1, by omega⟩

/-- Definitional expansion of `trailingColIdx`. -/
theorem trailingColIdx_def {r N : ℕ} (hr : r ≤ N) (k : Fin (N - r)) :
    trailingColIdx hr k = ⟨r + k.1, by omega⟩ := by rfl

/-- Evaluation of `trailingColIdx` as a natural number. -/
@[simp] theorem trailingColIdx_val {r N : ℕ} (hr : r ≤ N) (k : Fin (N - r)) :
    (trailingColIdx hr k).1 = r + k.1 := by rfl

/-- **Gu–Eisenstat (1996) strong rank-revealing QR (sRRQR) property** at parameter `f` for a
full-row-rank target `A : Matrix (Fin r) (Fin N) ℝ` (`hr : r ≤ N`):
`A * Π = Q * [R₁₁, R₁₂]` with `Q ∈ O(r)`, `R` upper trapezoidal with nonnegative diagonal,
`R₁₁` invertible, and every entry of `R₁₁⁻¹ * R₁₂` bounded in magnitude by `f`. -/
def IsStrongRankRevealingQR {r N : ℕ} (A : Matrix (Fin r) (Fin N) ℝ) (hr : r ≤ N) (f : ℝ)
    (π : Equiv.Perm (Fin N)) (Q : Matrix (Fin r) (Fin r) ℝ) (R : Matrix (Fin r) (Fin N) ℝ) :
    Prop :=
  Q ∈ orthogonalGroup (Fin r) ℝ ∧
    R.IsUpperTrapezoidal ∧
    (∀ j : Fin r, 0 ≤ R j (Fin.castLE hr j)) ∧
    A.submatrix id π = Q * R ∧
    IsUnit (R.submatrix id (Fin.castLE hr)) ∧
    ∀ (i : Fin r) (j : Fin (N - r)),
      |((R.submatrix id (Fin.castLE hr))⁻¹ * R.submatrix id (trailingColIdx hr)) i j| ≤ f

/-- Definitional unfolding of `IsStrongRankRevealingQR`. -/
theorem isStrongRankRevealingQR_def {r N : ℕ} (A : Matrix (Fin r) (Fin N) ℝ) (hr : r ≤ N)
    (f : ℝ) (π : Equiv.Perm (Fin N)) (Q : Matrix (Fin r) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin N) ℝ) :
    IsStrongRankRevealingQR A hr f π Q R ↔
      Q ∈ orthogonalGroup (Fin r) ℝ ∧
        R.IsUpperTrapezoidal ∧
        (∀ j : Fin r, 0 ≤ R j (Fin.castLE hr j)) ∧
        A.submatrix id π = Q * R ∧
        IsUnit (R.submatrix id (Fin.castLE hr)) ∧
        ∀ (i : Fin r) (j : Fin (N - r)),
          |((R.submatrix id (Fin.castLE hr))⁻¹ * R.submatrix id (trailingColIdx hr)) i j| ≤ f := by
  rfl

/-- Characterization of `IsStrongRankRevealingQR` matching its defining clauses. -/
@[simp] theorem isStrongRankRevealingQR_iff {r N : ℕ} {A : Matrix (Fin r) (Fin N) ℝ}
    {hr : r ≤ N} {f : ℝ} {π : Equiv.Perm (Fin N)} {Q : Matrix (Fin r) (Fin r) ℝ}
    {R : Matrix (Fin r) (Fin N) ℝ} :
    IsStrongRankRevealingQR A hr f π Q R ↔
      Q ∈ orthogonalGroup (Fin r) ℝ ∧
        R.IsUpperTrapezoidal ∧
        (∀ j : Fin r, 0 ≤ R j (Fin.castLE hr j)) ∧
        A.submatrix id π = Q * R ∧
        IsUnit (R.submatrix id (Fin.castLE hr)) ∧
        ∀ (i : Fin r) (j : Fin (N - r)),
          |((R.submatrix id (Fin.castLE hr))⁻¹ * R.submatrix id (trailingColIdx hr)) i j| ≤ f := by
  rfl

/-- Selected block relation `Sᵀ * Φ = (Q * R₁₁)ᵀ` and invertibility `IsUnit (Sᵀ * Φ)` for any
sRRQR factorization of `Φᵀ`. -/
theorem IsStrongRankRevealingQR.isUnit_selected {N r : ℕ} {hr : r ≤ N}
    {Φ : Matrix (Fin N) (Fin r) ℝ} {f : ℝ} {π : Equiv.Perm (Fin N)}
    {Q : Matrix (Fin r) (Fin r) ℝ} {R : Matrix (Fin r) (Fin N) ℝ}
    (h : IsStrongRankRevealingQR Φᵀ hr f π Q R) :
    let S := Matrix.colSelectMatrix (Fin N) (Matrix.pivotedRowEmbed hr π)
    Sᵀ * Φ = (Q * R.submatrix id (Fin.castLE hr))ᵀ ∧ IsUnit (Sᵀ * Φ) := by
  rcases h with ⟨hQ, _, _, hfac, hR₁₁, _⟩
  have hQunit : IsUnit Q := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ
    have hdet : Q.det * Q.det = 1 := by
      have := congrArg Matrix.det hQQ
      simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using this
    exact Ne.isUnit fun h0 ↦ by simp [h0] at hdet
  have hmul : (Matrix.colSelectMatrix (Fin N) (Matrix.pivotedRowEmbed hr π))ᵀ * Φ =
      (Q * R.submatrix id (Fin.castLE hr))ᵀ := by
    rw [Matrix.transpose_colSelectMatrix_mul]
    ext j k
    simpa only [Matrix.transpose_apply, Matrix.rowSubmatrix_apply, Matrix.pivotedRowEmbed_apply,
      Matrix.mul_apply, Matrix.submatrix_apply, id_eq] using
      congrFun (congrFun hfac k) (Fin.castLE hr j)
  refine ⟨hmul, ?_⟩
  rw [hmul, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact hQunit.mul hR₁₁

end SRRQRDef

/-! ### 2. Column-Replacement Determinant Identity and Existence (`f ≥ 1`) -/

section Existence

private lemma det_one_updateCol_eq {r : ℕ} (i : Fin r) (w : Fin r → ℝ) :
    ((1 : Matrix (Fin r) (Fin r) ℝ).updateCol i w).det = w i := by
  let u : Matrix (Fin r) (Fin 1) ℝ := Matrix.of fun a _ ↦ w a - if a = i then 1 else 0
  let v : Matrix (Fin 1) (Fin r) ℝ := Matrix.of fun _ b ↦ if b = i then 1 else 0
  have hmat : (1 : Matrix (Fin r) (Fin r) ℝ).updateCol i w = 1 + u * v := by
    ext a b
    by_cases hb : b = i
    · subst hb
      simp [u, v, Matrix.updateCol_self, Matrix.mul_apply, Matrix.one_apply]
    · simp [u, v, Matrix.mul_apply, Matrix.one_apply, hb]
  rw [hmat, Matrix.det_one_add_mul_comm, Matrix.det_unique]
  rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply]
  have hsum : ∑ a : Fin r, v 0 a * u a 0 = w i - 1 := by
    rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [v, ha])
      (fun h ↦ False.elim (h (Finset.mem_univ i)))]
    simp [u, v]
  rw [show (default : Fin 1) = 0 from rfl, hsum]
  ring

private lemma det_updateCol_eq_det_mul {r : ℕ} {R₁₁ : Matrix (Fin r) (Fin r) ℝ} (hR : IsUnit R₁₁)
    (v : Fin r → ℝ) (i : Fin r) :
    (R₁₁.updateCol i v).det = R₁₁.det * (R₁₁⁻¹ *ᵥ v) i := by
  have hdet : IsUnit R₁₁.det := (Matrix.isUnit_iff_isUnit_det R₁₁).mp hR
  have hfac : R₁₁.updateCol i v =
      R₁₁ * (1 : Matrix (Fin r) (Fin r) ℝ).updateCol i (R₁₁⁻¹ *ᵥ v) := by
    ext a b
    rw [Matrix.mul_apply]
    by_cases hb : b = i
    · subst hb
      rw [Matrix.updateCol_self]
      have hvec : (R₁₁ *ᵥ (R₁₁⁻¹ *ᵥ v)) a = v a := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R₁₁ hdet, Matrix.one_mulVec]
      rw [← hvec, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.updateCol_self]
    · rw [Matrix.updateCol_ne hb]
      rw [Finset.sum_eq_single b
        (fun k _ hk ↦ by rw [Matrix.updateCol_ne hb, Matrix.one_apply_ne hk, mul_zero])
        (fun h ↦ False.elim (h (Finset.mem_univ b)))]
      simp [Matrix.updateCol_ne hb]
  rw [hfac, Matrix.det_mul, det_one_updateCol_eq]

private lemma exists_perm_extending_emb {N r : ℕ} (hr : r ≤ N) (σ : Fin r ↪ Fin N) :
    ∃ π : Equiv.Perm (Fin N), ∀ j : Fin r, π (Fin.castLE hr j) = σ j := by
  classical
  let s : Finset (Fin N) := Finset.univ \ Finset.univ.map σ
  have hs_card : s.card = N - r := by
    rw [Finset.card_sdiff, Finset.inter_univ]
    simp
  let e : Fin (N - r) ≃ {x : Fin N // x ∈ s} :=
    (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
  let f : Fin N → Fin N := fun a ↦
    if ha : a.1 < r then σ ⟨a.1, ha⟩ else (e ⟨a.1 - r, by omega⟩).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      have hval : (⟨a.1, ha⟩ : Fin r) = ⟨b.1, hb⟩ := σ.injective hab
      exact Fin.ext (congrArg (fun x : Fin r ↦ x.1) hval)
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      have hmem : (e ⟨b.1 - r, by omega⟩).1 ∈ s := (e _).2
      rw [← hab] at hmem
      simp [s] at hmem
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      have hmem : (e ⟨a.1 - r, by omega⟩).1 ∈ s := (e _).2
      rw [hab] at hmem
      simp [s] at hmem
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      have heq := e.injective (Subtype.ext hab)
      have hval := congrArg Fin.val heq
      dsimp at hval
      exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin N) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨π, fun j ↦ ?_⟩
  change f (Fin.castLE hr j) = σ j
  simp [f]

/-- **Existence of a strong rank-revealing QR factorization** (Gu–Eisenstat 1996, Algorithm 4 /
Theorem 3.2): for any `A : Matrix (Fin r) (Fin N) ℝ` with `hr : r ≤ N`, full row rank
`A.rank = r`, and parameter `f ≥ 1`, there exist `π`, `Q`, `R` satisfying
`IsStrongRankRevealingQR A hr f π Q R`. -/
theorem exists_strongRankRevealingQR {r N : ℕ} (hr : r ≤ N) (A : Matrix (Fin r) (Fin N) ℝ)
    (hrank : A.rank = r) {f : ℝ} (hf : 1 ≤ f) :
    ∃ (π : Equiv.Perm (Fin N)) (Q : Matrix (Fin r) (Fin r) ℝ) (R : Matrix (Fin r) (Fin N) ℝ),
      IsStrongRankRevealingQR A hr f π Q R := by
  classical
  obtain ⟨σ_star, hmax⟩ := Matrix.exists_dOptimal_rowSelect hr Aᵀ
  have hrankT : Aᵀ.rank = r := by rw [Matrix.rank_transpose, hrank]
  obtain ⟨σ₀, hσ₀_pos⟩ := Matrix.exists_pos_gramDetRowSubmatrix_of_rank_eq le_rfl hr hrankT
  have hstar_pos : 0 < Aᵀ.gramDetRowSubmatrix σ_star := hσ₀_pos.trans_le (hmax σ₀)
  obtain ⟨π, hπ⟩ := exists_perm_extending_emb hr σ_star
  obtain ⟨Q, hQ_unit, R, hR_trap, hR_diag, hfac⟩ :=
    Matrix.exists_qr_factorization (A.submatrix id π)
  have hQ_orth : Q ∈ orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa only [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hQ_unit)
  let R₁₁ : Matrix (Fin r) (Fin r) ℝ := R.submatrix id (Fin.castLE hr)
  let R₁₂ : Matrix (Fin r) (Fin (N - r)) ℝ := R.submatrix id (trailingColIdx hr)
  have hsub_star : (Aᵀ.rowSubmatrix σ_star)ᵀ = Q * R₁₁ := by
    ext j k
    simpa only [Matrix.transpose_apply, Matrix.rowSubmatrix_apply, ← hπ k, Matrix.submatrix_apply,
      id_eq, Matrix.mul_apply, R₁₁] using congrFun (congrFun hfac j) (Fin.castLE hr k)
  have hR₁₁_unit : IsUnit R₁₁ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine Ne.isUnit fun hR0 ↦ ?_
    have hdet0 : (Aᵀ.rowSubmatrix σ_star).det = 0 := by
      rw [← Matrix.det_transpose, hsub_star, Matrix.det_mul, hR0, mul_zero]
    rw [Matrix.gramDetRowSubmatrix_eq_sq_det, hdet0, zero_pow two_ne_zero] at hstar_pos
    exact lt_irrefl 0 hstar_pos
  refine ⟨π, Q, R, hQ_orth, hR_trap, fun j ↦ hR_diag j (Fin.castLE hr j) rfl, hfac, hR₁₁_unit,
    fun i j ↦ ?_⟩
  let σ'fun : Fin r → Fin N := fun k ↦ if k = i then π (trailingColIdx hr j) else σ_star k
  have hσ'_inj : Function.Injective σ'fun := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · simp only [σ'fun, ha, hb, ↓reduceIte, ← hπ b] at hab
      have heq := congrArg Fin.val (π.injective hab)
      simp only [trailingColIdx_val, Fin.val_castLE] at heq
      have hb_lt : b.1 < r := b.isLt
      omega
    · simp only [σ'fun, ha, hb, ↓reduceIte, ← hπ a] at hab
      have heq := congrArg Fin.val (π.injective hab)
      simp only [Fin.val_castLE, trailingColIdx_val] at heq
      have ha_lt : a.1 < r := a.isLt
      omega
    · simp only [σ'fun, ha, hb, ↓reduceIte] at hab
      exact σ_star.injective hab
  let σ' : Fin r ↪ Fin N := ⟨σ'fun, hσ'_inj⟩
  have hsub' : (Aᵀ.rowSubmatrix σ')ᵀ = Q * R₁₁.updateCol i (fun a ↦ R₁₂ a j) := by
    ext a k
    rw [Matrix.transpose_apply, Matrix.rowSubmatrix_apply]
    change A a (σ'fun k) = (Q * R₁₁.updateCol i (fun a ↦ R₁₂ a j)) a k
    by_cases hk : k = i
    · subst hk
      simpa only [σ'fun, ↓reduceIte, Matrix.mul_apply, Matrix.updateCol_self, R₁₂,
        Matrix.submatrix_apply, id_eq] using congrFun (congrFun hfac a) (trailingColIdx hr j)
    · simpa only [σ'fun, hk, ↓reduceIte, ← hπ k, Matrix.mul_apply, Matrix.updateCol_ne hk, R₁₁,
        Matrix.submatrix_apply, id_eq] using congrFun (congrFun hfac a) (Fin.castLE hr k)
  have hQdet_sq : Q.det ^ 2 = 1 := by
    have hQQ := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ_orth)
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] using hQQ
  have hdet_star : Aᵀ.gramDetRowSubmatrix σ_star = R₁₁.det ^ 2 := by
    rw [Matrix.gramDetRowSubmatrix_eq_sq_det, ← Matrix.det_transpose, hsub_star, Matrix.det_mul,
      mul_pow, hQdet_sq, one_mul]
  have hdet' : Aᵀ.gramDetRowSubmatrix σ' = R₁₁.det ^ 2 * ((R₁₁⁻¹ * R₁₂) i j) ^ 2 := by
    rw [Matrix.gramDetRowSubmatrix_eq_sq_det, ← Matrix.det_transpose, hsub', Matrix.det_mul,
      det_updateCol_eq_det_mul hR₁₁_unit, mul_pow, mul_pow, hQdet_sq, one_mul]
    have hcol : (R₁₁⁻¹ *ᵥ fun a ↦ R₁₂ a j) i = (R₁₁⁻¹ * R₁₂) i j := rfl
    rw [hcol]
  have hle_gram := hmax σ'
  rw [hdet', hdet_star] at hle_gram
  have hRdet_pos : 0 < R₁₁.det ^ 2 := hdet_star ▸ hstar_pos
  have hsq_le : ((R₁₁⁻¹ * R₁₂) i j) ^ 2 ≤ 1 := by nlinarith
  have habs_le : |(R₁₁⁻¹ * R₁₂) i j| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hsq_le
  exact habs_le.trans hf

/-- Specialization of `exists_strongRankRevealingQR` to `Φᵀ` when `Φ : Matrix (Fin N) (Fin r) ℝ`
has orthonormal columns and `hr : r ≤ N`. -/
theorem exists_strongRankRevealingQR_of_isOrthonormalCols {N r : ℕ} (hr : r ≤ N)
    {Φ : Matrix (Fin N) (Fin r) ℝ} (hΦ : Φ.IsOrthonormalCols) {f : ℝ} (hf : 1 ≤ f) :
    ∃ (π : Equiv.Perm (Fin N)) (Q : Matrix (Fin r) (Fin r) ℝ) (R : Matrix (Fin r) (Fin N) ℝ),
      IsStrongRankRevealingQR Φᵀ hr f π Q R :=
  exists_strongRankRevealingQR hr Φᵀ
    (by rw [Matrix.rank_transpose, hΦ.rank_eq_card, Fintype.card_fin]) hf

end Existence

/-! ### 3. Drmač–Saibaba (2018) Lemma 2.1 Conditioning Bound -/

section DrmacSaibabaLemma

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq_fin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma spectralNorm_one_le {r : ℕ} :
    Matrix.spectralNorm (1 : Matrix (Fin r) (Fin r) ℝ) ≤ 1 := by
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
  have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin x = x := by
    ext i
    simp [Matrix.toEuclideanLin]
  rw [h1, one_mul]

private lemma spectralNorm_le_of_orthogonal_mul {r : ℕ} {Q A : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin r) ℝ) :
    Matrix.spectralNorm (Q * A) ≤ Matrix.spectralNorm A := by
  have hQnorm : Matrix.spectralNorm Q ≤ 1 := by
    have hsq : Matrix.spectralNorm Q ^ 2 ≤ 1 := by
      rw [← Matrix.spectralNorm_transpose_mul_self,
        (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ]
      exact spectralNorm_one_le
    nlinarith [Matrix.spectralNorm_nonneg Q]
  exact (Matrix.spectralNorm_mul_le Q A).trans
    ((mul_le_mul_of_nonneg_right hQnorm (Matrix.spectralNorm_nonneg A)).trans_eq (one_mul _))

/-- **Drmač–Saibaba (2018, Lemma 2.1)**: if `Φ : Matrix (Fin N) (Fin r) ℝ` has orthonormal columns
(`hr : r ≤ N`) and `IsStrongRankRevealingQR Φᵀ hr f π Q R`, then for the selected rows
`S = Matrix.colSelectMatrix (Fin N) (Matrix.pivotedRowEmbed hr π)`,
`‖(Sᵀ * Φ)⁻¹‖_2 ≤ √(1 + f^2 * r * (N - r))`. -/
theorem srrqr_inv_l2_opNorm_le {N r : ℕ} (hr : r ≤ N) {Φ : Matrix (Fin N) (Fin r) ℝ}
    (hΦ : Φ.IsOrthonormalCols) {f : ℝ} {π : Equiv.Perm (Fin N)}
    {Q : Matrix (Fin r) (Fin r) ℝ} {R : Matrix (Fin r) (Fin N) ℝ}
    (hQR : IsStrongRankRevealingQR Φᵀ hr f π Q R) :
    let S := Matrix.colSelectMatrix (Fin N) (Matrix.pivotedRowEmbed hr π)
    IsUnit (Sᵀ * Φ) ∧ Matrix.spectralNorm (Sᵀ * Φ)⁻¹ ≤ Real.sqrt (1 + f ^ 2 * r * (N - r)) := by
  rcases hQR with ⟨hQ, hR_trap, hR_diag, hfac, hR₁₁_unit, hbound⟩
  obtain ⟨hSΦ_eq, hSΦ_unit⟩ := IsStrongRankRevealingQR.isUnit_selected
    (⟨hQ, hR_trap, hR_diag, hfac, hR₁₁_unit, hbound⟩ : IsStrongRankRevealingQR Φᵀ hr f π Q R)
  refine ⟨hSΦ_unit, ?_⟩
  let R₁₁ : Matrix (Fin r) (Fin r) ℝ := R.submatrix id (Fin.castLE hr)
  let R₁₂ : Matrix (Fin r) (Fin (N - r)) ℝ := R.submatrix id (trailingColIdx hr)
  let W : Matrix (Fin r) (Fin (N - r)) ℝ := R₁₁⁻¹ * R₁₂
  have hQ_tr_mul : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ
  have hR₁₁_det : IsUnit R₁₁.det := (Matrix.isUnit_iff_isUnit_det R₁₁).mp hR₁₁_unit
  have hRRt : R * Rᵀ = 1 := by
    have hsplit : (Φᵀ.submatrix id π) * (Φᵀ.submatrix id π)ᵀ = Φᵀ * Φ := by
      rw [Matrix.submatrix_id_perm_eq_mul_permMatrix, Matrix.transpose_mul,
        Matrix.transpose_transpose]
      have hPP : (π⁻¹).permMatrix ℝ * ((π⁻¹).permMatrix ℝ)ᵀ = 1 := by
        rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_inv, mul_inv_cancel,
          Matrix.permMatrix_one]
      rw [Matrix.mul_assoc Φᵀ, ← Matrix.mul_assoc ((π⁻¹).permMatrix ℝ), hPP, Matrix.one_mul]
    have hQR_gram : (Q * R) * (Q * R)ᵀ = 1 := by
      rw [← hfac, hsplit, Matrix.isOrthonormalCols_iff.mp hΦ]
    calc R * Rᵀ = (Qᵀ * Q) * R * Rᵀ * (Qᵀ * Q) := by rw [hQ_tr_mul, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * ((Q * R) * (Q * R)ᵀ) * Q := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hQR_gram, Matrix.mul_one]
      _ = 1 := hQ_tr_mul
  have hR_split : R * Rᵀ = R₁₁ * R₁₁ᵀ + R₁₂ * R₁₂ᵀ := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, R₁₁, R₁₂,
      Matrix.submatrix_apply, id_eq]
    have hunion : Finset.univ.image (Fin.castLE hr) ∪ Finset.univ.image (trailingColIdx hr) =
        Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      by_cases hx : x.1 < r
      · left; exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
      · right; exact ⟨⟨x.1 - r, by omega⟩, Fin.ext (by simp; omega)⟩
    have hdisj : Disjoint (Finset.univ.image (Fin.castLE hr))
        (Finset.univ.image (trailingColIdx hr)) := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases Finset.mem_image.mp hx₁ with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨b, _, hab⟩
      have := congrArg Fin.val hab
      simp only [trailingColIdx_val, Fin.val_castLE] at this
      omega
    have hinj₂ : Function.Injective (trailingColIdx hr) := fun a b h ↦ by
      have := congrArg Fin.val h
      simp only [trailingColIdx_val] at this
      exact Fin.ext (by omega)
    calc ∑ j : Fin N, R i j * R k j
        = ∑ x ∈ Finset.univ.image (Fin.castLE hr) ∪ Finset.univ.image (trailingColIdx hr),
            R i x * R k x := by rw [hunion]
      _ = (∑ x ∈ Finset.univ.image (Fin.castLE hr), R i x * R k x) +
            (∑ x ∈ Finset.univ.image (trailingColIdx hr), R i x * R k x) :=
          Finset.sum_union hdisj
      _ = (∑ j : Fin r, R i (Fin.castLE hr j) * R k (Fin.castLE hr j)) +
            (∑ j : Fin (N - r), R i (trailingColIdx hr j) * R k (trailingColIdx hr j)) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hr h),
            Finset.sum_image (fun a _ b _ h ↦ hinj₂ h)]
  have hgram_inv : R₁₁⁻¹ * (R₁₁⁻¹)ᵀ = 1 + W * Wᵀ := by
    have h12 : R₁₁ * R₁₁ᵀ + R₁₂ * R₁₂ᵀ = 1 := hR_split.symm.trans hRRt
    have hmul := congrArg (fun M ↦ R₁₁⁻¹ * M * (R₁₁⁻¹)ᵀ) h12
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one] at hmul
    have hleft : R₁₁⁻¹ * (R₁₁ * R₁₁ᵀ) * (R₁₁⁻¹)ᵀ = 1 := by
      calc R₁₁⁻¹ * (R₁₁ * R₁₁ᵀ) * (R₁₁⁻¹)ᵀ
          = (R₁₁⁻¹ * R₁₁) * (R₁₁ᵀ * (R₁₁ᵀ)⁻¹) := by
            rw [Matrix.transpose_nonsing_inv]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.nonsing_inv_mul R₁₁ hR₁₁_det, Matrix.one_mul,
              Matrix.mul_nonsing_inv R₁₁ᵀ (by simpa using hR₁₁_det)]
    have hright : R₁₁⁻¹ * (R₁₂ * R₁₂ᵀ) * (R₁₁⁻¹)ᵀ = W * Wᵀ := by
      simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hleft, hright] at hmul
    exact hmul.symm
  have hSΦ_inv : ((Matrix.colSelectMatrix (Fin N) (Matrix.pivotedRowEmbed hr π))ᵀ * Φ)⁻¹ =
      Q * (R₁₁⁻¹)ᵀ := by
    have hprod : ((Matrix.colSelectMatrix (Fin N) (Matrix.pivotedRowEmbed hr π))ᵀ * Φ) *
        (Q * (R₁₁⁻¹)ᵀ) = 1 := by
      rw [hSΦ_eq, Matrix.transpose_mul]
      calc (R₁₁ᵀ * Qᵀ) * (Q * (R₁₁⁻¹)ᵀ) = R₁₁ᵀ * (Qᵀ * Q) * (R₁₁⁻¹)ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = R₁₁ᵀ * (R₁₁ᵀ)⁻¹ := by
            rw [hQ_tr_mul, Matrix.mul_one, Matrix.transpose_nonsing_inv]
        _ = 1 := Matrix.mul_nonsing_inv R₁₁ᵀ (by simpa using hR₁₁_det)
    exact Matrix.inv_eq_right_inv hprod
  have hW_norm_sq : Matrix.spectralNorm W ^ 2 ≤ f ^ 2 * r * (N - r) := by
    have hle_frob : Matrix.spectralNorm W ≤ (open scoped Matrix.Norms.Frobenius in ‖W‖) :=
      Matrix.spectralNorm_le_frobenius_norm W
    have hsq1 : Matrix.spectralNorm W ^ 2 ≤
        (open scoped Matrix.Norms.Frobenius in ‖W‖) ^ 2 :=
      pow_le_pow_left₀ (Matrix.spectralNorm_nonneg W) hle_frob 2
    refine hsq1.trans ?_
    rw [frobenius_norm_sq_eq_sum_sq_fin]
    have hterm : ∀ (i : Fin r) (j : Fin (N - r)), W i j ^ 2 ≤ f ^ 2 := fun i j ↦ by
      have habs : |W i j| ≤ f := hbound i j
      have : W i j ^ 2 = |W i j| ^ 2 := (sq_abs _).symm
      rw [this]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∑ i : Fin r, ∑ j : Fin (N - r), W i j ^ 2
        ≤ ∑ _i : Fin r, ∑ _j : Fin (N - r), f ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = f ^ 2 * r * (N - r) := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_sub hr]; ring
  have hsq_inv : Matrix.spectralNorm (R₁₁⁻¹)ᵀ ^ 2 ≤ 1 + f ^ 2 * r * (N - r) := by
    calc Matrix.spectralNorm (R₁₁⁻¹)ᵀ ^ 2
        = Matrix.spectralNorm R₁₁⁻¹ ^ 2 := by rw [Matrix.spectralNorm_transpose]
      _ = Matrix.spectralNorm (R₁₁⁻¹ * (R₁₁⁻¹)ᵀ) := by
          rw [Matrix.spectralNorm_mul_transpose_self]
      _ = Matrix.spectralNorm (1 + W * Wᵀ) := by rw [hgram_inv]
      _ ≤ Matrix.spectralNorm (1 : Matrix (Fin r) (Fin r) ℝ) +
            Matrix.spectralNorm (W * Wᵀ) := Matrix.spectralNorm_add_le _ _
      _ ≤ 1 + Matrix.spectralNorm W ^ 2 := by
          rw [Matrix.spectralNorm_mul_transpose_self]
          exact add_le_add spectralNorm_one_le le_rfl
      _ ≤ 1 + f ^ 2 * r * (N - r) := by linarith
  rw [hSΦ_inv]
  exact (spectralNorm_le_of_orthogonal_mul hQ).trans (Real.le_sqrt_of_sq_le hsq_inv)

end DrmacSaibabaLemma

end Papers.arxiv_2208_09875
