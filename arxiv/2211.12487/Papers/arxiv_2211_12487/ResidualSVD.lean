module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doruk Aksoy, David J. Gorsich, Shravan
   Veerapaneni, Alex A. Gorodetsky, "An Incremental Tensor Train Decomposition Algorithm",
   arXiv:2211.12487, https://arxiv.org/abs/2211.12487, DOI: https://doi.org/10.1137/22m1537734.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12487.TensorBasis
import PaperLib.Analysis.Matrix.CompactSVD

/-!
# Tolerance-Truncated SVD of Orthogonal Residuals

Constructive minimal-rank tolerance-truncated singular value factorizations (`ResidualSVD`,
`residualSVD`) on arbitrary finite matrix index types under standard Lean axioms, built from
`Matrix.canonicalThinSVD` (`PaperLib.Analysis.Matrix.CompactSVD`).

## Main declarations

* `Papers.arxiv_2211_12487.ResidualSVD`: low-rank factorization `R = matU * matV + residual`
  with orthonormal left singular vectors `matU`, column-space inclusion `matU = R * C`, residual
  orthogonality `matUᵀ * residual = 0`, and Frobenius error bound `‖residual‖ ≤ tol`.
* `Papers.arxiv_2211_12487.ResidualSVD.orth_left`,
  `Papers.arxiv_2211_12487.ResidualSVD.orth_left_residual`,
  `Papers.arxiv_2211_12487.ResidualSVD.appendCols_orth`,
  `Papers.arxiv_2211_12487.ResidualSVD.rank_pos_of_lt_norm`
* `Papers.arxiv_2211_12487.exists_residualSVD_minimal`,
  `Papers.arxiv_2211_12487.residualSVD`,
  `Papers.arxiv_2211_12487.exists_residualSVD`,
  `Papers.arxiv_2211_12487.residualSVD_rank_eq_zero_of_norm_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.12487`):
* Section 3.1 (Algorithm 1 Lines 7 and 14, `\eqref{eq:svdfirst}`, `\eqref{eq:coreexpansion}`)
* Section 3.2 (`\eqref{eq:residualfirstdimension}`, `\eqref{eq:proof1}`)

## Formalization Notes

See `README.md#formalization-notes` regarding `\eqref{eq:svdfirst}` (`‖E_i^k‖_F ≤ ε_i` vs
`‖E_i^k‖_F = ε_i`).
-/

public section

namespace Papers.arxiv_2211_12487

open scoped Matrix Matrix.Norms.Frobenius
open Matrix

/-- Low-rank tolerance-`tol` truncated SVD factorization of `R : Matrix m n ℝ` into
`R = matU * matV + residual` with `matUᵀ * matU = 1`, column-space containment `matU = R * C`,
`matUᵀ * residual = 0`, and `‖residual‖_F ≤ tol`. -/
structure ResidualSVD {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m n ℝ) (tol : ℝ) where
  /-- Number of retained singular vectors. -/
  rank : ℕ
  /-- Retained left singular vectors `U_R ∈ ℝ^{m × rank}`. -/
  matU : Matrix m (Fin rank) ℝ
  /-- Scaled right singular factor `V_R ∈ ℝ^{rank × n}`. -/
  matV : Matrix (Fin rank) n ℝ
  /-- Truncation residual `E = R - U_R * V_R`. -/
  residual : Matrix m n ℝ
  /-- Orthonormality of the retained left singular vectors. -/
  orthonormal_U : matU.IsOrthonormalCols
  /-- Exact matrix decomposition `R = matU * matV + residual`. -/
  decomp : R = matU * matV + residual
  /-- Left singular vectors belong to the column space of `R`, ensuring `Uᵀ * matU = 0` whenever
  `Uᵀ * R = 0`. -/
  col_factor : ∃ C : Matrix n (Fin rank) ℝ, matU = R * C
  /-- Orthogonality `matUᵀ * residual = 0`. -/
  orth_U_residual : matUᵀ * residual = 0
  /-- Frobenius norm bound `‖residual‖_F ≤ tol`. -/
  residual_bound : ‖residual‖ ≤ tol

/-- Whenever `Uᵀ * R = 0`, the left singular vectors `svd.matU` are orthogonal to `U`. -/
theorem ResidualSVD.orth_left {m n r : Type*} [Fintype m] [Fintype n]
    {R : Matrix m n ℝ} {tol : ℝ} (svd : ResidualSVD R tol) {U : Matrix m r ℝ}
    (horth : Uᵀ * R = 0) : Uᵀ * svd.matU = 0 := by
  obtain ⟨C, hC⟩ := svd.col_factor
  rw [hC, ← Matrix.mul_assoc, horth, Matrix.zero_mul]

/-- Whenever `Uᵀ * R = 0`, the truncation residual `svd.residual` remains orthogonal to `U`. -/
theorem ResidualSVD.orth_left_residual {m n r : Type*} [Fintype m] [Fintype n]
    {R : Matrix m n ℝ} {tol : ℝ} (svd : ResidualSVD R tol) {U : Matrix m r ℝ}
    (horth : Uᵀ * R = 0) : Uᵀ * svd.residual = 0 := by
  have hR : svd.residual = R - svd.matU * svd.matV := eq_sub_of_add_eq' svd.decomp.symm
  rw [hR, Matrix.mul_sub, horth, zero_sub, ← Matrix.mul_assoc, svd.orth_left horth,
    Matrix.zero_mul, neg_zero]

/-- Whenever `Uᵀ * R = 0` and `U.IsOrthonormalCols`, the augmented basis `appendCols U svd.matU`
has orthonormal columns and satisfies `(appendCols U svd.matU)ᵀ * svd.residual = 0`. -/
theorem ResidualSVD.appendCols_orth {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}
    {R : Matrix m n ℝ} {tol : ℝ} (svd : ResidualSVD R tol) {U : Matrix m (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (horth : Uᵀ * R = 0) :
    (appendCols U svd.matU).IsOrthonormalCols ∧
      (appendCols U svd.matU)ᵀ * svd.residual = 0 := by
  refine ⟨isOrthonormalCols_appendCols hU svd.orthonormal_U (svd.orth_left horth), ?_⟩
  rw [transpose_appendCols, appendRows_mul, svd.orth_left_residual horth, svd.orth_U_residual]
  ext i j
  refine Fin.addCases (fun a ↦ by simp) (fun b ↦ by simp) i

/-- Whenever `tol < ‖R‖_F`, any tolerance-`tol` truncated SVD of `R` must retain at least one
singular vector (`0 < svd.rank`). -/
theorem ResidualSVD.rank_pos_of_lt_norm {m n : Type*} [Fintype m] [Fintype n]
    {R : Matrix m n ℝ} {tol : ℝ} (svd : ResidualSVD R tol) (hlt : tol < ‖R‖) :
    0 < svd.rank := by
  by_contra h0
  have hr0 : svd.rank = 0 := Nat.eq_zero_of_not_pos h0
  have hprod0 : svd.matU * svd.matV = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    exact Fin.elim0 (Fin.cast hr0 k)
  have hR : R = svd.residual := svd.decomp.trans (by rw [hprod0, zero_add])
  have hnorm : ‖R‖ = ‖svd.residual‖ := congrArg Norm.norm hR
  linarith [svd.residual_bound, hnorm]

private lemma residual_orth_col_of_tsvd {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    (D : CompactSVD m n (min m n))
    (hD : D.IsOrderedThinSVD R) (k : ℕ) (hk : k ≤ min m n) :
    let U_R : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i j ↦ D.U i (Fin.castLE hk j)
    let V_R : Matrix (Fin k) (Fin n) ℝ :=
      Matrix.of fun j l ↦ D.s (Fin.castLE hk j) * D.V l (Fin.castLE hk j)
    let E : Matrix (Fin m) (Fin n) ℝ := R - U_R * V_R
    U_R.IsOrthonormalCols ∧ R = U_R * V_R + E ∧ U_Rᵀ * E = 0 ∧
      ‖E‖ ^ 2 = ∑ q ∈ Finset.univ.filter (fun q : Fin (min m n) ↦ k ≤ q.1), D.s q ^ 2 := by
  intro U_R V_R E
  have hU : U_R.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hdot := hD.1.dotProduct_col_U (Fin.castLE hk a) (Fin.castLE hk b)
    simpa [U_R, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply,
      (Fin.castLE_injective hk).eq_iff] using hdot
  have hUV : U_Rᵀ * (U_R * V_R) = V_R := by
    rw [← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul]
  have hUR : U_Rᵀ * R = V_R := by
    ext j l
    rw [Matrix.mul_apply, hD.1.2.2.2]
    simp_rw [Matrix.transpose_apply, U_R, Matrix.of_apply, CompactSVD.eval_apply]
    calc ∑ i : Fin m, D.U i (Fin.castLE hk j) *
            ∑ q : Fin (min m n), D.U i q * D.s q * D.V l q
        = ∑ q : Fin (min m n),
            (∑ i : Fin m, D.U i (Fin.castLE hk j) * D.U i q) * (D.s q * D.V l q) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ q : Fin (min m n),
            (if Fin.castLE hk j = q then (1 : ℝ) else 0) * (D.s q * D.V l q) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← hD.1.dotProduct_col_U (Fin.castLE hk j) q]
          rfl
      _ = D.s (Fin.castLE hk j) * D.V l (Fin.castLE hk j) := by
          rw [Finset.sum_eq_single (Fin.castLE hk j)]
          · simp
          · intro q _ hq
            simp [Ne.symm hq]
          · intro h
            exact False.elim (h (Finset.mem_univ _))
  have horth : U_Rᵀ * E = 0 := by
    dsimp [E]
    rw [Matrix.mul_sub, hUR, hUV, sub_self]
  have hnormSq :
      ‖E‖ ^ 2 = ∑ q ∈ Finset.univ.filter (fun q : Fin (min m n) ↦ k ≤ q.1), D.s q ^ 2 := by
    have hsub : ‖R‖ ^ 2 = ∑ q : Fin (min m n), D.s q ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, hD.1.sum_sq_eq_sum_sq_entries]
    have hURVR : ‖V_R‖ ^ 2 =
        ∑ q ∈ Finset.univ.filter (fun q : Fin (min m n) ↦ q.1 < k), D.s q ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      have hVcol (j : Fin k) : ∑ l : Fin n, (V_R j l) ^ 2 = D.s (Fin.castLE hk j) ^ 2 := by
        have hdot := hD.1.dotProduct_col_V (Fin.castLE hk j) (Fin.castLE hk j)
        simp only [↓reduceIte, dotProduct] at hdot
        calc ∑ l : Fin n, (V_R j l) ^ 2
            = D.s (Fin.castLE hk j) ^ 2 *
                ∑ l : Fin n, D.V l (Fin.castLE hk j) * D.V l (Fin.castLE hk j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              dsimp [V_R]
              ring
          _ = D.s (Fin.castLE hk j) ^ 2 := by rw [hdot, mul_one]
      simp_rw [hVcol]
      symm
      refine Finset.sum_bij (fun q hq ↦ (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin k))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) hab))
        (fun j _ ↦ ⟨Fin.castLE hk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hpyth := pythagoras_orthCols_add hU V_R horth
    have hRU : U_R * V_R + E = R := by
      dsimp [E]; abel
    rw [hRU, hsub, hURVR] at hpyth
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin (min m n))))
      (p := fun q : Fin (min m n) ↦ q.1 < k) (fun q ↦ D.s q ^ 2)
    have hpart :
        Finset.univ.filter (fun q : Fin (min m n) ↦ ¬ q.1 < k) =
          Finset.univ.filter (fun q : Fin (min m n) ↦ k ≤ q.1) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [hpart] at hsplit
    linarith
  exact ⟨hU, by dsimp [E]; abel, horth, hnormSq⟩

/-- Existence of a minimal-rank tolerance-`tol` truncated SVD factorization of any real matrix
`R : Matrix m n ℝ` for non-negative tolerance `0 ≤ tol`, returning `rank = 0` whenever
`‖R‖_F ≤ tol`. -/
theorem exists_residualSVD_minimal {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m n ℝ) {tol : ℝ} (htol : 0 ≤ tol) :
    ∃ svd : ResidualSVD R tol, (‖R‖ ≤ tol → svd.rank = 0) := by
  classical
  let em := Fintype.equivFin m
  let en := Fintype.equivFin n
  let R' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ := R.submatrix em.symm en.symm
  let D := Matrix.canonicalThinSVD R'
  have hD : D.IsOrderedThinSVD R' := Matrix.isOrderedThinSVD_canonicalThinSVD R'
  let P : ℕ → Prop := fun k ↦
    ∃ hk : k ≤ min (Fintype.card m) (Fintype.card n),
      (∀ j : Fin k, 0 < D.s (Fin.castLE hk j)) ∧
      ∑ q ∈ Finset.univ.filter (fun q : Fin (min (Fintype.card m) (Fintype.card n)) ↦ k ≤ q.1),
        D.s q ^ 2 ≤ tol ^ 2
  let kMax := (Finset.univ.filter
    (fun q : Fin (min (Fintype.card m) (Fintype.card n)) ↦ 0 < D.s q)).card
  have hkMax_le : kMax ≤ min (Fintype.card m) (Fintype.card n) := by
    simpa [kMax] using Finset.card_filter_le
      (Finset.univ : Finset (Fin (min (Fintype.card m) (Fintype.card n)))) _
  have hkMax_pos : ∀ j : Fin kMax, 0 < D.s (Fin.castLE hkMax_le j) := by
    intro j
    have hlt : j.1 < R'.rank := by
      have hcard := hD.card_pos_eq_rank
      have hj := j.isLt
      dsimp [kMax] at hj
      omega
    exact (hD.singularValues_pos_iff_lt_rank (Fin.castLE hkMax_le j)).mpr hlt
  have hkMax_tail_zero :
      ∑ q ∈ Finset.univ.filter (fun q : Fin (min (Fintype.card m) (Fintype.card n)) ↦ kMax ≤ q.1),
        D.s q ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hge : kMax ≤ q.1 := (Finset.mem_filter.mp hq).2
    have hrank : R'.rank ≤ q.1 := by
      have hk := hD.card_pos_eq_rank
      dsimp [kMax] at hge
      omega
    have hnot : ¬ (0 < D.s q) := by
      rw [hD.singularValues_pos_iff_lt_rank q]
      exact not_lt.mpr hrank
    have hzero : D.s q = 0 := le_antisymm (not_lt.mp hnot) (hD.1.2.2.1 q)
    rw [hzero, zero_pow two_ne_zero]
  have hex : ∃ k, P k := ⟨kMax, hkMax_le, hkMax_pos, by rw [hkMax_tail_zero]; exact sq_nonneg tol⟩
  let k := Nat.find hex
  have hkP : P k := Nat.find_spec hex
  have hk_le : k ≤ min (Fintype.card m) (Fintype.card n) := hkP.1
  have hk_pos : ∀ j : Fin k, 0 < D.s (Fin.castLE hk_le j) := hkP.2.1
  have hk_tail :
      ∑ q ∈ Finset.univ.filter (fun q : Fin (min (Fintype.card m) (Fintype.card n)) ↦ k ≤ q.1),
        D.s q ^ 2 ≤ tol ^ 2 := hkP.2.2
  have htsvd := residual_orth_col_of_tsvd R' D hD k hk_le
  rcases htsvd with ⟨hU', hdecomp', horth', hE_norm⟩
  let U_R' : Matrix (Fin (Fintype.card m)) (Fin k) ℝ :=
    Matrix.of fun i j ↦ D.U i (Fin.castLE hk_le j)
  let V_R' : Matrix (Fin k) (Fin (Fintype.card n)) ℝ :=
    Matrix.of fun j l ↦ D.s (Fin.castLE hk_le j) * D.V l (Fin.castLE hk_le j)
  let E' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ := R' - U_R' * V_R'
  let C' : Matrix (Fin (Fintype.card n)) (Fin k) ℝ :=
    Matrix.of fun l j ↦ D.V l (Fin.castLE hk_le j) / D.s (Fin.castLE hk_le j)
  have hcol' : U_R' = R' * C' := by
    ext i j
    have hmulVec := congrFun (hD.1.mulVec_col_V (Fin.castLE hk_le j)) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmulVec
    rw [Matrix.mul_apply]
    calc U_R' i j = D.U i (Fin.castLE hk_le j) := rfl
      _ = (D.s (Fin.castLE hk_le j) * D.U i (Fin.castLE hk_le j)) / D.s (Fin.castLE hk_le j) := by
          have hs0 : D.s (Fin.castLE hk_le j) ≠ 0 := (hk_pos j).ne'
          field_simp [hs0]
      _ = (∑ l : Fin (Fintype.card n), R' i l * D.V l (Fin.castLE hk_le j)) /
            D.s (Fin.castLE hk_le j) := by
          rw [hmulVec]
      _ = ∑ l : Fin (Fintype.card n),
            R' i l * (D.V l (Fin.castLE hk_le j) / D.s (Fin.castLE hk_le j)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
  let U_R : Matrix m (Fin k) ℝ := U_R'.submatrix em id
  let V_R : Matrix (Fin k) n ℝ := V_R'.submatrix id en
  let E : Matrix m n ℝ := E'.submatrix em en
  let C : Matrix n (Fin k) ℝ := C'.submatrix en id
  have hR_eq : R = R'.submatrix em en := by
    ext i j; simp [R']
  have hU_orth : U_R.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    have hsub := Matrix.isOrthonormalCols_iff.mp hU'
    ext a b
    have hab := congrFun (congrFun hsub a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hab ⊢
    rw [← hab]
    exact em.sum_comp fun x ↦ D.U x (Fin.castLE hk_le a) * D.U x (Fin.castLE hk_le b)
  have hUV_eq : U_R * V_R = (U_R' * V_R').submatrix em en := by
    ext i l
    simp [U_R, V_R, Matrix.mul_apply]
  have hdecomp : R = U_R * V_R + E := by
    rw [hR_eq, hUV_eq]
    ext i l
    simp only [Matrix.add_apply, Matrix.submatrix_apply, E]
    exact congrFun (congrFun hdecomp' (em i)) (en l)
  have hcol : U_R = R * C := by
    ext i j
    rw [hR_eq]
    simp only [U_R, C, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    have hmul := congrFun (congrFun hcol' (em i)) j
    rw [Matrix.mul_apply] at hmul
    rw [hmul]
    exact (en.sum_comp fun x ↦ R' (em i) x * C' x j).symm
  have horth : U_Rᵀ * E = 0 := by
    ext a b
    have hsub := congrFun (congrFun horth' a) (en b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hsub ⊢
    rw [← hsub]
    exact em.sum_comp fun x ↦ U_R' x a * E' x (en b)
  have hbound : ‖E‖ ≤ tol := by
    refine (sq_le_sq₀ (norm_nonneg E) htol).mp ?_
    have hEsq : ‖E‖ ^ 2 = ‖E'‖ ^ 2 := frobenius_norm_sq_reindexed em en E'
    rw [hEsq, hE_norm]
    exact hk_tail
  refine ⟨⟨k, U_R, V_R, E, hU_orth, hdecomp, ⟨C, hcol⟩, horth, hbound⟩, fun hR ↦ ?_⟩
  have hP0 : P 0 := by
    refine ⟨Nat.zero_le _, fun j ↦ Fin.elim0 j, ?_⟩
    have hfilt : Finset.univ.filter
        (fun q : Fin (min (Fintype.card m) (Fintype.card n)) ↦ 0 ≤ q.1) = Finset.univ := by
      ext q; simp
    rw [hfilt, hD.1.sum_sq_eq_sum_sq_entries, ← frobenius_norm_sq_eq_sum_sq,
      frobenius_norm_sq_reindexed em.symm en.symm R]
    exact pow_le_pow_left₀ (norm_nonneg R) hR 2
  exact Nat.eq_zero_of_le_zero (Nat.find_min' hex hP0)

/-- Constructive minimal-rank tolerance-`tol` truncated SVD factorization of `R : Matrix m n ℝ` for
`0 ≤ tol`. -/
noncomputable def residualSVD {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m n ℝ) {tol : ℝ} (htol : 0 ≤ tol) :
    ResidualSVD R tol :=
  (exists_residualSVD_minimal R htol).choose

/-- Existence of a tolerance-`tol` truncated SVD factorization `ResidualSVD R tol` for any real
matrix `R : Matrix m n ℝ` and `0 ≤ tol`. -/
theorem exists_residualSVD {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m n ℝ) {tol : ℝ} (htol : 0 ≤ tol) :
    Nonempty (ResidualSVD R tol) :=
  ⟨residualSVD R htol⟩

/-- When `‖R‖_F ≤ tol`, `residualSVD R htol` returns zero retained singular vectors (`rank = 0`). -/
theorem residualSVD_rank_eq_zero_of_norm_le {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m n ℝ) {tol : ℝ} (htol : 0 ≤ tol) (hR : ‖R‖ ≤ tol) :
    (residualSVD R htol).rank = 0 :=
  (exists_residualSVD_minimal R htol).choose_spec hR

end Papers.arxiv_2211_12487
