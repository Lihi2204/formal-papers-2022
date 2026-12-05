module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Agterberg, Jeremias Sulam,
   "Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms",
   arXiv:2202.04061v1 (v1), https://arxiv.org/abs/2202.04061. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04061.PreliminaryBounds

/-!
# Orthogonal-Complement Sylvester Series Concentration Bound

Block-covariance identities and infinite-order Sylvester series concentration for the orthogonal
principal-submatrix component $J_2 = \Sigma_{JJ}^\perp \tilde U_J =
U_\perp \Lambda_\perp U_\perp^\top \tilde U_J$ in row $(2 \to \infty)$ norm for Joshua Agterberg
and Jeremias Sulam, *Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms*
(`arXiv:2202.04061v1`), formalized in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_04061.supportRowProj`: coordinate row-selection matrix
  $E_J \in \mathbb{R}^{J \times p}$ extracting rows in $J$.
* `Papers.arxiv_2202_04061.perp_pow_mul_sampleCov_sub_mul_restrictRows`,
  `Papers.arxiv_2202_04061.perp_pow_mul_sampleCov_sub_mul_restrictRows_eq_bilin`: two-block and
  compact single-bilinear-form identities for
  $(\Sigma_{JJ}^\perp)^m (\hat\Sigma_{JJ} - \Sigma_{JJ}) U_J$.
* `Papers.arxiv_2202_04061.perpBilinBadEvent`, `Papers.arxiv_2202_04061.perpBadEvent`,
  `Papers.arxiv_2202_04061.perpBoundConst`: explicit countable-union failure event and
  closed-form prefactor $C_\perp(K)$ for the orthogonal-complement series bound.
* `Papers.arxiv_2202_04061.lem_perp_bound_event`, `Papers.arxiv_2202_04061.lem_perp_bound`,
  `Papers.arxiv_2202_04061.lem_perp_bound_compl`: high-probability $(2 \to \infty)$ norm bounds
  for $\Sigma_{JJ}^\perp \tilde U_J$ and $U_\perp \Lambda_\perp U_\perp^\top \tilde U_J$ at rate
  $\mathcal{E}_4 \lambda_k$ with failure probability at most $4 p^{-4} \le 4 p^{-3}$.

## Source correspondence

* `main.tex`, Lemma 6 (, lines 817--827)
  and Section B.4 (, lines 1542--1828).

## Formalization Notes

* None in this module.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2202_04061

/-! ### 1. Coordinate Row Selection and Block / Bilinear Covariance Identities -/

section BlockAndBilinearIdentities

/-- Coordinate row-selection matrix $E_J \in \mathbb{R}^{J \times p}$ with $(E_J)_{i, u} = 1$ for
$u = i$ and $0$ otherwise, satisfying $E_J M E_J^\top = M_{JJ}$. -/
def supportRowProj {p : ℕ} (J : Finset (Fin p)) : Matrix J (Fin p) ℝ :=
  Matrix.of fun (i : J) (u : Fin p) ↦ if i.1 = u then 1 else 0

/-- Definitional expansion of `supportRowProj`. -/
theorem supportRowProj_def {p : ℕ} (J : Finset (Fin p)) :
    supportRowProj J = Matrix.of fun (i : J) (u : Fin p) ↦ if i.1 = u then 1 else 0 := by rfl

/-- Entrywise evaluation of `supportRowProj`. -/
@[simp, grind =]
theorem supportRowProj_apply {p : ℕ} (J : Finset (Fin p)) (i : J) (u : Fin p) :
    supportRowProj J i u = if i.1 = u then 1 else 0 := by rfl

/-- Conjugating any $p \times p$ matrix by `supportRowProj J` extracts its $J \times J$ principal
submatrix. -/
theorem supportRowProj_mul_mul_transpose {p : ℕ} (J : Finset (Fin p))
    (M : Matrix (Fin p) (Fin p) ℝ) :
    supportRowProj J * M * (supportRowProj J)ᵀ =
      M.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, supportRowProj_apply,
    Matrix.submatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, mul_ite, mul_one, mul_zero]

/-- Under `IsSparseLeadingEigenframe S J k U`, embedding `restrictRows J U` via
`(supportRowProj J)ᵀ` recovers `U`. -/
theorem supportRowProj_transpose_mul_restrictRows {p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ} (hU : IsSparseLeadingEigenframe S J k U) :
    (supportRowProj J)ᵀ * restrictRows J U = U := by
  ext u j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, supportRowProj_apply, restrictRows_apply,
    ite_mul, one_mul, zero_mul]
  by_cases hu : u ∈ J
  · rw [Finset.sum_eq_single ⟨u, hu⟩]
    · simp
    · exact fun r _ hne ↦ by simp [show r.1 ≠ u from fun h ↦ hne (Subtype.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero (fun r _ ↦ by simp [show r.1 ≠ u from fun h ↦ hu (h ▸ r.2)]),
      hU.2.2 u hu j]

/-- The transpose of `supportRowProj J` has orthonormal columns, hence `supportRowProj J` has
spectral norm at most $1$. -/
theorem supportRowProj_spectralNorm_le_one {p : ℕ} (J : Finset (Fin p)) :
    Matrix.spectralNorm (supportRowProj J) ≤ 1 := by
  have horth : (supportRowProj J)ᵀ.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]; ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, supportRowProj_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases h : i₁ = i₂
    · subst h; simp
    · simp [h, show i₂.1 ≠ i₁.1 from fun hv ↦ h (Subtype.ext hv.symm)]
  rw [← Matrix.spectralNorm_transpose]; exact horth.spectralNorm_le_one

/-- Two-block expansion of $(\Sigma_{JJ}^\perp)^m (\hat\Sigma_{JJ}(\omega) - \Sigma_{JJ}) U_J$
under `IsSparseLeadingEigenframe S J k U`, proved under standard Lean axioms: the two blocks
ending in $(\Sigma^{1/2})_{J J^c}^\top U_J$ vanish identically. -/
theorem perp_pow_mul_sampleCov_sub_mul_restrictRows {Ω : Type*} {n p k : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ}
    (hU : IsSparseLeadingEigenframe S J k U) (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) (m : ℕ) :
    let S_perp := sigmaSubmatrixPerp S J k U
    let U_J := restrictRows J U
    let S_sqrt_JJ : Matrix J J ℝ := (CFC.sqrt S).submatrix Subtype.val Subtype.val
    let S_sqrt_JJc := sigmaSqrtOffDiag S J
    let D := noiseSampleGram Y ω - 1
    let D_JJ : Matrix J J ℝ := D.submatrix Subtype.val Subtype.val
    let D_JcJ : Matrix (Jᶜ : Finset (Fin p)) J ℝ := D.submatrix Subtype.val Subtype.val
    S_perp ^ m *
        ((sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p) Subtype.val) * U_J =
      S_perp ^ m * (S_sqrt_JJ * D_JJ * S_sqrt_JJ + S_sqrt_JJc * D_JcJ * S_sqrt_JJ) * U_J := by
  intro S_perp U_J S_sqrt_JJ S_sqrt_JJc D D_JJ D_JcJ
  have hblocks :
      ((sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p) Subtype.val) * U_J =
        (S_sqrt_JJ * D_JJ * S_sqrt_JJ + S_sqrt_JJc * D_JcJ * S_sqrt_JJ) * U_J := by
    rw [sampleCov_sub_eq_sqrt_mul_noiseSampleGram_sub_one hU.1 Y ω,
      sqrt_mul_mul_sqrt_submatrix_blocks S (noiseSampleGram Y ω - 1) J]
    dsimp only [U_J, S_sqrt_JJ, S_sqrt_JJc, D, D_JJ, D_JcJ]
    simp only [Matrix.add_mul, Matrix.mul_assoc, sigmaSqrtOffDiag_transpose_mul_eq_zero hU,
      Matrix.mul_zero, add_zero]
  rw [Matrix.mul_assoc (S_perp ^ m), hblocks, Matrix.mul_assoc (S_perp ^ m)]

/-- Single-bilinear-form factorization of
$(\Sigma_{JJ}^\perp)^m (\hat\Sigma_{JJ}(\omega) - \Sigma_{JJ}) U_J$ as
$((\Sigma_{JJ}^\perp)^m E_J \Sigma^{1/2}) (n^{-1} Y(\omega)^\top Y(\omega) - I_p)
(\Sigma^{1/2} U)$ under `IsSparseLeadingEigenframe S J k U`, proved under standard Lean axioms. -/
theorem perp_pow_mul_sampleCov_sub_mul_restrictRows_eq_bilin {Ω : Type*} {n p k : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ}
    (hU : IsSparseLeadingEigenframe S J k U) (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) (m : ℕ) :
    sigmaSubmatrixPerp S J k U ^ m *
        ((sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p) Subtype.val) *
        restrictRows J U =
      (sigmaSubmatrixPerp S J k U ^ m * supportRowProj J * CFC.sqrt S) *
        (noiseSampleGram Y ω - 1) * (CFC.sqrt S * U) := by
  rw [sampleCov_sub_eq_sqrt_mul_noiseSampleGram_sub_one hU.1 Y ω,
    ← supportRowProj_mul_mul_transpose J
      (CFC.sqrt S * (noiseSampleGram Y ω - 1) * CFC.sqrt S)]
  simp only [Matrix.mul_assoc, supportRowProj_transpose_mul_restrictRows hU]

end BlockAndBilinearIdentities

/-! ### 2. Polynomial-Geometric Finite Sums and Countable Failure Event -/

section SeriesHelpersAndEvents

private lemma sum_range_succ_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    (∑ r ∈ Finset.range N, ((r : ℝ) + 1) * q ^ r) ≤ ((1 - q)⁻¹) ^ 2 := by
  have htel : (1 - q) ^ 2 * (∑ r ∈ Finset.range N, ((r : ℝ) + 1) * q ^ r) =
      1 - q ^ N * (1 + (N : ℝ) * (1 - q)) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; push_cast; ring
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hrem : 0 ≤ q ^ N * (1 + (N : ℝ) * (1 - q)) := by positivity
  have hprod := mul_le_mul_of_nonneg_left (by linarith :
    (1 - q) ^ 2 * (∑ r ∈ Finset.range N, ((r : ℝ) + 1) * q ^ r) ≤ 1) (sq_nonneg (1 - q)⁻¹)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h1q.ne', one_pow, one_mul, mul_one] at hprod

private lemma sum_range_binom_two_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    (∑ s ∈ Finset.range N, (((s : ℝ) + 2) * ((s : ℝ) + 1) / 2) * q ^ s) ≤ ((1 - q)⁻¹) ^ 3 := by
  have htel : (1 - q) ^ 3 * (∑ s ∈ Finset.range N, (((s : ℝ) + 2) * ((s : ℝ) + 1) / 2) * q ^ s) =
      1 - q ^ N * (1 + (N : ℝ) * (1 - q) + (N : ℝ) * ((N : ℝ) + 1) / 2 * (1 - q) ^ 2) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; push_cast; ring
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hrem : 0 ≤ q ^ N *
      (1 + (N : ℝ) * (1 - q) + (N : ℝ) * ((N : ℝ) + 1) / 2 * (1 - q) ^ 2) := by positivity
  have hmul : (1 - q) ^ 3 *
      (∑ s ∈ Finset.range N, (((s : ℝ) + 2) * ((s : ℝ) + 1) / 2) * q ^ s) ≤ 1 := by linarith
  have hprod := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ ((1 - q)⁻¹) ^ 3)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h1q.ne', one_pow, one_mul, mul_one] at hprod

private lemma le_of_forall_le_add_mul_five_sevenths_pow {a b : ℝ} (c : ℝ)
    (h : ∀ N : ℕ, a ≤ b + c * (5 / 7 : ℝ) ^ (N + 1)) : a ≤ b := by
  by_contra! hlt
  have hgrow : ∀ N : ℕ, 1 + (N : ℝ) * (2 / 5 : ℝ) ≤ (7 / 5 : ℝ) ^ N := fun N ↦ by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [pow_succ']
      have := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 7 / 5)
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨N, hN⟩ := exists_nat_gt ((5 / 2 : ℝ) * (c / (a - b)))
  have hdiff : 0 < a - b := sub_pos.mpr hlt
  have hpow_gt : c / (a - b) < (7 / 5 : ℝ) ^ (N + 1) :=
    (by push_cast; linarith : c / (a - b) < 1 + ((N + 1 : ℕ) : ℝ) * (2 / 5 : ℝ)).trans_le
      (hgrow (N + 1))
  have h2 := mul_lt_mul_of_pos_right hpow_gt (by positivity : (0 : ℝ) < (5 / 7 : ℝ) ^ (N + 1))
  rw [← mul_pow, show (7 / 5 : ℝ) * (5 / 7) = 1 by norm_num, one_pow] at h2
  have h3 := mul_lt_mul_of_pos_left h2 hdiff
  rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hdiff.ne'] at h3
  linarith [h N]

private lemma sum_range_exp_neg_succ_le_one (N : ℕ) :
    (∑ r ∈ Finset.range N, Real.exp (-((r + 1 : ℕ) : ℝ))) ≤ 1 := by
  let q : ℝ := Real.exp (-1)
  have hq_nn : 0 ≤ q := Real.exp_nonneg (-1)
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have he_inv : Real.exp 1 * q = 1 := by dsimp only [q]; rw [← Real.exp_add]; norm_num
  have h2q : 2 * q ≤ 1 := by nlinarith [Real.exp_pos (-1)]
  have h1q_pos : 0 < 1 - q := by linarith
  have hgeom : (1 - q) * (∑ r ∈ Finset.range N, q ^ r) = 1 - q ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hterm : ∀ r : ℕ, Real.exp (-((r + 1 : ℕ) : ℝ)) = q * q ^ r := fun r ↦ by
    dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have h1 : (1 - q) * (∑ r ∈ Finset.range N, q ^ r) ≤ 1 := by
    rw [hgeom]; linarith [pow_nonneg hq_nn N]
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h1q_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ h1q_pos.ne', one_mul, mul_one] at h2
  exact (mul_le_mul_of_nonneg_left h2 hq_nn).trans
    (by rw [← div_eq_mul_inv, div_le_one h1q_pos]; linarith)

private lemma measureReal_iUnion_nat_le_of_le_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {E : ℕ → Set Ω} {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ r : ℕ, P.real (E r) ≤ c * Real.exp (-((r + 1 : ℕ) : ℝ))) :
    P.real (⋃ r : ℕ, E r) ≤ c := by
  have hPE : ∀ r : ℕ, P (E r) ≤ ENNReal.ofReal (c * Real.exp (-((r + 1 : ℕ) : ℝ))) := fun r ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (E r)), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (hE r)
  have htsum : (∑' r : ℕ, P (E r)) ≤ ENNReal.ofReal c := by
    rw [ENNReal.tsum_eq_iSup_nat, iSup_le_iff]; intro N
    refine (Finset.sum_le_sum fun r _ ↦ hPE r).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ by positivity, ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (sum_range_exp_neg_succ_le_one N) hc).trans_eq (mul_one c))
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_iUnion_le E).trans htsum)).trans_eq
    (ENNReal.toReal_ofReal hc)

/-- Closed-form prefactor $C_\perp(K) = 7282 K^2 + 384 C_{\mathrm{spec}}(K)^2$ for the
orthogonal-complement Sylvester series concentration bound. -/
def perpBoundConst (K : ℝ) : ℝ := 7282 * K ^ 2 + 384 * specConcConst K ^ 2

/-- Definitional expansion of `perpBoundConst`. -/
theorem perpBoundConst_def (K : ℝ) :
    perpBoundConst K = 7282 * K ^ 2 + 384 * specConcConst K ^ 2 := by rfl

/-- Nonnegativity of `perpBoundConst K` for every $K \in \mathbb{R}$. -/
theorem perpBoundConst_nonneg (K : ℝ) : 0 ≤ perpBoundConst K := by
  rw [perpBoundConst_def]; positivity

/-- Strict positivity of `perpBoundConst K` whenever $K > 0$. -/
theorem perpBoundConst_pos {K : ℝ} (hK : 0 < K) : 0 < perpBoundConst K := by
  rw [perpBoundConst_def]; positivity

/-- Failure event at series index $r \in \mathbb{N}$ (corresponding to power $m = r + 1$) for
uniform max-entry concentration of
$((\Sigma_{JJ}^\perp)^{r+1} E_J \Sigma^{1/2}) (n^{-1} Y^\top Y - I_p) (\Sigma^{1/2} U)$. -/
noncomputable def perpBilinBadEvent {Ω : Type*} {n p : ℕ} (K : ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ)
    (r : ℕ) : Set Ω :=
  let L := 4 * Real.log (p : ℝ) + Real.log (J.card : ℝ) + Real.log (k : ℝ) + ((r + 1 : ℕ) : ℝ)
  let A := sigmaSubmatrixPerp S J k U ^ (r + 1) * supportRowProj J * CFC.sqrt S
  {ω | ∃ i j, K ^ 2 * (eigenval S k ^ (r + 1) * Real.sqrt (eigenval S 0)) *
      Real.sqrt (eigenval S 0) * (256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ))) <
    |(A * (noiseSampleGram Y ω - 1) * (CFC.sqrt S * U) : Matrix J (Fin k) ℝ) i j|}

/-- Definitional expansion of `perpBilinBadEvent`. -/
theorem perpBilinBadEvent_def {Ω : Type*} {n p : ℕ} (K : ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ)
    (r : ℕ) :
    perpBilinBadEvent K S Y J k U r =
      let L :=
        4 * Real.log (p : ℝ) + Real.log (J.card : ℝ) + Real.log (k : ℝ) + ((r + 1 : ℕ) : ℝ)
      let A := sigmaSubmatrixPerp S J k U ^ (r + 1) * supportRowProj J * CFC.sqrt S
      {ω | ∃ i j, K ^ 2 * (eigenval S k ^ (r + 1) * Real.sqrt (eigenval S 0)) *
          Real.sqrt (eigenval S 0) * (256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ))) <
        |(A * (noiseSampleGram Y ω - 1) * (CFC.sqrt S * U) : Matrix J (Fin k) ℝ) i j|} := by rfl

/-- Combined failure event `spectralBadEvent K S Y J ∪ ⋃ r : ℕ, perpBilinBadEvent K S Y J k U r`
for the orthogonal-complement Sylvester series bound. -/
noncomputable def perpBadEvent {Ω : Type*} {n p : ℕ} (K : ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ) :
    Set Ω :=
  spectralBadEvent K S Y J ∪ ⋃ r : ℕ, perpBilinBadEvent K S Y J k U r

/-- Definitional expansion of `perpBadEvent`. -/
theorem perpBadEvent_def {Ω : Type*} {n p : ℕ} (K : ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ) :
    perpBadEvent K S Y J k U =
      spectralBadEvent K S Y J ∪ ⋃ r : ℕ, perpBilinBadEvent K S Y J k U r := by rfl

/-- Inclusion of `spectralBadEvent` inside `perpBadEvent`. -/
theorem spectralBadEvent_subset_perpBadEvent {Ω : Type*} {n p : ℕ} (K : ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ)
    (U : Matrix (Fin p) (Fin k) ℝ) :
    spectralBadEvent K S Y J ⊆ perpBadEvent K S Y J k U :=
  Set.subset_union_left

/-- Membership negation characterization for `perpBadEvent`. -/
@[simp]
theorem notMem_perpBadEvent_iff {Ω : Type*} {n p : ℕ} {K : ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    {Y : Fin n → Fin p → Ω → ℝ} {J : Finset (Fin p)} {k : ℕ} {U : Matrix (Fin p) (Fin k) ℝ}
    {ω : Ω} :
    ω ∉ perpBadEvent K S Y J k U ↔
      ω ∉ spectralBadEvent K S Y J ∧ ∀ r : ℕ, ω ∉ perpBilinBadEvent K S Y J k U r := by
  simp [perpBadEvent_def, Set.mem_iUnion]

end SeriesHelpersAndEvents

/-! ### 3. High-Probability Concentration of the Orthogonal-Complement Series -/

section OrthogonalSeriesBound

private lemma maxRowEuclideanNorm_zero_mat {α β : Type*} [Fintype α] [Fintype β] :
    (0 : Matrix α β ℝ).maxRowEuclideanNorm = 0 := by
  refine le_antisymm (((0 : Matrix α β ℝ).maxRowEuclideanNorm_le_iff_rowL2Norm le_rfl).mpr
    fun i ↦ ?_) (Matrix.maxRowEuclideanNorm_nonneg _)
  rw [((0 : Matrix α β ℝ).rowL2Norm_eq_zero_iff i).mpr rfl]

private lemma maxRowEuclideanNorm_add_le {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β ℝ) :
    (A + B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm + B.maxRowEuclideanNorm :=
  ((A + B).maxRowEuclideanNorm_le_iff_rowL2Norm
    (add_nonneg A.maxRowEuclideanNorm_nonneg B.maxRowEuclideanNorm_nonneg)).mpr fun i ↦
    (Matrix.rowL2Norm_add_le A B i).trans
      (add_le_add (A.rowL2Norm_le_maxRowEuclideanNorm i) (B.rowL2Norm_le_maxRowEuclideanNorm i))

private lemma maxRowEuclideanNorm_sum_le {ι α β : Type*} [Fintype α] [Fintype β] (s : Finset ι)
    (f : ι → Matrix α β ℝ) :
    (∑ x ∈ s, f x).maxRowEuclideanNorm ≤ ∑ x ∈ s, (f x).maxRowEuclideanNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, maxRowEuclideanNorm_zero_mat]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (maxRowEuclideanNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma spectralNorm_pow_succ_le {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (r : ℕ) :
    Matrix.spectralNorm (M ^ (r + 1)) ≤ Matrix.spectralNorm M ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ M (r + 1), pow_succ (Matrix.spectralNorm M) (r + 1)]
    exact (Matrix.spectralNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (Matrix.spectralNorm_nonneg M))

private lemma spectralNorm_cfc_sqrt_eq {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) : Matrix.spectralNorm (CFC.sqrt S) = Real.sqrt (eigenval S 0) := by
  have htr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hsq : Matrix.spectralNorm (CFC.sqrt S) ^ 2 = eigenval S 0 := by
    rw [← Matrix.spectralNorm_transpose_mul_self (CFC.sqrt S), htr,
      CFC.sqrt_mul_sqrt_self S hS.nonneg, eigenval_zero_eq_spectralNorm_of_posSemidef hS]
  rw [← hsq, Real.sqrt_sq (Matrix.spectralNorm_nonneg _)]

private lemma perpBilinBadEvent_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)}
    {U : Matrix (Fin p) (Fin k) ℝ} {Y : Fin n → Fin p → Ω → ℝ} {K : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hrand : AssumptionRandomness P K S J k U Y) (r : ℕ) :
    MeasurableSet (perpBilinBadEvent K S Y J k U r) ∧
      P.real (perpBilinBadEvent K S Y J k U r) ≤
        2 * ((p : ℝ) ^ 4)⁻¹ * Real.exp (-((r + 1 : ℕ) : ℝ)) := by
  have ⟨hn, hp, hk1, hks, _, _⟩ := hdim
  have ⟨hU, hY⟩ := hrand
  have hS : S.PosSemidef := hU.1
  let L := 4 * Real.log (p : ℝ) + Real.log (J.card : ℝ) + Real.log (k : ℝ) + ((r + 1 : ℕ) : ℝ)
  let α := eigenval S k ^ (r + 1) * Real.sqrt (eigenval S 0)
  let β := Real.sqrt (eigenval S 0)
  let A := sigmaSubmatrixPerp S J k U ^ (r + 1) * supportRowProj J * CFC.sqrt S
  let B := CFC.sqrt S * U
  rw [perpBilinBadEvent_def]
  refine ⟨measurableSet_exists_bilin_noiseSampleGram_gt_general hY A B α β L, ?_⟩
  have hS0_nn : 0 ≤ eigenval S 0 := eigenval_nonneg_of_posSemidef hS 0
  have hSk_nn : 0 ≤ eigenval S k := eigenval_nonneg_of_posSemidef hS k
  have hα_nn : 0 ≤ α := mul_nonneg (pow_nonneg hSk_nn _) (Real.sqrt_nonneg _)
  have hA_spec : Matrix.spectralNorm A ≤ α := by
    have hperp_pow :
        Matrix.spectralNorm (sigmaSubmatrixPerp S J k U ^ (r + 1)) ≤ eigenval S k ^ (r + 1) :=
      (spectralNorm_pow_succ_le _ r).trans
        (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) (sigmaSubmatrixPerp_props hU).2.2.2 _)
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    rw [spectralNorm_cfc_sqrt_eq hS]
    refine (mul_le_mul_of_nonneg_right ((Matrix.spectralNorm_mul_le _ _).trans
      (mul_le_mul hperp_pow (supportRowProj_spectralNorm_le_one J)
        (Matrix.spectralNorm_nonneg _) (pow_nonneg hSk_nn _)))
      (Real.sqrt_nonneg _)).trans_eq (by simp [α])
  have hA_rows : ∀ i : J, ∑ u : Fin p, (A i u) ^ 2 ≤ α ^ 2 := fun i ↦ by
    rw [← A.rowL2Norm_sq i]
    exact pow_le_pow_left₀ (A.rowL2Norm_nonneg i)
      ((A.rowL2Norm_le_maxRowEuclideanNorm i).trans
        ((maxRowEuclideanNorm_le_spectralNorm A).trans hA_spec)) 2
  have hB_gram : Bᵀ * B = topEigenDiag S k := by
    have htr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
    calc Bᵀ * B = Uᵀ * ((CFC.sqrt S)ᵀ * CFC.sqrt S) * U := by
          dsimp only [B]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * (S * U) := by rw [htr, CFC.sqrt_mul_sqrt_self S hS.nonneg, Matrix.mul_assoc]
      _ = topEigenDiag S k := by
          rw [hU.2.1.2.2, ← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hU.2.1.2.1,
            Matrix.one_mul]
  have hB_cols : ∀ j : Fin k, ∑ v : Fin p, (B v j) ^ 2 ≤ β ^ 2 := fun j ↦ by
    rw [show ∑ v : Fin p, (B v j) ^ 2 = (Bᵀ * B) j j by
      simp [Matrix.mul_apply, Matrix.transpose_apply, sq],
      hB_gram, topEigenDiag_def, Matrix.diagonal_apply_eq]
    dsimp only [β]; rw [Real.sq_sqrt hS0_nn]; exact eigenval_antitone hS (Nat.zero_le j.val)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hp)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hJ_pos : (0 : ℝ) < J.card := Nat.cast_pos.mpr (hk1.trans hks)
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  refine (measureReal_exists_bilin_noiseSampleGram_gt_le_general hn hY A B hα_nn
    (Real.sqrt_nonneg _) hA_rows hB_cols hL_nn).trans_eq ?_
  rw [Fintype.card_coe J, Fintype.card_fin k]
  have hexp4 : Real.exp (4 * Real.log (p : ℝ)) = (p : ℝ) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hp_pos]
  have hexp : Real.exp (-L) =
      ((p : ℝ) ^ 4)⁻¹ * (J.card : ℝ)⁻¹ * (k : ℝ)⁻¹ * Real.exp (-((r + 1 : ℕ) : ℝ)) := by
    dsimp only [L]
    rw [show -(4 * Real.log (p : ℝ) + Real.log (J.card : ℝ) + Real.log (k : ℝ) +
          ((r + 1 : ℕ) : ℝ)) =
        -(4 * Real.log (p : ℝ) + Real.log (J.card : ℝ) + Real.log (k : ℝ)) +
          (-((r + 1 : ℕ) : ℝ)) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_add, Real.exp_add, hexp4, Real.exp_log hJ_pos,
      Real.exp_log hk_pos]
    field_simp [hp_pos.ne', hJ_pos.ne', hk_pos.ne']
  rw [hexp]; field_simp [hJ_pos.ne', hk_pos.ne']

private lemma perp_bilin_term_maxRowEuclideanNorm_le {Ω : Type*} {n p k : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ}
    {Y : Fin n → Fin p → Ω → ℝ} {K : ℝ} (hdim : AssumptionDimensions n p k J.card)
    (hU : IsSparseLeadingEigenframe S J k U) {ω : Ω} {r : ℕ}
    (hω : ω ∉ perpBilinBadEvent K S Y J k U r) :
    (sigmaSubmatrixPerp S J k U ^ (r + 1) *
        ((sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p) Subtype.val) *
        restrictRows J U).maxRowEuclideanNorm ≤
      (1024 * K ^ 2 * eigenval S 0 * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ))) *
        eigenval S k ^ (r + 1) * ((r : ℝ) + 1) := by
  have ⟨hn, hp, hk1, hks, _, hlogn⟩ := hdim
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hJp : J.card ≤ p := J.card_le_univ.trans_eq (Fintype.card_fin p)
  have hlogp_ge : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := half_le_log_of_two_le hp
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := by linarith
  have hlogJ_le : Real.log (J.card : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (hk1.trans hks)) (by exact_mod_cast hJp)
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hk1) (by exact_mod_cast (hks.trans hJp))
  let L := 4 * Real.log (p : ℝ) + Real.log (J.card : ℝ) + Real.log (k : ℝ) + ((r + 1 : ℕ) : ℝ)
  let x := Real.log (p : ℝ) / (n : ℝ)
  have hx_nn : 0 ≤ x := div_nonneg hlogp_nn hn_pos.le
  have hx_le : x ≤ 1 / 4 := by dsimp only [x]; rw [div_le_iff₀ hn_pos]; linarith
  have hx_sqrt : x ≤ (1 / 2 : ℝ) * Real.sqrt x :=
    (sq_le_sq₀ hx_nn (by positivity)).mp (by rw [mul_pow, Real.sq_sqrt hx_nn]; nlinarith)
  have hL_le : L ≤ 8 * ((r : ℝ) + 1) * Real.log (p : ℝ) := by
    dsimp only [L]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hLn_le : L / (n : ℝ) ≤ 8 * ((r : ℝ) + 1) * x := by
    dsimp only [x]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hL_le hn_pos.le
  have hLn_nn : 0 ≤ L / (n : ℝ) := div_nonneg (by dsimp only [L]; positivity) hn_pos.le
  have hsqrt_Ln : Real.sqrt (L / (n : ℝ)) ≤ 3 * ((r : ℝ) + 1) * Real.sqrt x :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      (by rw [Real.sq_sqrt hLn_nn, mul_pow, mul_pow, Real.sq_sqrt hx_nn];
          nlinarith [Nat.cast_nonneg (α := ℝ) r])
  have hquant_le :
      256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ)) ≤
        1024 * ((r : ℝ) + 1) * Real.sqrt x := by
    have h1 : 64 * (L / (n : ℝ)) ≤ 512 * ((r : ℝ) + 1) * x := by linarith
    have h2 := mul_le_mul_of_nonneg_left hx_sqrt (by positivity : 0 ≤ 512 * ((r : ℝ) + 1))
    linarith
  have hS0_nn : 0 ≤ eigenval S 0 := eigenval_nonneg_of_posSemidef hU.1 0
  have hSk_nn : 0 ≤ eigenval S k := eigenval_nonneg_of_posSemidef hU.1 k
  let M := sigmaSubmatrixPerp S J k U ^ (r + 1) *
    ((sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p) Subtype.val) * restrictRows J U
  have hmax : maxEntryNorm M ≤
      1024 * K ^ 2 * eigenval S k ^ (r + 1) * eigenval S 0 * ((r : ℝ) + 1) * Real.sqrt x := by
    refine (maxEntryNorm_le_iff M (by positivity)).mpr fun i j ↦ ?_
    rw [perpBilinBadEvent_def] at hω; simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hω
    have hij := hω i j
    rw [← perp_pow_mul_sampleCov_sub_mul_restrictRows_eq_bilin hU Y ω (r + 1),
      show K ^ 2 * (eigenval S k ^ (r + 1) * Real.sqrt (eigenval S 0)) *
        Real.sqrt (eigenval S 0) = K ^ 2 * eigenval S k ^ (r + 1) *
          (Real.sqrt (eigenval S 0) ^ 2) by ring, Real.sq_sqrt hS0_nn] at hij
    exact hij.trans ((mul_le_mul_of_nonneg_left hquant_le (by positivity)).trans_eq (by ring))
  refine (maxRowEuclideanNorm_le_sqrt_card_mul_maxEntryNorm M).trans ?_
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left hmax (Real.sqrt_nonneg _)).trans_eq ?_
  rw [show Real.sqrt (k : ℝ) * (1024 * K ^ 2 * eigenval S k ^ (r + 1) * eigenval S 0 *
        ((r : ℝ) + 1) * Real.sqrt x) =
      1024 * K ^ 2 * eigenval S 0 * (Real.sqrt (k : ℝ) * Real.sqrt x) *
        eigenval S k ^ (r + 1) * ((r : ℝ) + 1) by ring,
    ← Real.sqrt_mul (Nat.cast_nonneg k),
    show (k : ℝ) * x = (k : ℝ) * Real.log (p : ℝ) / (n : ℝ) by dsimp only [x]; rw [mul_div_assoc]]

private lemma abstract_perp_series_bound {s : Type*} [Fintype s] [DecidableEq s] {k : ℕ}
    {hatS_JJ Δ S_perp : Matrix s s ℝ} {U_J Utilde_J : Matrix s (Fin k) ℝ}
    {Lam tildeLam : Matrix (Fin k) (Fin k) ℝ} {lam0 lamkm1 lamk B1 B2 : ℝ}
    (hlam0 : 0 ≤ lam0) (hlamk : 0 ≤ lamk) (hlamkm1 : 0 < lamkm1)
    (hhalf : lamk ≤ (1 / 2 : ℝ) * lamkm1) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hdecomp : Δ + S_perp = hatS_JJ - U_J * Lam * U_Jᵀ)
    (heig_tilde : hatS_JJ * Utilde_J = Utilde_J * tildeLam)
    (hUJ_orth : U_J.IsOrthonormalCols) (hUtilde_orth : Utilde_J.IsOrthonormalCols)
    (hSperp_orth : S_perp * U_J = 0) (hSperp_norm : Matrix.spectralNorm S_perp ≤ lamk)
    (hΔ_eight : Matrix.spectralNorm Δ ≤ (1 / 8 : ℝ) * lamkm1)
    (hΔ_sq : Matrix.spectralNorm Δ ^ 2 ≤ B2) (hLam_norm : Matrix.spectralNorm Lam ≤ lam0)
    (hinv_tilde : IsUnit tildeLam.det)
    (hinv_norm : Matrix.spectralNorm tildeLam⁻¹ ≤ (8 / 7 : ℝ) / lamkm1)
    (hbilin : ∀ r : ℕ, (S_perp ^ (r + 1) * Δ * U_J).maxRowEuclideanNorm ≤
      B1 * lamk ^ (r + 1) * ((r : ℝ) + 1)) :
    (S_perp * Utilde_J).maxRowEuclideanNorm ≤
      (64 / 9 : ℝ) * B1 * (lamk * lam0 / lamkm1 ^ 2) + 64 * B2 * (lamk * lam0 / lamkm1 ^ 3) := by
  let E : Matrix s s ℝ := Δ + S_perp
  have hSperp_nn : 0 ≤ Matrix.spectralNorm S_perp := Matrix.spectralNorm_nonneg S_perp
  have hΔS_nn : 0 ≤ Matrix.spectralNorm Δ + Matrix.spectralNorm S_perp :=
    add_nonneg (Matrix.spectralNorm_nonneg Δ) hSperp_nn
  have hmid_norm : Matrix.spectralNorm (Lam * U_Jᵀ * Utilde_J) ≤ lam0 := by
    refine (Matrix.spectralNorm_mul_le _ _).trans <| (mul_le_mul (Matrix.spectralNorm_mul_le _ _)
      hUtilde_orth.spectralNorm_le_one (Matrix.spectralNorm_nonneg _)
      (mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))).trans ?_
    rw [Matrix.spectralNorm_transpose, mul_one]
    exact (mul_le_mul hLam_norm hUJ_orth.spectralNorm_le_one (Matrix.spectralNorm_nonneg _)
      hlam0).trans_eq (mul_one lam0)
  have hq1_le : (8 / 7 : ℝ) * lamk / lamkm1 ≤ 4 / 7 := by rw [div_le_iff₀ hlamkm1]; linarith
  have hq2_le :
      (Matrix.spectralNorm Δ + Matrix.spectralNorm S_perp) * ((8 / 7 : ℝ) / lamkm1) ≤ 5 / 7 :=
    (mul_le_mul_of_nonneg_right (by linarith :
      Matrix.spectralNorm Δ + Matrix.spectralNorm S_perp ≤ (5 / 8 : ℝ) * lamkm1)
      (by positivity)).trans_eq (by field_simp [hlamkm1.ne'])
  refine le_of_forall_le_add_mul_five_sevenths_pow lamk fun N ↦ ?_
  have hsylv := congrArg (S_perp * ·)
    (sylvester_telescoping_expansion hdecomp heig_tilde hinv_tilde (N + 1))
  change S_perp * Utilde_J = _ at hsylv
  rw [Matrix.mul_add, Matrix.mul_sum, Finset.sum_range_succ',
    show S_perp * (E ^ 0 * (U_J * Lam * U_Jᵀ) * Utilde_J * (tildeLam⁻¹) ^ (0 + 1)) = 0 by
      rw [pow_zero, Matrix.one_mul,
        show S_perp * ((U_J * Lam * U_Jᵀ) * Utilde_J * (tildeLam⁻¹) ^ 1) =
          (S_perp * U_J) * (Lam * U_Jᵀ * Utilde_J * (tildeLam⁻¹) ^ 1) by
          simp only [Matrix.mul_assoc], hSperp_orth, Matrix.zero_mul],
    add_zero] at hsylv
  have hrem_le :
      (S_perp * (E ^ (N + 1) * Utilde_J * (tildeLam⁻¹) ^ (N + 1))).maxRowEuclideanNorm ≤
        lamk * (5 / 7 : ℝ) ^ (N + 1) := by
    have hE_pow := (spectralNorm_pow_succ_le E N).trans
      (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg E) (Matrix.spectralNorm_add_le Δ S_perp) _)
    have hinv_pow := (spectralNorm_pow_succ_le _ N).trans
      (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hinv_norm _)
    refine (maxRowEuclideanNorm_le_spectralNorm _).trans <|
      (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_mul hSperp_norm ((Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul ((Matrix.spectralNorm_mul_le _ _).trans
          (mul_le_mul hE_pow hUtilde_orth.spectralNorm_le_one
            (Matrix.spectralNorm_nonneg _) (pow_nonneg hΔS_nn _)))
          hinv_pow (Matrix.spectralNorm_nonneg _)
          (mul_nonneg (pow_nonneg hΔS_nn _) zero_le_one)))
        (Matrix.spectralNorm_nonneg _) hlamk).trans ?_
    rw [mul_one, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hΔS_nn (by positivity)) hq2_le _) hlamk
  let c1 := (64 / 49 : ℝ) * B1 * (lamk * lam0 / lamkm1 ^ 2)
  let c2 := (512 / 343 : ℝ) * B2 * (lamk * lam0 / lamkm1 ^ 3)
  let g2 : ℕ → ℝ := fun r ↦
    if r = 0 then 0 else c2 * ((((r : ℝ) + 1) * (r : ℝ) / 2) * (5 / 7 : ℝ) ^ (r - 1))
  have hterm_le : ∀ r : ℕ,
      (S_perp * (E ^ (r + 1) * (U_J * Lam * U_Jᵀ) * Utilde_J *
          (tildeLam⁻¹) ^ (r + 1 + 1))).maxRowEuclideanNorm ≤
        c1 * (((r : ℝ) + 1) * (4 / 7 : ℝ) ^ r) + g2 r := fun r ↦ by
    have hrhs_spec := (Matrix.spectralNorm_mul_le (Lam * U_Jᵀ * Utilde_J)
        ((tildeLam⁻¹) ^ (r + 2))).trans <|
      mul_le_mul hmid_norm ((spectralNorm_pow_succ_le _ (r + 1)).trans
        (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hinv_norm _))
        (Matrix.spectralNorm_nonneg _) hlam0
    have hbinom := perp_binomial_maxRowEuclideanNorm_le (rfl : E = Δ + S_perp) hSperp_orth
      hUJ_orth (Nat.succ_pos r)
    have hp1 : (S_perp ^ (r + 1) * Δ * U_J).maxRowEuclideanNorm *
        (lam0 * ((8 / 7 : ℝ) / lamkm1) ^ (r + 2)) ≤ c1 * (((r : ℝ) + 1) * (4 / 7 : ℝ) ^ r) := by
      have hrhs_nn : 0 ≤ lam0 * ((8 / 7 : ℝ) / lamkm1) ^ (r + 2) :=
        mul_nonneg hlam0 (pow_nonneg (by positivity) (r + 2))
      have hmul1 := mul_le_mul_of_nonneg_right (hbilin r) hrhs_nn
      have hpow47 := pow_le_pow_left₀ (by positivity) hq1_le r
      have halg : (B1 * lamk ^ (r + 1) * ((r : ℝ) + 1)) *
          (lam0 * ((8 / 7 : ℝ) / lamkm1) ^ (r + 2)) =
          (c1 * ((r : ℝ) + 1)) * ((8 / 7 : ℝ) * lamk / lamkm1) ^ r := by
        dsimp only [c1]
        rw [pow_succ lamk r, pow_add ((8 / 7 : ℝ) / lamkm1) r 2,
          show (8 / 7 : ℝ) * lamk / lamkm1 = lamk * ((8 / 7 : ℝ) / lamkm1) by ring, mul_pow]
        set X := lamk ^ r * ((8 / 7 : ℝ) / lamkm1) ^ r
        field_simp [hlamkm1.ne']; ring
      refine hmul1.trans ?_; rw [halg]
      exact (mul_le_mul_of_nonneg_left hpow47
        (by dsimp only [c1]; positivity)).trans_eq (by ring)
    have hp2 :
        (if 2 ≤ r + 1 then Matrix.spectralNorm S_perp *
            (((r + 1 : ℕ) * ((r + 1 : ℕ) - 1) : ℝ) / 2) * Matrix.spectralNorm Δ ^ 2 *
            (Matrix.spectralNorm Δ + Matrix.spectralNorm S_perp) ^ (r + 1 - 2) else 0) *
          (lam0 * ((8 / 7 : ℝ) / lamkm1) ^ (r + 2)) ≤ g2 r := by
      dsimp only [g2]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        have hm2 : 2 ≤ m + 1 + 1 := by omega
        simp only [hm2, ↓reduceIte, Nat.succ_ne_zero]
        rw [show (((m + 1 + 1 : ℕ) * ((m + 1 + 1 : ℕ) - 1) : ℝ) / 2) =
            (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
          show m + 1 + 1 - 2 = m by omega, show m + 1 + 2 = m + 3 by omega,
          show m.succ - 1 = m from rfl,
          mul_assoc (Matrix.spectralNorm S_perp * _ * Matrix.spectralNorm Δ ^ 2)]
        have hfac1 := mul_le_mul (mul_le_mul_of_nonneg_right hSperp_norm
          (by positivity : 0 ≤ (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) / 2)) hΔ_sq
          (sq_nonneg _) (by positivity)
        have hfac2 : (Matrix.spectralNorm Δ + Matrix.spectralNorm S_perp) ^ m *
            (lam0 * ((8 / 7 : ℝ) / lamkm1) ^ (m + 3)) ≤
            lam0 * ((8 / 7 : ℝ) / lamkm1) ^ 3 * (5 / 7 : ℝ) ^ m := by
          rw [show (Matrix.spectralNorm Δ + Matrix.spectralNorm S_perp) ^ m *
              (lam0 * ((8 / 7 : ℝ) / lamkm1) ^ (m + 3)) =
              lam0 * ((8 / 7 : ℝ) / lamkm1) ^ 3 *
                ((Matrix.spectralNorm Δ + Matrix.spectralNorm S_perp) *
                  ((8 / 7 : ℝ) / lamkm1)) ^ m by rw [pow_add _ m 3, mul_pow]; ring]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg hΔS_nn (by positivity)) hq2_le m) (by positivity)
        refine (mul_le_mul hfac1 hfac2 (by positivity) (by positivity)).trans_eq ?_
        dsimp only [c2]; field_simp [hlamkm1.ne']; ring
    rw [show r + 1 + 1 = r + 2 by rfl,
      show S_perp * (E ^ (r + 1) * (U_J * Lam * U_Jᵀ) * Utilde_J * (tildeLam⁻¹) ^ (r + 2)) =
        (S_perp * E ^ (r + 1) * U_J) * ((Lam * U_Jᵀ * Utilde_J) * (tildeLam⁻¹) ^ (r + 2)) by
        simp only [Matrix.mul_assoc]]
    refine (maxRowEuclideanNorm_mul_le _ _).trans <|
      (mul_le_mul hbinom hrhs_spec (Matrix.spectralNorm_nonneg _)
        (add_nonneg (Matrix.maxRowEuclideanNorm_nonneg _) ?_)).trans ?_
    · split_ifs with h2
      · have hsub_nn : 0 ≤ ((r + 1 : ℕ) : ℝ) - 1 :=
          sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ r + 1))
        exact mul_nonneg (mul_nonneg (mul_nonneg hSperp_nn
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hsub_nn) zero_le_two))
          (sq_nonneg _)) (pow_nonneg hΔS_nn _)
      · exact le_rfl
    · rw [add_mul]; exact add_le_add hp1 hp2
  have hsum_bound :
      (∑ r ∈ Finset.range N, (S_perp * (E ^ (r + 1) * (U_J * Lam * U_Jᵀ) * Utilde_J *
        (tildeLam⁻¹) ^ (r + 1 + 1))).maxRowEuclideanNorm) ≤
      (64 / 9 : ℝ) * B1 * (lamk * lam0 / lamkm1 ^ 2) + 64 * B2 * (lamk * lam0 / lamkm1 ^ 3) := by
    have hsum1 : (∑ r ∈ Finset.range N, c1 * (((r : ℝ) + 1) * (4 / 7 : ℝ) ^ r)) ≤
        (64 / 9 : ℝ) * B1 * (lamk * lam0 / lamkm1 ^ 2) := by
      rw [← Finset.mul_sum]
      have hgeom1 := sum_range_succ_mul_pow_le (by norm_num : (0 : ℝ) ≤ 4 / 7) (by norm_num) N
      rw [show ((1 - (4 / 7 : ℝ))⁻¹) ^ 2 = 49 / 9 by norm_num] at hgeom1
      exact (mul_le_mul_of_nonneg_left hgeom1 (by dsimp only [c1]; positivity)).trans_eq
        (by dsimp only [c1]; ring)
    have hsum2 : (∑ r ∈ Finset.range N, g2 r) ≤ 64 * B2 * (lamk * lam0 / lamkm1 ^ 3) := by
      rcases N with _ | N'
      · simp only [Finset.range_zero, Finset.sum_empty]; positivity
      · rw [Finset.sum_range_succ']
        have hg20 : g2 0 = 0 := by simp [g2]
        rw [hg20, add_zero]
        have hrw_s : ∀ m : ℕ, g2 (m + 1) =
            c2 * ((((m : ℝ) + 2) * ((m : ℝ) + 1) / 2) * (5 / 7 : ℝ) ^ m) := fun m ↦ by
          dsimp only [g2]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          push_cast; ring
        simp_rw [hrw_s, ← Finset.mul_sum]
        have hgeom2 :=
          sum_range_binom_two_mul_pow_le (by norm_num : (0 : ℝ) ≤ 5 / 7) (by norm_num) N'
        rw [show ((1 - (5 / 7 : ℝ))⁻¹) ^ 3 = 343 / 8 by norm_num] at hgeom2
        exact (mul_le_mul_of_nonneg_left hgeom2 (by dsimp only [c2]; positivity)).trans_eq
          (by dsimp only [c2]; ring)
    refine (Finset.sum_le_sum fun r _ ↦ hterm_le r).trans ?_
    rw [Finset.sum_add_distrib]; exact add_le_add hsum1 hsum2
  rw [hsylv]
  exact (maxRowEuclideanNorm_add_le _ _).trans
    (add_le_add ((maxRowEuclideanNorm_sum_le _ _).trans hsum_bound) hrem_le)

private lemma perp_deterministic_bound_of_notMem {Ω : Type*} {n p k : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ}
    {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card) (hU : IsSparseLeadingEigenframe S J k U)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε)
    {ω : Ω} (hω : ω ∉ perpBadEvent K S Y J k U) :
    (sigmaSubmatrixPerp S J k U * tildeUJ S Y J k ω).maxRowEuclideanNorm ≤
      perpBoundConst K * (errTerm4 S J n k * eigenval S (k - 1)) := by
  have ⟨hω_spec, hω_bilin⟩ := notMem_perpBadEvent_iff.mp hω
  have ⟨hn, hp, hk1, hks, _, _⟩ := hdim
  have hS : S.PosSemidef := hU.1
  have hconc := notMem_spectralBadEvent_iff.mp hω_spec
  have hdet := eigengaps_deterministic hk1 hU (sampleCov_isHermitian S Y ω) hconc
    heig.1 heig.2.1 heig.2.2
  have hSk_nn : 0 ≤ eigenval S k := hdet.2.1
  have hSkm1_pos : 0 < eigenval S (k - 1) := hdet.2.2.1
  have hS0_nn : 0 ≤ eigenval S 0 := eigenval_nonneg_of_posSemidef hS 0
  set hatS_JJ := (sampleCov S Y ω).submatrix (Subtype.val : J → Fin p) Subtype.val
  set Δ := (sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p) Subtype.val
  have hdecomp : Δ + sigmaSubmatrixPerp S J k U =
      hatS_JJ - restrictRows J U * topEigenDiag S k * (restrictRows J U)ᵀ := by
    ext i j; simp [Δ, hatS_JJ, sigmaSubmatrixPerp_def]
  have ⟨_, hSperp_orth, _, hSperp_norm⟩ := sigmaSubmatrixPerp_props hU
  have hhat_psd : hatS_JJ.PosSemidef := (sampleCov_posSemidef S Y ω).submatrix Subtype.val
  have hlb_tilde : ∀ j : Fin k, (7 / 8 : ℝ) * eigenval S (k - 1) ≤ eigenval hatS_JJ j.val :=
    fun j ↦ hdet.2.2.2.2.2.2.1.trans (eigenval_antitone hhat_psd (by omega : j.val ≤ k - 1))
  have ⟨hinv_tilde, htilde_inv_le, _⟩ :=
    topEigenDiag_inv_props (by positivity : 0 < (7 / 8 : ℝ) * eigenval S (k - 1)) hlb_tilde
  have hUtilde_frame : IsLeadingEigenframe hatS_JJ k (tildeUJ S Y J k ω) := by
    rw [tildeUJ_def]; exact isLeadingEigenframe_leadingEigenframe hhat_psd.isHermitian
      (by rw [Fintype.card_coe]; exact hks)
  have hLam_norm : Matrix.spectralNorm (topEigenDiag S k) ≤ eigenval S 0 := by
    rw [topEigenDiag_def]; refine spectralNorm_diagonal_le hS0_nn fun j ↦ ?_
    rw [abs_of_nonneg (eigenval_nonneg_of_posSemidef hS j.val)]
    exact eigenval_antitone hS (Nat.zero_le j.val)
  set B1 := 1024 * K ^ 2 * eigenval S 0 * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ))
  set B2 := 6 * specConcConst K ^ 2 * eigenval S 0 ^ 2 *
    ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))
  have hB1_nn : 0 ≤ B1 := by dsimp only [B1]; positivity
  have hB2_nn : 0 ≤ B2 := by dsimp only [B2]; positivity
  have hΔ_sq : Matrix.spectralNorm Δ ^ 2 ≤ B2 := by
    have hsq1 := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hconc 2
    rw [spectralConcRadius_def, mul_pow, mul_pow] at hsq1
    exact hsq1.trans <| (mul_le_mul_of_nonneg_left
      (sq_sqrt_div_add_sqrt_log_div_le (hk1.trans hks) hp hn) (by positivity)).trans_eq
        (by dsimp only [B2]; ring)
  have habs := abstract_perp_series_bound hS0_nn hdet.2.1 hSkm1_pos
    (by nlinarith [heig.1, heig.2.2]) hB1_nn hB2_nn hdecomp hUtilde_frame.2.2
    (restrictRows_isOrthonormalCols hU) hUtilde_frame.2.1 hSperp_orth hSperp_norm
    (by linarith [hconc, hdet.2.2.2.2.2.2.2.2.2]) hΔ_sq hLam_norm hinv_tilde
    (htilde_inv_le.trans_eq (by field_simp [hSkm1_pos.ne']))
    (fun r ↦ perp_bilin_term_maxRowEuclideanNorm_le hdim hU (hω_bilin r))
  refine habs.trans ?_
  set t1 := eigenval S k * reducedCondNum S k ^ 2 *
    Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ))
  set t2 := eigenval S k * reducedCondNum S k ^ 3 *
    ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))
  have ht1_nn : 0 ≤ t1 := by dsimp only [t1]; rw [reducedCondNum_def]; positivity
  have ht2_nn : 0 ≤ t2 := by dsimp only [t2]; rw [reducedCondNum_def]; positivity
  rw [show (64 / 9 : ℝ) * B1 * (eigenval S k * eigenval S 0 / eigenval S (k - 1) ^ 2) =
        (65536 / 9 : ℝ) * K ^ 2 * t1 by
      dsimp only [B1, t1]; rw [reducedCondNum_def]; field_simp [hSkm1_pos.ne']; ring,
    show 64 * B2 * (eigenval S k * eigenval S 0 / eigenval S (k - 1) ^ 3) =
        384 * specConcConst K ^ 2 * t2 by
      dsimp only [B2, t2]; rw [reducedCondNum_def]; field_simp [hSkm1_pos.ne']; ring,
    perpBoundConst_def,
    show errTerm4 S J n k * eigenval S (k - 1) = t1 + t2 by
      rw [errTerm4_def]; dsimp only [t1, t2]; field_simp [hSkm1_pos.ne']]
  nlinarith [mul_nonneg (sq_nonneg K) ht1_nn, sq_nonneg K, sq_nonneg (specConcConst K)]

/-- Explicit-event orthogonal-complement Sylvester series concentration bound: under
`AssumptionDimensions`, `AssumptionRandomness`, and `AssumptionEigenvalues`, the event
`perpBadEvent K S Y J k U` is measurable, has probability at most $4 p^{-4} \le 4 p^{-3}$, and
outside it $\|\Sigma_{JJ}^\perp \tilde U_J(\omega)\|_{2 \to \infty} \le
C_\perp(K) \mathcal{E}_4 \lambda_k$, proved under standard Lean axioms. -/
theorem lem_perp_bound_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p k : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ}
    {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card) (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε) :
    MeasurableSet (perpBadEvent K S Y J k U) ∧
      P.real (perpBadEvent K S Y J k U) ≤ 4 * ((p : ℝ) ^ 4)⁻¹ ∧
      P.real (perpBadEvent K S Y J k U) ≤ 4 * ((p : ℝ) ^ 3)⁻¹ ∧
      ∀ ω ∉ perpBadEvent K S Y J k U,
        (sigmaSubmatrixPerp S J k U * tildeUJ S Y J k ω).maxRowEuclideanNorm ≤
          perpBoundConst K * (errTerm4 S J n k * eigenval S (k - 1)) := by
  have ⟨hn, hp, _, _, hJn, hlogn⟩ := hdim
  have : IsProbabilityMeasure P := hrand.2.isProbabilityMeasure
  have hspec := lem_spectral_bound hn hp hrand.2 hrand.1.1 hJn hlogn
  have hseq := fun r : ℕ ↦ perpBilinBadEvent_prob_le hdim hrand r
  have hm_union : MeasurableSet (⋃ r : ℕ, perpBilinBadEvent K S Y J k U r) :=
    MeasurableSet.iUnion fun r ↦ (hseq r).1
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hp)
  have hp_union : P.real (⋃ r : ℕ, perpBilinBadEvent K S Y J k U r) ≤ 2 * ((p : ℝ) ^ 4)⁻¹ :=
    measureReal_iUnion_nat_le_of_le_exp (by positivity) fun r ↦ (hseq r).2
  have hp4 : P.real (perpBadEvent K S Y J k U) ≤ 4 * ((p : ℝ) ^ 4)⁻¹ := by
    rw [perpBadEvent_def]
    exact (measureReal_union_le _ _).trans ((add_le_add hspec.2 hp_union).trans_eq (by ring))
  have hp3 : P.real (perpBadEvent K S Y J k U) ≤ 4 * ((p : ℝ) ^ 3)⁻¹ := by
    refine hp4.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by norm_num))
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    calc (p : ℝ) ^ 3 = (p : ℝ) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) ^ 3 * (p : ℝ) := mul_le_mul_of_nonneg_left hp1 (by positivity)
      _ = (p : ℝ) ^ 4 := (pow_succ (p : ℝ) 3).symm
  exact ⟨perpBadEvent_def K S Y J k U ▸ hspec.1.union hm_union, hp4, hp3,
    fun ω hω ↦ perp_deterministic_bound_of_notMem hdim hrand.1 heig hω⟩

/-- High-probability $(2 \to \infty)$ norm bound on the orthogonal-complement term
$\Sigma_{JJ}^\perp \tilde U_J(\omega)$: under `AssumptionDimensions`, `AssumptionRandomness`, and
`AssumptionEigenvalues`, outside a measurable event of probability at most $4 p^{-4}$ (hence at
most $4 p^{-3}$), $\|\Sigma_{JJ}^\perp \tilde U_J(\omega)\|_{2 \to \infty} \le
C_\perp(K) \mathcal{E}_4 \lambda_k$, proved under standard Lean axioms. -/
theorem lem_perp_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p k : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ}
    {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card) (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ P.real bad ≤ 4 * ((p : ℝ) ^ 4)⁻¹ ∧
      ∀ ω ∉ bad,
        (sigmaSubmatrixPerp S J k U * tildeUJ S Y J k ω).maxRowEuclideanNorm ≤
          perpBoundConst K * (errTerm4 S J n k * eigenval S (k - 1)) := by
  obtain ⟨hm, hp4, _, hbd⟩ := lem_perp_bound_event hdim hrand heig
  exact ⟨perpBadEvent K S Y J k U, hm, hp4, hbd⟩

/-- Exact $(2 \to \infty)$ norm equality between
$U_\perp \mathrm{diag}(d) U_\perp^\top \tilde U_J$ and $\Sigma_{JJ}^\perp \tilde U_J$ for any
spectral completion
$\Sigma_{JJ} = U_J \Lambda_k(\Sigma) U_J^\top + U_\perp \mathrm{diag}(d) U_\perp^\top$. -/
theorem compl_spectral_mul_tildeUJ_maxRowEuclideanNorm_eq {Ω : Type*} {n p k : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ}
    (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) {r : Type*} [Fintype r] [DecidableEq r]
    {Uperp : Matrix J r ℝ} {d : r → ℝ}
    (hdec : S.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) =
      restrictRows J U * topEigenDiag S k * (restrictRows J U)ᵀ +
        Uperp * Matrix.diagonal d * Uperpᵀ) :
    (Uperp * Matrix.diagonal d * Uperpᵀ * tildeUJ S Y J k ω).maxRowEuclideanNorm =
      (sigmaSubmatrixPerp S J k U * tildeUJ S Y J k ω).maxRowEuclideanNorm := by
  rw [sigmaSubmatrixPerp_eq_of_decomp hdec]

/-- Spectral-complement reformulation of the orthogonal-complement $(2 \to \infty)$ norm bound on
$U_\perp \mathrm{diag}(d) U_\perp^\top \tilde U_J(\omega)$ for any spectral completion
$\Sigma_{JJ} = U_J \Lambda_k(\Sigma) U_J^\top + U_\perp \mathrm{diag}(d) U_\perp^\top$, with
failure probability at most $4 p^{-4} \le 4 p^{-3}$, proved under standard Lean axioms. -/
theorem lem_perp_bound_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p k : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ}
    {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card) (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε)
    {r : Type*} [Fintype r] [DecidableEq r] {Uperp : Matrix J r ℝ} {d : r → ℝ}
    (hdec : S.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) =
      restrictRows J U * topEigenDiag S k * (restrictRows J U)ᵀ +
        Uperp * Matrix.diagonal d * Uperpᵀ) :
    MeasurableSet (perpBadEvent K S Y J k U) ∧
      P.real (perpBadEvent K S Y J k U) ≤ 4 * ((p : ℝ) ^ 4)⁻¹ ∧
      P.real (perpBadEvent K S Y J k U) ≤ 4 * ((p : ℝ) ^ 3)⁻¹ ∧
      ∀ ω ∉ perpBadEvent K S Y J k U,
        (Uperp * Matrix.diagonal d * Uperpᵀ * tildeUJ S Y J k ω).maxRowEuclideanNorm ≤
          perpBoundConst K * (errTerm4 S J n k * eigenval S (k - 1)) := by
  obtain ⟨hm, hp4, hp3, hbd⟩ := lem_perp_bound_event hdim hrand heig
  refine ⟨hm, hp4, hp3, fun ω hω ↦ ?_⟩
  rw [compl_spectral_mul_tildeUJ_maxRowEuclideanNorm_eq Y ω hdec]; exact hbd ω hω

end OrthogonalSeriesBound

end Papers.arxiv_2202_04061

end
