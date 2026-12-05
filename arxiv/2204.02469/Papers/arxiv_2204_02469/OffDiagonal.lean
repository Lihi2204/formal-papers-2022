module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Hamza, Hassan Issa, "Generalized
   Numerical Radius Inequalities for Schatten p-Norms", arXiv:2204.02469,
   https://arxiv.org/abs/2204.02469. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_02469.BlockDiagonal

/-!
# Off-Diagonal 2×2 Block Numerical Radius Inequalities and Triangle Refinement (`arXiv:2204.02469`)

Formalization of Sections 3–4 of Jana Hamza and Hassan Issa, *"Generalized Numerical Radius
Inequalities for Schatten p-Norms"* (`arXiv:2204.02469`, 2022), inside `Papers.arxiv_2204_02469`.
Errata counterexamples and `p ≥ 1` sharpness / non-vacuity witnesses live in
`Papers.arxiv_2204_02469.ErrataWitnesses`.

## Main declarations

- **Section 3 off-diagonal `2 × 2` block inequalities**:
  `pNumericalRadius_fromBlocks_offDiag_exp_mul`, `pNumericalRadius_fromBlocks_offDiag_swap`,
  `pNumericalRadius_fromBlocks_offDiag_bounds`, `pNumericalRadius_cartesian_offDiag_bounds`,
  `pNumericalRadius_eq_sSup_imaginaryPart_exp`, `pNumericalRadius_fromBlocks_skewSymm_le`,
  `pNumericalRadius_fromBlocks_offDiag_le_min`.
- **Section 4 Yamazaki characterization and triangle-inequality refinement**:
  `pNumericalRadius_eq_sSup_real_linComb`,
  `schattenNorm_add_conjTranspose_le_two_mul_pNumericalRadius`,
  `schattenNorm_add_le_pNumericalRadius_offDiag`, `schattenNorm_add_refine_triangle`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.02469`, Sections 3–4):
- : `pNumericalRadius_fromBlocks_offDiag_exp_mul`,
  `pNumericalRadius_fromBlocks_offDiag_swap`.
- : `pNumericalRadius_fromBlocks_offDiag_bounds`.
- Section 3 unlabelled corollary (`cor`): `pNumericalRadius_cartesian_offDiag_bounds`.
- : `pNumericalRadius_eq_sSup_imaginaryPart_exp`.
- : `pNumericalRadius_fromBlocks_skewSymm_le`.
- Section 3 unlabelled theorem (`thm`): `pNumericalRadius_fromBlocks_offDiag_le_min`.
- : `pNumericalRadius_eq_sSup_real_linComb`,
  `schattenNorm_add_conjTranspose_le_two_mul_pNumericalRadius`.
- : `schattenNorm_add_le_pNumericalRadius_offDiag`,
  `schattenNorm_add_refine_triangle`.

## Axioms

Proved in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexStarModule

namespace Papers.arxiv_2204_02469

private lemma two_rpow_one_sub_one_div_mul {p : ℝ} :
    (2 : ℝ) ^ (1 - 1 / p) * (2 : ℝ) ^ (1 / p - 1) = 1 := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (1 - 1 / p) + (1 / p - 1) = 0 by ring,
    Real.rpow_zero]

private lemma two_rpow_one_sub_one_div_eq {p : ℝ} :
    (2 : ℝ) ^ (1 - 1 / p) = 2 / (2 : ℝ) ^ (1 / p) := by
  rw [Real.rpow_sub (by norm_num), Real.rpow_one]

private lemma exp_pi_mul_I_eq : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi, Complex.neg_re, Complex.one_re]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi, Complex.neg_im, Complex.one_im, neg_zero]

private lemma exp_pi_div_two_mul_I_eq :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two, Complex.I_re]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two, Complex.I_im]

private lemma one_div_sqrt_two_mul_self :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma unitary_skew_hadamard (n : Type*) [Fintype n] [DecidableEq n] :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) (-1) 1 1) ∈
      Matrix.unitaryGroup (n ⊕ n) ℂ := by
  let U : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) (-1) 1 1
  have hU_conj : Uᴴ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) 1 (-1) 1 := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_one]
  have hmul : Uᴴ * U = 1 := by
    rw [hU_conj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_sqrt_two_mul_self,
      Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> ring
  have hmul' : U * Uᴴ = 1 := by
    rw [hU_conj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_sqrt_two_mul_self,
      Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> ring
  exact ⟨hmul, hmul'⟩

private lemma unitary_pos_hadamard (n : Type*) [Fintype n] [DecidableEq n] :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) 1 (-1) 1) ∈
      Matrix.unitaryGroup (n ⊕ n) ℂ := by
  let U : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) 1 (-1) 1
  have hU_conj : Uᴴ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) (-1) 1 1 := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_one]
  have hmul : Uᴴ * U = 1 := by
    rw [hU_conj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_sqrt_two_mul_self,
      Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> ring
  have hmul' : U * Uᴴ = 1 := by
    rw [hU_conj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_sqrt_two_mul_self,
      Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> ring
  exact ⟨hmul, hmul'⟩

/-! ### Section 3: Off-Diagonal `2 × 2` Block Matrix Inequalities -/

section Section3

/-- Phase invariance of off-diagonal `p`-numerical radius (`p > 0`):
`ω_p [[0, A], [e^{iθ} B, 0]] = ω_p [[0, A], [B, 0]]`. -/
theorem pNumericalRadius_fromBlocks_offDiag_exp_mul
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p)
    (A B : Matrix n n ℂ) (θ : ℝ) :
    Matrix.pNumericalRadius p
        (Matrix.fromBlocks 0 A (Complex.exp ((θ : ℂ) * Complex.I) • B) 0) =
      Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) := by
  let z : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ / 2)
  have hzz : z * starRingEnd ℂ z = 1 := by
    rw [mul_comm, Complex.conj_mul', hz_norm, Complex.ofReal_one, one_pow]
  have hzz' : starRingEnd ℂ z * z = 1 := by rw [mul_comm, hzz]
  have hstarz : starRingEnd ℂ z = Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    dsimp [z]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
  have hz_phase : z = starRingEnd ℂ z * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hstarz, ← Complex.exp_add]
    dsimp [z]
    congr 1
    push_cast
    ring
  let U : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 1 0 0 (z • (1 : Matrix n n ℂ))
  have hU_conj : Uᴴ = Matrix.fromBlocks 1 0 0 (starRingEnd ℂ z • (1 : Matrix n n ℂ)) := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def]
  have hU : U ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, hU_conj, Matrix.fromBlocks_multiply]
      simp [smul_smul, hzz]
    · rw [Matrix.star_eq_conjTranspose, hU_conj, Matrix.fromBlocks_multiply]
      simp [smul_smul, hzz']
  have hconj : U * Matrix.fromBlocks 0 A B 0 * Uᴴ =
      star z • Matrix.fromBlocks 0 A (Complex.exp ((θ : ℂ) * Complex.I) • B) 0 := by
    rw [hU_conj, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_smul, smul_zero, Complex.star_def]
    congr 1
    · simp
    · simp
    · simp [smul_smul, ← hz_phase]
    · simp
  symm
  rw [← Matrix.pNumericalRadius_unitary_mul_mul_conjTranspose_of_mem p hU
      (Matrix.fromBlocks 0 A B 0),
    hconj, Matrix.pNumericalRadius_smul hp, norm_star, hz_norm, one_mul]

/-- Off-diagonal block swap symmetry (`ω_p [[0, A], [B, 0]] = ω_p [[0, B], [A, 0]]`). -/
theorem pNumericalRadius_fromBlocks_offDiag_swap
    {n : Type*} [Fintype n] [DecidableEq n] (p : ℝ) (A B : Matrix n n ℂ) :
    Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) =
      Matrix.pNumericalRadius p (Matrix.fromBlocks 0 B A 0) := by
  let U : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 1 1 0
  have hU_conj : Uᴴ = U := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero]
  have hU : U ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
    refine ⟨?_, ?_⟩ <;>
    · rw [Matrix.star_eq_conjTranspose, hU_conj, Matrix.fromBlocks_multiply]
      simp
  have hconj : U * Matrix.fromBlocks 0 A B 0 * Uᴴ = Matrix.fromBlocks 0 B A 0 := by
    rw [hU_conj, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  rw [← hconj, Matrix.pNumericalRadius_unitary_mul_mul_conjTranspose_of_mem p hU]

private lemma pNumericalRadius_fromBlocks_offDiag_neg_right
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p) (A B : Matrix n n ℂ) :
    Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A (-B) 0) =
      Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) := by
  have h := pNumericalRadius_fromBlocks_offDiag_exp_mul hp A B Real.pi
  rwa [exp_pi_mul_I_eq, neg_one_smul] at h

/-- **Two-sided sum–difference bounds for off-diagonal `2 × 2` blocks (`1 ≤ p`)**:
`max(ω_p(A + B), ω_p(A - B)) / 2^(1 - 1/p) ≤ ω_p [[0, A], [B, 0]] ≤
(ω_p(A + B) + ω_p(A - B)) / 2^(1 - 1/p)`. -/
theorem pNumericalRadius_fromBlocks_offDiag_bounds
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 1 ≤ p) (A B : Matrix n n ℂ) :
    max (Matrix.pNumericalRadius p (A + B)) (Matrix.pNumericalRadius p (A - B)) /
        (2 : ℝ) ^ (1 - 1 / p) ≤
      Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) ∧
    Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) ≤
      (Matrix.pNumericalRadius p (A + B) + Matrix.pNumericalRadius p (A - B)) /
        (2 : ℝ) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have htwo_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - 1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hlow_sum (X Y : Matrix n n ℂ) :
      Matrix.pNumericalRadius p (X + Y) / (2 : ℝ) ^ (1 - 1 / p) ≤
        Matrix.pNumericalRadius p (Matrix.fromBlocks 0 X Y 0) := by
    have h1 : (2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p (X + Y) ≤
        2 * Matrix.pNumericalRadius p (Matrix.fromBlocks 0 X Y 0) := by
      calc (2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p (X + Y)
          = Matrix.pNumericalRadius p (Matrix.fromBlocks 0 (X + Y) (X + Y) 0) :=
            (pNumericalRadius_fromBlocks_offDiag_self hp0 (X + Y)).symm
        _ = Matrix.pNumericalRadius p
              (Matrix.fromBlocks 0 Y X 0 + Matrix.fromBlocks 0 X Y 0) := by
            congr 1; ext (i | i) (j | j) <;> simp [add_comm]
        _ ≤ Matrix.pNumericalRadius p (Matrix.fromBlocks 0 Y X 0) +
              Matrix.pNumericalRadius p (Matrix.fromBlocks 0 X Y 0) :=
            Matrix.pNumericalRadius_add_le hp _ _
        _ = 2 * Matrix.pNumericalRadius p (Matrix.fromBlocks 0 X Y 0) := by
            rw [pNumericalRadius_fromBlocks_offDiag_swap p Y X]; ring
    rw [div_le_iff₀ htwo_pos, two_rpow_one_sub_one_div_eq, ← mul_div_assoc, le_div_iff₀ h2p_pos,
      mul_comm _ ((2 : ℝ) ^ (1 / p))]
    simpa [mul_comm] using h1
  have hlow_sub : Matrix.pNumericalRadius p (A - B) / (2 : ℝ) ^ (1 - 1 / p) ≤
      Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) := by
    rw [sub_eq_add_neg, ← pNumericalRadius_fromBlocks_offDiag_neg_right hp0 A B]
    exact hlow_sum A (-B)
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ htwo_pos]
    refine max_le ?_ ?_
    · exact (div_le_iff₀ htwo_pos).mp (hlow_sum A B)
    · exact (div_le_iff₀ htwo_pos).mp hlow_sub
  · let U : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) (-1) 1 1
    have hU : U ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := unitary_skew_hadamard n
    have hU_conj : Uᴴ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) 1 (-1) 1 := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_neg,
        Matrix.conjTranspose_one]
    have hconj : U * Matrix.fromBlocks 0 A B 0 * Uᴴ =
        (1 / 2 : ℂ) • Matrix.fromBlocks (-(A + B)) (A - B) (-(A - B)) (A + B) := by
      rw [hU_conj]
      dsimp [U]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        show (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 by
          rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)],
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext (i | i) (j | j) <;> simp <;> ring
    have hsplit : Matrix.fromBlocks (-(A + B)) (A - B) (-(A - B)) (A + B) =
        Matrix.fromBlocks (-(A + B)) 0 0 (A + B) +
          Matrix.fromBlocks 0 (A - B) (-(A - B)) 0 := by
      ext (i | i) (j | j) <;> simp
    have hdiag : Matrix.pNumericalRadius p (Matrix.fromBlocks (-(A + B)) 0 0 (A + B)) ≤
        (2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p (A + B) := by
      refine (pNumericalRadius_fromBlocks_diag_le hp0 (-(A + B)) (A + B)).trans_eq ?_
      rw [Matrix.pNumericalRadius_neg, ← two_mul,
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Matrix.pNumericalRadius_nonneg p _) p),
        ← Real.rpow_mul (Matrix.pNumericalRadius_nonneg p _),
        mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hoff : Matrix.pNumericalRadius p (Matrix.fromBlocks 0 (A - B) (-(A - B)) 0) =
        (2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p (A - B) := by
      rw [pNumericalRadius_fromBlocks_offDiag_neg_right hp0,
        pNumericalRadius_fromBlocks_offDiag_self hp0]
    have hnorm12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    calc Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0)
        = Matrix.pNumericalRadius p (U * Matrix.fromBlocks 0 A B 0 * Uᴴ) :=
          (Matrix.pNumericalRadius_unitary_mul_mul_conjTranspose_of_mem p hU _).symm
      _ = (1 / 2 : ℝ) *
            Matrix.pNumericalRadius p
              (Matrix.fromBlocks (-(A + B)) (A - B) (-(A - B)) (A + B)) := by
          rw [hconj, Matrix.pNumericalRadius_smul hp0, hnorm12]
      _ ≤ (1 / 2 : ℝ) *
            (Matrix.pNumericalRadius p (Matrix.fromBlocks (-(A + B)) 0 0 (A + B)) +
              Matrix.pNumericalRadius p (Matrix.fromBlocks 0 (A - B) (-(A - B)) 0)) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (Matrix.pNumericalRadius_add_le hp _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p (A + B) +
            (2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p (A - B)) :=
          mul_le_mul_of_nonneg_left (add_le_add hdiag hoff.le) (by norm_num)
      _ = (Matrix.pNumericalRadius p (A + B) + Matrix.pNumericalRadius p (A - B)) /
            (2 : ℝ) ^ (1 - 1 / p) := by
          rw [two_rpow_one_sub_one_div_eq]
          field_simp [h2p_pos.ne']

/-- **Cartesian-decomposition off-diagonal bounds (`1 ≤ p`)**:
`ω_p(T) / 2 ≤ (1 / 2^(1 / p)) * ω_p [[0, ℜ T], [ℑ T, 0]] ≤ ω_p(T)`. -/
theorem pNumericalRadius_cartesian_offDiag_bounds
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 1 ≤ p) (T : Matrix n n ℂ) :
    Matrix.pNumericalRadius p T / 2 ≤
        (1 / (2 : ℝ) ^ (1 / p)) *
          Matrix.pNumericalRadius p
            (Matrix.fromBlocks 0 (ℜ T : Matrix n n ℂ) (ℑ T : Matrix n n ℂ) 0) ∧
      (1 / (2 : ℝ) ^ (1 / p)) *
          Matrix.pNumericalRadius p
            (Matrix.fromBlocks 0 (ℜ T : Matrix n n ℂ) (ℑ T : Matrix n n ℂ) 0) ≤
        Matrix.pNumericalRadius p T := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have htwo_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - 1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  let A : Matrix n n ℂ := (ℜ T : Matrix n n ℂ)
  let B : Matrix n n ℂ := (ℑ T : Matrix n n ℂ)
  have hadd : A + Complex.I • B = T := realPart_add_I_smul_imaginaryPart T
  have hsub : A - Complex.I • B = Tᴴ := by
    calc A - Complex.I • B
        = (A + Complex.I • B)ᴴ := by
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
            Complex.conj_I, neg_smul, ← sub_eq_add_neg,
            show Aᴴ = A from (ℜ T).2, show Bᴴ = B from (ℑ T).2]
      _ = Tᴴ := by rw [hadd]
  have hphase : Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A (Complex.I • B) 0) =
      Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) := by
    simpa [exp_pi_div_two_mul_I_eq] using
      pNumericalRadius_fromBlocks_offDiag_exp_mul hp0 A B (Real.pi / 2)
  obtain ⟨hlow, hup⟩ := pNumericalRadius_fromBlocks_offDiag_bounds hp A (Complex.I • B)
  rw [hadd, hsub, Matrix.pNumericalRadius_conjTranspose, hphase] at hlow hup
  rw [max_self] at hlow
  have hprod : (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (1 - 1 / p) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (1 / p) + (1 - 1 / p) = 1 by ring, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · rw [one_div, mul_comm, ← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) h2p_pos]
    have hlow' := (div_le_iff₀ htwo_pos).mp hlow
    calc Matrix.pNumericalRadius p T * (2 : ℝ) ^ (1 / p)
        ≤ (Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) * (2 : ℝ) ^ (1 - 1 / p)) *
            (2 : ℝ) ^ (1 / p) := mul_le_mul_of_nonneg_right hlow' h2p_pos.le
      _ = Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) * 2 := by
          rw [mul_assoc, mul_comm ((2 : ℝ) ^ (1 - 1 / p)), hprod]
  · rw [one_div, inv_mul_le_iff₀ h2p_pos]
    calc Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0)
        ≤ (Matrix.pNumericalRadius p T + Matrix.pNumericalRadius p T) /
            (2 : ℝ) ^ (1 - 1 / p) := hup
      _ = (2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p T := by
          rw [two_rpow_one_sub_one_div_eq]
          field_simp [h2p_pos.ne']
          ring

/-- Real-angle imaginary-part characterization of `ω_p`:
`ω_p(A) = sup_{θ ∈ ℝ} ‖ℑ (e^{iθ} A)‖_p`. -/
theorem pNumericalRadius_eq_sSup_imaginaryPart_exp
    {n : Type*} [Fintype n] [DecidableEq n] (p : ℝ) (A : Matrix n n ℂ) :
    Matrix.pNumericalRadius p A =
      sSup { Matrix.schattenNorm p (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) |
        θ : ℝ } :=
  Matrix.pNumericalRadius_eq_sSup_imaginaryPart_exp p A

/-- Skew-symmetric `2 × 2` block numerical radius bound (`2 ≤ p`):
`ω_p [[X, X], [-X, -X]] ≤ 2 * ω_p(X)`. -/
theorem pNumericalRadius_fromBlocks_skewSymm_le
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 2 ≤ p) (X : Matrix n n ℂ) :
    Matrix.pNumericalRadius p (Matrix.fromBlocks X X (-X) (-X)) ≤
      2 * Matrix.pNumericalRadius p X := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  refine (Matrix.pNumericalRadius_le_iff hp0).mpr fun c hc ↦ ?_
  let M : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks X X (-X) (-X)
  let R : Matrix n n ℂ := (ℜ (c • X) : Matrix n n ℂ)
  let J : Matrix n n ℂ := Complex.I • (ℑ (c • X) : Matrix n n ℂ)
  have hM : (1 / 2 : ℂ) • (c • M + (c • M)ᴴ) = Matrix.fromBlocks R J (-J) (-R) := by
    dsimp [M, R, J]
    rw [Matrix.coe_realPart_eq_half_add_conjTranspose, Matrix.coe_imaginaryPart_eq,
      Matrix.conjTranspose_smul, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg,
      smul_smul]
    have hI : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
      calc Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = 1 / 2 := by rw [Complex.I_mul_I]; norm_num
    rw [hI]
    ext (i | i) (j | j) <;> simp [mul_add, sub_eq_add_neg, add_comm]
  have hR_le : Matrix.schattenNorm p R ≤ Matrix.pNumericalRadius p X := by
    dsimp [R]
    rw [Matrix.coe_realPart_eq_half_add_conjTranspose]
    exact Matrix.schattenNorm_realPart_le_pNumericalRadius hp0 X hc
  have hJ_le : Matrix.schattenNorm p J ≤ Matrix.pNumericalRadius p X := by
    dsimp [J]
    rw [Matrix.schattenNorm_smul hp0, Complex.norm_I, one_mul]
    calc Matrix.schattenNorm p (ℑ (c • X) : Matrix n n ℂ)
        ≤ Matrix.pNumericalRadius p (c • X) :=
          Matrix.schattenNorm_imaginaryPart_le_pNumericalRadius hp0 (c • X)
      _ = Matrix.pNumericalRadius p X := by
          rw [Matrix.pNumericalRadius_smul hp0, hc, one_mul]
  have hnegR : Matrix.schattenNorm p (-R) = Matrix.schattenNorm p R := by
    rw [← neg_one_smul ℂ R, Matrix.schattenNorm_smul hp0, norm_neg, norm_one, one_mul]
  have hnegJ : Matrix.schattenNorm p (-J) = Matrix.schattenNorm p J := by
    rw [← neg_one_smul ℂ J, Matrix.schattenNorm_smul hp0, norm_neg, norm_one, one_mul]
  have hbk := (Matrix.schattenNorm_rpow_fromBlocks_two_le hp R J (-J) (-R)).1
  have hmul := mul_le_mul_of_nonneg_left hbk (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p - 2))
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show (p - 2) + (2 - p) = 0 by ring, Real.rpow_zero, one_mul, ← hM] at hmul
  have hsum : Matrix.schattenNorm p R ^ p + Matrix.schattenNorm p J ^ p +
      Matrix.schattenNorm p (-J) ^ p + Matrix.schattenNorm p (-R) ^ p ≤
      4 * Matrix.pNumericalRadius p X ^ p := by
    rw [hnegR, hnegJ]
    have hRp := Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p R) hR_le hp0.le
    have hJp := Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p J) hJ_le hp0.le
    linarith
  have hpow : Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • M + (c • M)ᴴ)) ^ p ≤
      (2 * Matrix.pNumericalRadius p X) ^ p := by
    calc Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • M + (c • M)ᴴ)) ^ p
        ≤ (2 : ℝ) ^ (p - 2) * (4 * Matrix.pNumericalRadius p X ^ p) :=
          hmul.trans (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num) _))
      _ = (2 : ℝ) ^ p * Matrix.pNumericalRadius p X ^ p := by
          rw [← mul_assoc, show (2 : ℝ) ^ (p - 2) * 4 = (2 : ℝ) ^ p by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (p - 2) + 2 = p by ring]]
      _ = (2 * Matrix.pNumericalRadius p X) ^ p :=
          (Real.mul_rpow (by norm_num) (Matrix.pNumericalRadius_nonneg p X)).symm
  exact (Real.rpow_le_rpow_iff (Matrix.schattenNorm_nonneg p _)
    (mul_nonneg (by norm_num) (Matrix.pNumericalRadius_nonneg p X)) hp0).mp hpow

/-- **Min-coupled off-diagonal `2 × 2` block inequality (`2 ≤ p`)**:
`ω_p [[0, A], [B, 0]] ≤ 2^(1 / p) * min(ω_p(A), ω_p(B)) + min(ω_p(A + B), ω_p(A - B))`. -/
theorem pNumericalRadius_fromBlocks_offDiag_le_min
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 2 ≤ p) (A B : Matrix n n ℂ) :
    Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) ≤
      (2 : ℝ) ^ (1 / p) * min (Matrix.pNumericalRadius p A) (Matrix.pNumericalRadius p B) +
        min (Matrix.pNumericalRadius p (A + B)) (Matrix.pNumericalRadius p (A - B)) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp
  have hsingle (X Y : Matrix n n ℂ) :
      Matrix.pNumericalRadius p (Matrix.fromBlocks 0 X Y 0) ≤
        Matrix.pNumericalRadius p (X + Y) + (2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p Y := by
    let U : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) 1 (-1) 1
    have hU : U ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := unitary_pos_hadamard n
    have hU_conj : Uᴴ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) (-1) 1 1 := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_neg,
        Matrix.conjTranspose_one]
    have hconj : U * Matrix.fromBlocks 0 X Y 0 * Uᴴ =
        (1 / 2 : ℂ) • Matrix.fromBlocks (X + Y) (X - Y) (-(X - Y)) (-(X + Y)) := by
      rw [hU_conj]
      dsimp [U]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        show (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 by
          rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)],
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext (i | i) (j | j) <;> simp <;> ring
    have hsplit : Matrix.fromBlocks (X + Y) (X - Y) (-(X - Y)) (-(X + Y)) =
        Matrix.fromBlocks (X + Y) (X + Y) (-(X + Y)) (-(X + Y)) +
          Matrix.fromBlocks 0 (-(2 : ℂ) • Y) ((2 : ℂ) • Y) 0 := by
      ext (i | i) (j | j) <;> simp [two_smul] <;> ring
    have h2Y : Matrix.pNumericalRadius p (Matrix.fromBlocks 0 (-(2 : ℂ) • Y) ((2 : ℂ) • Y) 0) =
        (2 : ℝ) ^ (1 / p) * (2 * Matrix.pNumericalRadius p Y) := by
      rw [show (-(2 : ℂ) • Y) = -((2 : ℂ) • Y) by simp,
        ← neg_neg (Matrix.fromBlocks 0 (-((2 : ℂ) • Y)) ((2 : ℂ) • Y) 0)]
      have hswap : Matrix.fromBlocks 0 (-((2 : ℂ) • Y)) ((2 : ℂ) • Y) 0 =
          -((2 : ℂ) • Matrix.fromBlocks 0 Y (-Y) 0) := by
        ext (i | i) (j | j) <;> simp
      rw [neg_neg, hswap, Matrix.pNumericalRadius_neg, Matrix.pNumericalRadius_smul hp0,
        show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, pNumericalRadius_fromBlocks_offDiag_neg_right hp0,
        pNumericalRadius_fromBlocks_offDiag_self hp0]
      ring
    have hnorm12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    calc Matrix.pNumericalRadius p (Matrix.fromBlocks 0 X Y 0)
        = Matrix.pNumericalRadius p (U * Matrix.fromBlocks 0 X Y 0 * Uᴴ) :=
          (Matrix.pNumericalRadius_unitary_mul_mul_conjTranspose_of_mem p hU _).symm
      _ = (1 / 2 : ℝ) *
            Matrix.pNumericalRadius p
              (Matrix.fromBlocks (X + Y) (X - Y) (-(X - Y)) (-(X + Y))) := by
          rw [hconj, Matrix.pNumericalRadius_smul hp0, hnorm12]
      _ ≤ (1 / 2 : ℝ) *
            (Matrix.pNumericalRadius p
                (Matrix.fromBlocks (X + Y) (X + Y) (-(X + Y)) (-(X + Y))) +
              Matrix.pNumericalRadius p (Matrix.fromBlocks 0 (-(2 : ℂ) • Y) ((2 : ℂ) • Y) 0)) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (Matrix.pNumericalRadius_add_le hp1 _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (2 * Matrix.pNumericalRadius p (X + Y) +
            (2 : ℝ) ^ (1 / p) * (2 * Matrix.pNumericalRadius p Y)) := by
          rw [h2Y]
          gcongr
          exact pNumericalRadius_fromBlocks_skewSymm_le hp (X + Y)
      _ = Matrix.pNumericalRadius p (X + Y) + (2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p Y := by
          ring
  have hB : Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) ≤
      (2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p B +
        min (Matrix.pNumericalRadius p (A + B)) (Matrix.pNumericalRadius p (A - B)) := by
    have h1 := hsingle A B
    have h2 : Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) ≤
        Matrix.pNumericalRadius p (A - B) + (2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p B := by
      rw [← pNumericalRadius_fromBlocks_offDiag_neg_right hp0 A B, sub_eq_add_neg,
        ← Matrix.pNumericalRadius_neg p B]
      exact hsingle A (-B)
    rcases le_total (Matrix.pNumericalRadius p (A + B))
        (Matrix.pNumericalRadius p (A - B)) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  have hA : Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) ≤
      (2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p A +
        min (Matrix.pNumericalRadius p (A + B)) (Matrix.pNumericalRadius p (A - B)) := by
    have h1 := hsingle B A
    have h2 : Matrix.pNumericalRadius p (Matrix.fromBlocks 0 B A 0) ≤
        Matrix.pNumericalRadius p (B - A) + (2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p A := by
      rw [← pNumericalRadius_fromBlocks_offDiag_neg_right hp0 B A, sub_eq_add_neg,
        ← Matrix.pNumericalRadius_neg p A]
      exact hsingle B (-A)
    rw [← pNumericalRadius_fromBlocks_offDiag_swap p A B, add_comm B A] at h1
    rw [← pNumericalRadius_fromBlocks_offDiag_swap p A B, show B - A = -(A - B) by abel,
      Matrix.pNumericalRadius_neg] at h2
    rcases le_total (Matrix.pNumericalRadius p (A + B))
        (Matrix.pNumericalRadius p (A - B)) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  rcases le_total (Matrix.pNumericalRadius p A) (Matrix.pNumericalRadius p B) with hle | hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]

end Section3

/-! ### Section 4: Yamazaki Characterization and Triangle-Inequality Refinement -/

section Section4

/-- **Yamazaki characterization** of `ω_p`:
`ω_p(A) = sup_{α² + β² = 1} ‖α ℜ A + β ℑ A‖_p`. -/
theorem pNumericalRadius_eq_sSup_real_linComb
    {n : Type*} [Fintype n] [DecidableEq n] (p : ℝ) (A : Matrix n n ℂ) :
    Matrix.pNumericalRadius p A =
      sSup { Matrix.schattenNorm p ((α : ℂ) • (ℜ A : Matrix n n ℂ) +
          (β : ℂ) • (ℑ A : Matrix n n ℂ)) |
        (α : ℝ) (β : ℝ) (_ : α ^ 2 + β ^ 2 = 1) } :=
  Matrix.pNumericalRadius_eq_sSup_real_linComb p A

/-- Hermitian-part estimate (`p > 0`): `‖A + Aᴴ‖_p ≤ 2 * ω_p(A)`. -/
theorem schattenNorm_add_conjTranspose_le_two_mul_pNumericalRadius
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix n n ℂ) :
    Matrix.schattenNorm p (A + Aᴴ) ≤ 2 * Matrix.pNumericalRadius p A :=
  Matrix.schattenNorm_add_conjTranspose_le_two_mul_pNumericalRadius hp A

/-- Lower bound of the triangle-inequality refinement (`p > 0`):
`‖A + B‖_p ≤ 2^(1 - 1/p) * ω_p [[0, A], [Bᴴ, 0]]`. -/
theorem schattenNorm_add_le_pNumericalRadius_offDiag
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p) (A B : Matrix n n ℂ) :
    Matrix.schattenNorm p (A + B) ≤
      (2 : ℝ) ^ (1 - 1 / p) * Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A Bᴴ 0) := by
  let T : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 A Bᴴ 0
  have hT_add : T + Tᴴ = Matrix.fromBlocks 0 (A + B) (Aᴴ + Bᴴ) 0 := by
    dsimp [T]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_conjTranspose]
    ext (i | i) (j | j) <;> simp [add_comm]
  have hnorm_sum : Matrix.schattenNorm p (T + Tᴴ) =
      (2 : ℝ) ^ (1 / p) * Matrix.schattenNorm p (A + B) := by
    rw [hT_add, show Aᴴ + Bᴴ = (A + B)ᴴ from (Matrix.conjTranspose_add A B).symm,
      Matrix.schattenNorm_fromBlocks_offDiag, Matrix.schattenNorm_fromBlocks_diag_conjTranspose hp,
      Matrix.schattenNorm_fromBlocks_diag_self hp]
  have hle := Matrix.schattenNorm_add_conjTranspose_le_two_mul_pNumericalRadius hp T
  rw [hnorm_sum] at hle
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  rw [two_rpow_one_sub_one_div_eq, div_mul_eq_mul_div, le_div_iff₀ h2p_pos,
    mul_comm _ ((2 : ℝ) ^ (1 / p))]
  linarith

/-- **Refinement of the Schatten `p`-norm triangle inequality (`1 ≤ p`)**:
`‖A + B‖_p ≤ 2^(1 - 1/p) * ω_p [[0, A], [Bᴴ, 0]] ≤ ‖A‖_p + ‖B‖_p`. -/
theorem schattenNorm_add_refine_triangle
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 1 ≤ p) (A B : Matrix n n ℂ) :
    Matrix.schattenNorm p (A + B) ≤
        (2 : ℝ) ^ (1 - 1 / p) * Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A Bᴴ 0) ∧
      (2 : ℝ) ^ (1 - 1 / p) * Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A Bᴴ 0) ≤
        Matrix.schattenNorm p A + Matrix.schattenNorm p B := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨schattenNorm_add_le_pNumericalRadius_offDiag hp0 A B, ?_⟩
  rw [pNumericalRadius_fromBlocks_offDiag_eq_sSup hp0 A Bᴴ, ← mul_assoc,
    two_rpow_one_sub_one_div_mul, one_mul]
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro _ ⟨θ, rfl⟩
  rw [Matrix.conjTranspose_conjTranspose]
  calc Matrix.schattenNorm p
        (Complex.exp ((θ : ℂ) * Complex.I) • A + Complex.exp (-(θ : ℂ) * Complex.I) • B)
      ≤ Matrix.schattenNorm p (Complex.exp ((θ : ℂ) * Complex.I) • A) +
          Matrix.schattenNorm p (Complex.exp (-(θ : ℂ) * Complex.I) • B) :=
        Matrix.schattenNorm_add_le hp _ _
    _ = Matrix.schattenNorm p A + Matrix.schattenNorm p B := by
        rw [Matrix.schattenNorm_smul hp0, Matrix.schattenNorm_smul hp0,
          Complex.norm_exp_ofReal_mul_I,
          show Complex.exp (-(θ : ℂ) * Complex.I) =
            Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) by simp,
          Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]

end Section4

end Papers.arxiv_2204_02469
