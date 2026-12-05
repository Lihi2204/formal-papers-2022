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

public import Papers.arxiv_2201_10397.Conservation2D2V
public import Papers.arxiv_2201_10397.DiscreteProjection1D1V
public import Papers.arxiv_2201_10397.HTFormat2D2V
public import Papers.arxiv_2201_10397.HTFormatDefs
public import Papers.arxiv_2201_10397.HTInner2D2V

/-!
# Naive-HOSVD Conservation Failure Witness (2D2V)

Constructs a verified `Tensor4D 1 1 3 3` witness (`naive_hosvd_violates_conservation_2d2v`)
demonstrating that naive weighted hierarchical HOSVD truncation (`naiveWeightedHosvd2D2V`)
violates all four macroscopic invariants `(discRho2D, discJ1_2D, discJ2_2D, discKappa2D)`, whereas
the conservative 2D2V truncation (`consTrunc2D2V`) preserves them identically
(`algorithm.tex`, Section 4.2).

## Main declarations

- `naive_hosvd_violates_conservation_2d2v`.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open scoped BigOperators Matrix

/-! ### 1. Verified Naive-HOSVD Conservation Failure Witness (`Tensor4D 1 1 3 3`) -/

section NaiveHosvdWitness

private lemma unique_row_svd_props {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Unique m] (A : Matrix m n ℝ) (tol : ℝ)
    (hpos : 0 < ∑ j : n, A default j ^ 2)
    (htol : tol ≤ Real.sqrt (∑ j : n, A default j ^ 2)) :
    leftSvdProj A tol = 1 ∧ A.truncSvdTol tol = A := by
  let s : ℝ := Real.sqrt (∑ j : n, A default j ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = ∑ j : n, A default j ^ 2 := Real.sq_sqrt hpos.le
  let U : Matrix m (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let V : Matrix n (Fin 1) ℝ := Matrix.of fun j _ ↦ A default j / s
  let σ : Fin 1 → ℝ := fun _ ↦ s
  have hA : A = U * Matrix.diagonal σ * Vᴴ := by
    ext i j; rw [Subsingleton.elim i default]
    simp [U, V, σ, Matrix.mul_apply, Matrix.diagonal_apply, mul_div_cancel₀ _ hs_pos.ne']
  have hAT : Aᵀ = V * Matrix.diagonal σ * Uᴴ := by
    ext j i; rw [Subsingleton.elim i default]
    simp [U, V, σ, Matrix.mul_apply, Matrix.diagonal_apply, div_mul_cancel₀ _ hs_pos.ne']
  have hU : Uᴴ * U = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply]
  have hV : Vᴴ * V = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
      Matrix.one_apply_eq]
    simp_rw [← sq, div_pow, ← Finset.sum_div]
    rw [hs_sq, div_self hpos.ne']
  have hσ : ∀ k : Fin 1, 0 ≤ σ k := fun _ ↦ hs_pos.le
  refine ⟨?_, ?_⟩
  · rw [leftSvdProj_def, Matrix.truncSvdProj_eq_of_svd hAT hV hU hσ tol]
    ext i i'; rw [Subsingleton.elim i default, Subsingleton.elim i' default]
    simp [U, Matrix.mul_apply, htol, hpos]
  · refine Matrix.truncSvdTol_eq_self_of_forall_ge (A := A) fun s' hs'_mem ↦ ?_
    rw [Matrix.posSingularValueSet_eq_of_svd hA hU hV hσ] at hs'_mem
    rcases hs'_mem with ⟨_, k, rfl⟩; exact htol

private lemma frobenius_conj_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ j1 : Fin n, ∑ j2 : Fin n, (Q * A * Qᵀ) j1 j2 * (Q * B * Qᵀ) j1 j2 =
      ∑ a : Fin n, ∑ b : Fin n, A a b * B a b := by
  have htr : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      (∑ j1 : Fin n, ∑ j2 : Fin n, X j1 j2 * Y j1 j2) = Matrix.trace (Xᵀ * Y) := fun X Y ↦ by
    rw [Matrix.trace, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j1 _ ↦ by simp [Matrix.mul_apply]
  have hprod : (Q * A * Qᵀ)ᵀ * (Q * B * Qᵀ) = Q * (Aᵀ * B) * Qᵀ := by
    calc (Q * A * Qᵀ)ᵀ * (Q * B * Qᵀ)
        = (Q * Aᵀ * Qᵀ) * (Q * B * Qᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Q * Aᵀ * (Qᵀ * Q) * B * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (Aᵀ * B) * Qᵀ := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [htr, htr, hprod, Matrix.trace_mul_comm (Q * (Aᵀ * B)) Qᵀ, ← Matrix.mul_assoc, hQ,
    Matrix.one_mul]

private lemma conj_matrix_moments_and_proj {v : Fin 3 → ℝ}
    (hsum : 0 < ∑ j : Fin 3, (1 : ℝ) * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner 1 1 (discV3 1 1 v) (discV3 1 1 v))
    (h1v : discWeightedInner 1 1 1 v = 0) (hv2v : discWeightedInner 1 1 (v ^ 2) v = 0)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    let Q := discOrthoBasisMat 1 1 v
    let g : Tensor4D 1 1 3 3 := fun x ↦ (Q * A * Qᵀ) (x 2) (x 3)
    let c₀ := htNormConsts 1 1 v 0
    let c₁ := htNormConsts 1 1 v 1
    let c₂ := htNormConsts 1 1 v 2
    0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
    discRho2D 1 1 g 0 0 = c₀ ^ 2 * A 0 0 ∧
    discJ1_2D 1 1 v g 0 0 = c₀ * c₁ * A 1 0 ∧
    discJ2_2D 1 1 v g 0 0 = c₀ * c₁ * A 0 1 ∧
    discKappa2D 1 1 v v g 0 0 =
      (1 / 2 : ℝ) * c₀ * c₂ * (A 2 0 + A 0 2) + discOrthoConst 1 1 v * c₀ ^ 2 * A 0 0 ∧
    (A 0 0 = 0 → A 1 0 = 0 → A 0 1 = 0 → A 2 0 + A 0 2 = 0 → htLiftProj2D2V 1 1 v g = 0) := by
  intro Q g c₀ c₁ c₂
  have hw : ∀ j : Fin 3, (0 : ℝ) < (1 : Fin 3 → ℝ) j := fun _ ↦ zero_lt_one
  have hQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.isQOrthonormal_def] using
      isQOrthonormal_discOrthoBasisMat zero_lt_one hw hsum hv3 h1v hv2v
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]; rw [htNormConsts_def, discWeightedNorm_def, Real.sqrt_pos]
    exact discWeightedNormSq_discV1_pos zero_lt_one hw
  have hc₁ : 0 < c₁ := by
    dsimp only [c₁]; rw [htNormConsts_def, discWeightedNorm_def, Real.sqrt_pos]
    exact discWeightedNormSq_discV2_pos zero_lt_one hsum
  have hc₂ : 0 < c₂ := by
    dsimp only [c₂]; rw [htNormConsts_def, discWeightedNorm_def, Real.sqrt_pos]; exact hv3
  have hcol0 : ∀ j, (1 : ℝ) = c₀ * Q j 0 := fun j ↦ by
    dsimp only [Q, c₀]; rw [htNormConsts_def]
    simp only [discOrthoBasisMat_apply, discBasisVec_def, Matrix.cons_val_zero, discV1_apply]
    exact (mul_div_cancel₀ 1
      (by simpa [c₀, htNormConsts_def, discBasisVec_def] using hc₀.ne')).symm
  have hcol1 : ∀ j, v j = c₁ * Q j 1 := fun j ↦ by
    dsimp only [Q, c₁]; rw [htNormConsts_def]
    simp only [discOrthoBasisMat_apply, discBasisVec_def, Matrix.cons_val_one]
    exact (mul_div_cancel₀ (v j)
      (by simpa [c₁, htNormConsts_def, discBasisVec_def] using hc₁.ne')).symm
  have hcol2 : ∀ j, v j ^ 2 = c₂ * Q j 2 + discOrthoConst 1 1 v * (c₀ * Q j 0) := fun j ↦ by
    rw [← hcol0 j]; dsimp only [Q, c₂]; rw [htNormConsts_def]
    simp only [discOrthoBasisMat_apply, discBasisVec_def, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, discV3_apply]
    rw [mul_div_cancel₀ _ (by simpa [c₂, htNormConsts_def, discBasisVec_def] using hc₂.ne')]; ring
  have hmat : ∀ (B : Matrix (Fin 3) (Fin 3) ℝ) (j1 j2 : Fin 3),
      (Q * B * Qᵀ) j1 j2 = ∑ a : Fin 3, ∑ b : Fin 3, B a b * (Q j1 a * Q j2 b) :=
    fun B j1 j2 ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let M0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦ if a = 0 ∧ b = 0 then 1 else 0
  let M1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦ if a = 1 ∧ b = 0 then 1 else 0
  let M2 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0
  let M3 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun a b ↦ if (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) then 1 else 0
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hB0 : ∀ j1 j2, (1 : ℝ) = (Q * (c₀ ^ 2 • M0) * Qᵀ) j1 j2 := fun j1 j2 ↦ by
    rw [hmat]; simp only [Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, M0, Matrix.of_apply]
    simp only [Fin.isValue, and_self, ↓reduceIte, h01.symm, h02.symm, false_and,
      and_false, mul_zero, mul_one]
    calc (1 : ℝ) = (c₀ * Q j1 0) * (c₀ * Q j2 0) := by rw [← hcol0 j1, ← hcol0 j2, mul_one]
      _ = _ := by ring
  have hB1 : ∀ j1 j2, v j1 = (Q * ((c₀ * c₁) • M1) * Qᵀ) j1 j2 := fun j1 j2 ↦ by
    rw [hmat]; simp only [Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, M1, Matrix.of_apply]
    simp only [Fin.isValue, and_self, ↓reduceIte, h01, h01.symm, h02.symm, h12.symm,
      false_and, and_false, mul_zero, mul_one]
    calc v j1 = (c₁ * Q j1 1) * (c₀ * Q j2 0) := by rw [← hcol1 j1, ← hcol0 j2, mul_one]
      _ = _ := by ring
  have hB2 : ∀ j1 j2, v j2 = (Q * ((c₀ * c₁) • M2) * Qᵀ) j1 j2 := fun j1 j2 ↦ by
    rw [hmat]; simp only [Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, M2, Matrix.of_apply]
    simp only [Fin.isValue, and_self, ↓reduceIte, h01, h01.symm, h02.symm, h12.symm,
      false_and, and_false, mul_zero, mul_one]
    calc v j2 = (c₀ * Q j1 0) * (c₁ * Q j2 1) := by rw [← hcol0 j1, ← hcol1 j2, one_mul]
      _ = _ := by ring
  have hB3 : ∀ j1 j2, (1 / 2 : ℝ) * (v j1 ^ 2 + v j2 ^ 2) = (Q *
      (((1 / 2 : ℝ) * c₀ * c₂) • M3 + (discOrthoConst 1 1 v * c₀ ^ 2) • M0) * Qᵀ) j1 j2 :=
    fun j1 j2 ↦ by
      rw [hmat]
      simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M3, M0,
        Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, h02, h12, h01.symm,
        h02.symm, false_and, and_false, or_self, or_true, true_or, mul_zero, zero_mul,
        add_zero, zero_add, mul_one]
      calc (1 / 2 : ℝ) * (v j1 ^ 2 + v j2 ^ 2)
          = (1 / 2 : ℝ) * ((c₂ * Q j1 2 + discOrthoConst 1 1 v * (c₀ * Q j1 0)) * (c₀ * Q j2 0) +
              (c₀ * Q j1 0) * (c₂ * Q j2 2 + discOrthoConst 1 1 v * (c₀ * Q j2 0))) := by
            rw [← hcol2 j1, ← hcol2 j2, ← hcol0 j1, ← hcol0 j2]; ring
        _ = _ := by ring
  have hE := frobenius_conj_eq hQ A
  refine ⟨hc₀, hc₁, hc₂, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [discRho2D_apply, discInner2D_def, one_mul, velSlice4D_apply, g, idx4D_two,
      idx4D_three]
    calc ∑ j1 : Fin 3, ∑ j2 : Fin 3, (Q * A * Qᵀ) j1 j2 * (1 : ℝ)
        = ∑ j1 : Fin 3, ∑ j2 : Fin 3, (Q * A * Qᵀ) j1 j2 * (Q * (c₀ ^ 2 • M0) * Qᵀ) j1 j2 :=
          Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by rw [← hB0 j1 j2]
      _ = ∑ a : Fin 3, ∑ b : Fin 3, A a b * (c₀ ^ 2 • M0) a b := hE (c₀ ^ 2 • M0)
      _ = c₀ ^ 2 * A 0 0 := by
          simp [M0, Fin.sum_univ_three, h01.symm, h02.symm]; ring
  · simp only [discJ1_2D_apply, discInner2D_def, one_mul, velSlice4D_apply, g, idx4D_two,
      idx4D_three]
    calc ∑ j1 : Fin 3, ∑ j2 : Fin 3, (Q * A * Qᵀ) j1 j2 * v j1
        = ∑ j1 : Fin 3, ∑ j2 : Fin 3, (Q * A * Qᵀ) j1 j2 * (Q * ((c₀ * c₁) • M1) * Qᵀ) j1 j2 :=
          Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by rw [← hB1 j1 j2]
      _ = ∑ a : Fin 3, ∑ b : Fin 3, A a b * ((c₀ * c₁) • M1) a b := hE ((c₀ * c₁) • M1)
      _ = c₀ * c₁ * A 1 0 := by
          simp [M1, Fin.sum_univ_three, h01.symm, h02.symm]; ring
  · simp only [discJ2_2D_apply, discInner2D_def, one_mul, velSlice4D_apply, g, idx4D_two,
      idx4D_three]
    calc ∑ j1 : Fin 3, ∑ j2 : Fin 3, (Q * A * Qᵀ) j1 j2 * v j2
        = ∑ j1 : Fin 3, ∑ j2 : Fin 3, (Q * A * Qᵀ) j1 j2 * (Q * ((c₀ * c₁) • M2) * Qᵀ) j1 j2 :=
          Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by rw [← hB2 j1 j2]
      _ = ∑ a : Fin 3, ∑ b : Fin 3, A a b * ((c₀ * c₁) • M2) a b := hE ((c₀ * c₁) • M2)
      _ = c₀ * c₁ * A 0 1 := by
          simp [M2, Fin.sum_univ_three, h01, h12.symm]; ring
  · simp only [discKappa2D_apply, discInner2D_def, one_mul, velSlice4D_apply, g, idx4D_two,
      idx4D_three]
    let B3 : Matrix (Fin 3) (Fin 3) ℝ :=
      ((1 / 2 : ℝ) * c₀ * c₂) • M3 + (discOrthoConst 1 1 v * c₀ ^ 2) • M0
    calc ∑ j1 : Fin 3, ∑ j2 : Fin 3, (Q * A * Qᵀ) j1 j2 * ((1 / 2 : ℝ) * (v j1 ^ 2 + v j2 ^ 2))
        = ∑ j1 : Fin 3, ∑ j2 : Fin 3, (Q * A * Qᵀ) j1 j2 * (Q * B3 * Qᵀ) j1 j2 :=
          Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by rw [← hB3 j1 j2]
      _ = ∑ a : Fin 3, ∑ b : Fin 3, A a b * B3 a b := hE B3
      _ = (1 / 2 : ℝ) * c₀ * c₂ * (A 2 0 + A 0 2) + discOrthoConst 1 1 v * c₀ ^ 2 * A 0 0 := by
          simp [B3, M3, M0, Fin.sum_univ_three, h02, h12, h01.symm, h02.symm]; ring
  · intro ha0 ha1 ha2 ha3; ext x
    rw [htLiftProj2D2V_apply, discProj2D2V_apply]
    simp only [Pi.one_apply, mul_one, one_mul, div_one, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    let Mk : Matrix (Fin 3) (Fin 3) ℝ := match k with
      | 0 => M0 | 1 => M1 | 2 => M2 | 3 => (1 / Real.sqrt 2) • M3
    have hk_eq : ∀ j1 j2 : Fin 3, htBasisV2D 1 1 v k j1 j2 = (Q * Mk * Qᵀ) j1 j2 := fun j1 j2 ↦ by
      rw [hmat]; fin_cases k <;>
        simp [Mk, Q, M0, M1, M2, M3, Fin.sum_univ_three, h01, h02, h12, h01.symm, h02.symm,
          h12.symm]; ring
    have hk0 : discWeightedInner2D 1 1 1 1 (velSlice4D g (x 0) (x 1)) (htBasisV2D 1 1 v k) = 0 := by
      simp only [discWeightedInner2D_def, one_mul, Pi.one_apply, mul_one, velSlice4D_apply, g,
        idx4D_two, idx4D_three]
      calc ∑ j1 : Fin 3, ∑ j2 : Fin 3, (Q * A * Qᵀ) j1 j2 * htBasisV2D 1 1 v k j1 j2
          = ∑ j1 : Fin 3, ∑ j2 : Fin 3, (Q * A * Qᵀ) j1 j2 * (Q * Mk * Qᵀ) j1 j2 :=
            Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by rw [hk_eq]
        _ = ∑ a : Fin 3, ∑ b : Fin 3, A a b * Mk a b := hE Mk
        _ = 0 := by
            fin_cases k
            · simp [Mk, M0, Fin.sum_univ_three, h01.symm, h02.symm, ha0]
            · simp [Mk, M1, Fin.sum_univ_three, h01.symm, h02.symm, ha1]
            · simp [Mk, M2, Fin.sum_univ_three, h01, h12.symm, ha2]
            · simp only [Mk, M3, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul,
                Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, h02, h12, h01.symm,
                h02.symm, false_and, and_false, or_self, or_true, true_or, mul_zero,
                add_zero, zero_add, mul_one]
              linear_combination (1 / Real.sqrt 2) * ha3
    rw [hk0, zero_mul]

private lemma witness_C_svd :
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 1], ![0, 0, 2], ![-1, 2, 4]]
    let Uc : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i k ↦
      if k = 0 then (![(1 : ℝ), 2, 5] i / Real.sqrt 30) else (![(1 : ℝ), 2, -1] i / Real.sqrt 6)
    let Vc : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun j k ↦
      if k = 0 then (![(-1 : ℝ), 2, 5] j / Real.sqrt 30) else (![(1 : ℝ), -2, 1] j / Real.sqrt 6)
    C = Uc * Matrix.diagonal ![(5 : ℝ), 1] * Vcᴴ ∧ Ucᴴ * Uc = 1 ∧ Vcᴴ * Vc = 1 ∧
      Uc * Matrix.diagonal ![(5 : ℝ), 0] * Vcᵀ =
        (1 / 6 : ℝ) • Matrix.of ![![(-1 : ℝ), 2, 5], ![-2, 4, 10], ![-5, 10, 25]] := by
  intro C Uc Vc
  have h30 : Real.sqrt 30 * Real.sqrt 30 = 30 := Real.mul_self_sqrt (by norm_num)
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have h30ne : Real.sqrt 30 ≠ 0 := by positivity
  have h6ne : Real.sqrt 6 ≠ 0 := by positivity
  have hmul : ∀ (d : Fin 2 → ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ) (i j : Fin 3),
      (Uc * Matrix.diagonal d * B) i j = Uc i 0 * d 0 * B 0 j + Uc i 1 * d 1 * B 1 j := by
    intro d B i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; rw [hmul]
    fin_cases i <;> fin_cases j <;>
      (simp only [C, Uc, Vc, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one];
        rw [div_mul_eq_mul_div, div_mul_div_comm, div_mul_eq_mul_div, div_mul_div_comm, h30, h6];
        norm_num)
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      (simp only [Uc, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, Matrix.one_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
        field_simp [h30ne, h6ne]; nlinarith [h30, h6])
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      (simp only [Vc, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, Matrix.one_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
        field_simp [h30ne, h6ne]; nlinarith [h30, h6])
  · ext i j; rw [hmul]
    fin_cases i <;> fin_cases j <;>
      (simp only [Uc, Vc, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_mul, add_zero];
        rw [div_mul_eq_mul_div, div_mul_div_comm, h30]; norm_num)

private lemma fin3Rev_v_neg (j : Fin 3) :
    (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) (Equiv.swap (0 : Fin 3) 2 j) =
      -(![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) j := by
  fin_cases j <;> simp [Equiv.swap_apply_def]

/-- **Verified naive-HOSVD conservation failure witness (`Tensor4D 1 1 3 3`)**:
on `v = ![-1, 0, 1]`, `w = 1`, `hv = 1`, `tol = 3`, `Q = discOrthoBasisMat 1 w v`, and
`f(x) = (Q * C * Qᵀ)(x 2, x 3)` with `C = ![![0,0,1], ![0,0,2], ![-1,2,4]]`:
- `htLiftProj2D2V 1 w v f = 0` (`f` has zero `ρ, J₁, J₂, κ`);
- `naiveWeightedHosvd2D2V w f 3 = fun x ↦ (Q * C₁ * Qᵀ) (x 2) (x 3)` where
  `C₁ = (1/6) • ![![-1,2,5], ![-2,4,10], ![-5,10,25]]`;
- all four invariants `(discRho2D, discJ1_2D, discJ2_2D, discKappa2D)` of
  `naiveWeightedHosvd2D2V w f 3` are strictly nonzero;
- whereas `consTrunc2D2V 1 w v f 3` preserves all four invariants (`= 0`). -/
theorem naive_hosvd_violates_conservation_2d2v :
    let v : Fin 3 → ℝ := ![-1, 0, 1]
    let w : Fin 3 → ℝ := 1
    let Q : Matrix (Fin 3) (Fin 3) ℝ := discOrthoBasisMat 1 w v
    let C : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 1], ![0, 0, 2], ![-1, 2, 4]]
    let C₁ : Matrix (Fin 3) (Fin 3) ℝ :=
      (1 / 6 : ℝ) • ![![-1, 2, 5], ![-2, 4, 10], ![-5, 10, 25]]
    let f : Tensor4D 1 1 3 3 := fun x ↦ (Q * C * Qᵀ) (x 2) (x 3)
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
    htLiftProj2D2V 1 w v f = 0 ∧
    discRho2D 1 1 f = 0 ∧ discJ1_2D 1 1 v f = 0 ∧
    discJ2_2D 1 1 v f = 0 ∧ discKappa2D 1 1 v v f = 0 ∧
    naiveWeightedHosvd2D2V w f 3 = (fun x ↦ (Q * C₁ * Qᵀ) (x 2) (x 3)) ∧
    discRho2D 1 1 (naiveWeightedHosvd2D2V w f 3) ≠ 0 ∧
    discJ1_2D 1 1 v (naiveWeightedHosvd2D2V w f 3) ≠ 0 ∧
    discJ2_2D 1 1 v (naiveWeightedHosvd2D2V w f 3) ≠ 0 ∧
    discKappa2D 1 1 v v (naiveWeightedHosvd2D2V w f 3) ≠ 0 ∧
    discRho2D 1 1 (consTrunc2D2V 1 w v f 3) = 0 ∧
    discJ1_2D 1 1 v (consTrunc2D2V 1 w v f 3) = 0 ∧
    discJ2_2D 1 1 v (consTrunc2D2V 1 w v f 3) = 0 ∧
    discKappa2D 1 1 v v (consTrunc2D2V 1 w v f 3) = 0 := by
  intro v w Q C C₁ f
  have hw : ∀ j : Fin 3, (0 : ℝ) < w j := fun _ ↦ zero_lt_one
  have hsum : 0 < ∑ j : Fin 3, w j * (v j) ^ 2 := by simp [Fin.sum_univ_three, w, v]
  have h1v := discWeightedInner_one_right_eq_zero_of_equiv 1
    (fun j ↦ (rfl : w (Equiv.swap (0 : Fin 3) 2 j) = w j)) fin3Rev_v_neg
  have hv2v := discWeightedInner_sq_right_eq_zero_of_equiv 1
    (fun j ↦ (rfl : w (Equiv.swap (0 : Fin 3) 2 j) = w j)) fin3Rev_v_neg
  have hc : discOrthoConst 1 w v = 2 / 3 := by
    rw [discOrthoConst_def, discWeightedInner_eq_sum, discWeightedInner_eq_sum]
    simp [Fin.sum_univ_three, w, v]; norm_num
  have hv3 : 0 < discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) := by
    rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_three, discV3_apply, hc, w, v]; norm_num
  have hQTQ : Qᵀ * Q = 1 := by
    simpa [Q, w, Matrix.isQOrthonormal_def] using
      isQOrthonormal_discOrthoBasisMat zero_lt_one hw hsum hv3 h1v hv2v
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  obtain ⟨hc0, hc1, _, hrf, hj1f, hj2f, hkf, hPf0⟩ :=
    conj_matrix_moments_and_proj hsum hv3 h1v hv2v C
  change discRho2D 1 1 f 0 0 = _ at hrf
  change discJ1_2D 1 1 v f 0 0 = _ at hj1f
  change discJ2_2D 1 1 v f 0 0 = _ at hj2f
  change discKappa2D 1 1 v v f 0 0 = _ at hkf
  have hPf : htLiftProj2D2V 1 w v f = 0 := hPf0 rfl rfl rfl (by simp [C])
  have hrho_f : discRho2D 1 1 f = 0 := by
    ext i1 i2; fin_cases i1; fin_cases i2; change discRho2D 1 1 f 0 0 = 0; rw [hrf]; simp [C]
  have hj1_f : discJ1_2D 1 1 v f = 0 := by
    ext i1 i2; fin_cases i1; fin_cases i2; change discJ1_2D 1 1 v f 0 0 = 0; rw [hj1f]; simp [C]
  have hj2_f : discJ2_2D 1 1 v f = 0 := by
    ext i1 i2; fin_cases i1; fin_cases i2; change discJ2_2D 1 1 v f 0 0 = 0; rw [hj2f]; simp [C]
  have hk_f : discKappa2D 1 1 v v f = 0 := by
    ext i1 i2; fin_cases i1; fin_cases i2
    change discKappa2D 1 1 v v f 0 0 = 0; rw [hkf]; simp [C]
  have hM_norm : ∑ j1 : Fin 3, ∑ j2 : Fin 3, (Q * C * Qᵀ) j1 j2 ^ 2 = 26 := by
    simp_rw [sq]; rw [frobenius_conj_eq hQTQ C C]; simp [C, Fin.sum_univ_three]; norm_num
  let ι12 := (j : {j : Fin 4 // j.1 < 2}) → Fin (shape4D 1 1 3 3 j)
  let ι34 := (j : {j : Fin 4 // ¬ j.1 < 2}) → Fin (shape4D 1 1 3 3 j)
  let e34 : ι34 ≃ Fin 3 × Fin 3 :=
    { toFun := fun i ↦ (i ⟨2, by decide⟩, i ⟨3, by decide⟩)
      invFun := fun p j ↦ match j with
        | ⟨2, _⟩ => p.1 | ⟨3, _⟩ => p.2
        | ⟨0, h⟩ => False.elim (h (by decide)) | ⟨1, h⟩ => False.elim (h (by decide))
      left_inv := fun i ↦ funext fun ⟨j, hn⟩ ↦ by
        fin_cases j <;> first | exact absurd (by decide) hn | rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let inst12 : Unique ι12 :=
    { default := fun ⟨j, hj⟩ ↦ match j, hj with
        | ⟨0, _⟩, _ => (0 : Fin 1) | ⟨1, _⟩, _ => (0 : Fin 1)
        | ⟨2, _⟩, h => absurd h (by simp) | ⟨3, _⟩, h => absurd h (by simp)
      uniq := fun a ↦ funext fun ⟨j, hj⟩ ↦ by
        fin_cases j <;> first | exact Subsingleton.elim _ _ | exact absurd hj (by decide) }
  let A12 := Matrix.bipartitionUnfold (fun k : Fin 4 ↦ k.1 < 2) f
  have hA12_sum : ∑ i : ι34, A12 default i ^ 2 = 26 := by
    rw [show (∑ i : ι34, A12 default i ^ 2) = ∑ p : Fin 3 × Fin 3, (Q * C * Qᵀ) p.1 p.2 ^ 2 from
      Fintype.sum_equiv e34 _ _ fun i ↦ by simp [A12, Matrix.bipartitionUnfold_apply, f, e34],
      Fintype.sum_prod_type, hM_norm]
  obtain ⟨hpi12, hA12_tol⟩ := unique_row_svd_props A12 3 (by rw [hA12_sum]; norm_num)
    (by rw [hA12_sum]; exact Real.le_sqrt_of_sq_le (by norm_num))
  have hbipart : bipartitionTrunc 3 f = f := by
    rw [bipartitionTrunc_def]; dsimp only
    change unfoldBipartitionInv (leftSvdProj A12 3 * A12 * A12.truncSvdProj 3) = f
    rw [hpi12, Matrix.one_mul, ← Matrix.truncSvdTol_def, hA12_tol,
      unfoldBipartitionInv_bipartitionUnfold]
  let e_rest0 : ((j : {j : Fin 4 // j ≠ 0}) → Fin (shape4D 1 1 3 3 j)) ≃ Fin 3 × Fin 3 :=
    { toFun := fun r ↦ (r ⟨2, by decide⟩, r ⟨3, by decide⟩)
      invFun := fun p j ↦ match j with
        | ⟨1, _⟩ => 0 | ⟨2, _⟩ => p.1 | ⟨3, _⟩ => p.2 | ⟨0, h⟩ => False.elim (h rfl)
      left_inv := fun r ↦ funext fun ⟨j, hn⟩ ↦ by
        fin_cases j <;> first | exact absurd rfl hn | exact Subsingleton.elim _ _ | rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e_rest1 : ((j : {j : Fin 4 // j ≠ 1}) → Fin (shape4D 1 1 3 3 j)) ≃ Fin 3 × Fin 3 :=
    { toFun := fun r ↦ (r ⟨2, by decide⟩, r ⟨3, by decide⟩)
      invFun := fun p j ↦ match j with
        | ⟨0, _⟩ => 0 | ⟨2, _⟩ => p.1 | ⟨3, _⟩ => p.2 | ⟨1, h⟩ => False.elim (h rfl)
      left_inv := fun r ↦ funext fun ⟨j, hn⟩ ↦ by
        fin_cases j <;> first | exact absurd rfl hn | exact Subsingleton.elim _ _ | rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hnorm0 : ∑ r, (Matrix.modeUnfold 0 f default r) ^ 2 = 26 := by
    rw [show (∑ r, (Matrix.modeUnfold 0 f default r) ^ 2) =
        ∑ p : Fin 3 × Fin 3, (Q * C * Qᵀ) p.1 p.2 ^ 2 from
      Fintype.sum_equiv e_rest0 _ _ fun r ↦ by simp [Matrix.modeUnfold_apply, f, e_rest0],
      Fintype.sum_prod_type, hM_norm]
  have hnorm1 : ∑ r, (Matrix.modeUnfold 1 f default r) ^ 2 = 26 := by
    rw [show (∑ r, (Matrix.modeUnfold 1 f default r) ^ 2) =
        ∑ p : Fin 3 × Fin 3, (Q * C * Qᵀ) p.1 p.2 ^ 2 from
      Fintype.sum_equiv e_rest1 _ _ fun r ↦ by simp [Matrix.modeUnfold_apply, f, e_rest1],
      Fintype.sum_prod_type, hM_norm]
  have hpi0 : leftSvdProj (Matrix.modeUnfold 0 f) 3 = 1 :=
    (unique_row_svd_props _ 3 (by rw [hnorm0]; norm_num)
      (by rw [hnorm0]; exact Real.le_sqrt_of_sq_le (by norm_num))).1
  have hpi1 : leftSvdProj (Matrix.modeUnfold 1 f) 3 = 1 :=
    (unique_row_svd_props _ 3 (by rw [hnorm1]; norm_num)
      (by rw [hnorm1]; exact Real.le_sqrt_of_sq_le (by norm_num))).1
  obtain ⟨hC_svd, hUc_ortho, hVc_ortho, hC1_eq⟩ := witness_C_svd
  let Uc : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i k ↦
    if k = 0 then (![(1 : ℝ), 2, 5] i / Real.sqrt 30) else (![(1 : ℝ), 2, -1] i / Real.sqrt 6)
  let Vc : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun j k ↦
    if k = 0 then (![(-1 : ℝ), 2, 5] j / Real.sqrt 30) else (![(1 : ℝ), -2, 1] j / Real.sqrt 6)
  let e_rest2 : ((j : {j : Fin 4 // j ≠ 2}) → Fin (shape4D 1 1 3 3 j)) ≃ Fin 3 :=
    { toFun := fun r ↦ r ⟨3, by decide⟩
      invFun := fun j2 j ↦ match j with
        | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨3, _⟩ => j2 | ⟨2, h⟩ => False.elim (h rfl)
      left_inv := fun r ↦ funext fun ⟨j, hn⟩ ↦ by
        fin_cases j <;> first | exact absurd rfl hn | exact Subsingleton.elim _ _ | rfl
      right_inv := fun _ ↦ rfl }
  let e_rest3 : ((j : {j : Fin 4 // j ≠ 3}) → Fin (shape4D 1 1 3 3 j)) ≃ Fin 3 :=
    { toFun := fun r ↦ r ⟨2, by decide⟩
      invFun := fun j1 j ↦ match j with
        | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => j1 | ⟨3, h⟩ => False.elim (h rfl)
      left_inv := fun r ↦ funext fun ⟨j, hn⟩ ↦ by
        fin_cases j <;> first | exact absurd rfl hn | exact Subsingleton.elim _ _ | rfl
      right_inv := fun _ ↦ rfl }
  have hQUc : (Q * Uc)ᴴ * (Q * Uc) = 1 := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ, hQTQ, Matrix.one_mul]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hUc_ortho
  have hQVc : (Q * Vc)ᴴ * (Q * Vc) = 1 := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ, hQTQ, Matrix.one_mul]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hVc_ortho
  let V2 : Matrix ((j : {j : Fin 4 // j ≠ 2}) → Fin (shape4D 1 1 3 3 j)) (Fin 2) ℝ :=
    Matrix.of fun r k ↦ (Q * Vc) (e_rest2 r) k
  let V3 : Matrix ((j : {j : Fin 4 // j ≠ 3}) → Fin (shape4D 1 1 3 3 j)) (Fin 2) ℝ :=
    Matrix.of fun r k ↦ (Q * Uc) (e_rest3 r) k
  have hV2_ortho : V2ᴴ * V2 = 1 := by
    ext a b
    simpa [Matrix.mul_apply] using (Fintype.sum_equiv e_rest2 _
      (fun j ↦ (Q * Vc) j a * (Q * Vc) j b) fun r ↦ by simp [V2]).trans (congr_fun₂ hQVc a b)
  have hV3_ortho : V3ᴴ * V3 = 1 := by
    ext a b
    simpa [Matrix.mul_apply] using (Fintype.sum_equiv e_rest3 _
      (fun j ↦ (Q * Uc) j a * (Q * Uc) j b) fun r ↦ by simp [V3]).trans (congr_fun₂ hQUc a b)
  let d51 : Fin 2 → ℝ := ![5, 1]
  let d10 : Fin 2 → ℝ := ![1, 0]
  let d50 : Fin 2 → ℝ := ![5, 0]
  have hC_eq : C = Uc * Matrix.diagonal d51 * Vcᴴ := hC_svd
  have hM2_svd : Matrix.modeUnfold 2 f = (Q * Uc) * Matrix.diagonal d51 * V2ᴴ := by
    have hM_svd : Q * C * Qᵀ = (Q * Uc) * Matrix.diagonal d51 * (Q * Vc)ᴴ := by
      conv_lhs => rw [hC_eq]
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.mul_assoc]
    ext j1 r
    have h := congr_fun₂ hM_svd j1 (e_rest2 r)
    rw [Matrix.modeUnfold_apply]; dsimp only [f]; simp only [↓reduceDIte]
    change (Q * C * Qᵀ) j1 (e_rest2 r) = ((Q * Uc) * Matrix.diagonal d51 * V2ᴴ) j1 r
    rw [h]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, V2,
      Matrix.of_apply]
  have hM3_svd : Matrix.modeUnfold 3 f = (Q * Vc) * Matrix.diagonal d51 * V3ᴴ := by
    have hMT_svd : (Q * C * Qᵀ)ᵀ = (Q * Vc) * Matrix.diagonal d51 * (Q * Uc)ᴴ := by
      have hCT : Cᵀ = Vc * Matrix.diagonal d51 * Ucᴴ := by
        rw [hC_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
          Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      calc (Q * C * Qᵀ)ᵀ = Q * Cᵀ * Qᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = (Q * Vc) * Matrix.diagonal d51 * (Q * Uc)ᴴ := by
            rw [hCT]
            simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
              Matrix.mul_assoc]
    ext j2 r
    have h := congr_fun₂ hMT_svd j2 (e_rest3 r)
    rw [Matrix.modeUnfold_apply]; dsimp only [f]; simp only [↓reduceDIte]
    change (Q * C * Qᵀ)ᵀ j2 (e_rest3 r) = ((Q * Vc) * Matrix.diagonal d51 * V3ᴴ) j2 r
    rw [h]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, V3,
      Matrix.of_apply]
  have hdiag10 : (Matrix.diagonal fun k : Fin 2 ↦
      if 0 < d51 k ∧ (3 : ℝ) ≤ d51 k then (1 : ℝ) else 0) =
      Matrix.diagonal d10 := by congr 1; funext k; fin_cases k <;> norm_num [d51, d10]
  have hpi2 : leftSvdProj (Matrix.modeUnfold 2 f) 3 =
      (Q * Uc) * Matrix.diagonal d10 * (Q * Uc)ᵀ := by
    rw [leftSvdProj_eq_of_svd hM2_svd hQUc hV2_ortho
      (fun k ↦ by fin_cases k <;> norm_num [d51]) 3, hdiag10]
  have hpi3 : leftSvdProj (Matrix.modeUnfold 3 f) 3 =
      (Q * Vc) * Matrix.diagonal d10 * (Q * Vc)ᵀ := by
    rw [leftSvdProj_eq_of_svd hM3_svd hQVc hV3_ortho
      (fun k ↦ by fin_cases k <;> norm_num [d51]) 3, hdiag10]
  have hnaive : naiveWeightedHosvd2D2V w f 3 = fun x ↦ (Q * C₁ * Qᵀ) (x 2) (x 3) := by
    rw [show w = fun _ ↦ (1 : ℝ) from rfl, naiveWeightedHosvd2D2V_one, hosvdTrunc4D_def, hbipart]
    ext x; rw [Matrix.multilinearContract_apply]
    let e4 : ((k : Fin 4) → Fin (shape4D 1 1 3 3 k)) ≃ Fin 3 × Fin 3 :=
      { toFun := fun θ ↦ (θ 2, θ 3), invFun := fun p ↦ idx4D 0 0 p.1 p.2
        left_inv := fun θ ↦ funext fun k ↦ by
          fin_cases k <;> first | exact Subsingleton.elim _ _ | rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hsum_pi : (∑ θ : (k : Fin 4) → Fin (shape4D 1 1 3 3 k),
        (∏ k : Fin 4, leftSvdProj (Matrix.modeUnfold k f) 3 (x k) (θ k)) * f θ) =
        ∑ j1 : Fin 3, ∑ j2 : Fin 3, leftSvdProj (Matrix.modeUnfold 2 f) 3 (x 2) j1 *
          (Q * C * Qᵀ) j1 j2 * leftSvdProj (Matrix.modeUnfold 3 f) 3 (x 3) j2 := by
      rw [Fintype.sum_equiv e4 _ (fun p : Fin 3 × Fin 3 ↦
          leftSvdProj (Matrix.modeUnfold 2 f) 3 (x 2) p.1 * (Q * C * Qᵀ) p.1 p.2 *
            leftSvdProj (Matrix.modeUnfold 3 f) 3 (x 3) p.2) fun θ ↦ by
        rw [Fin.prod_univ_four, hpi0, hpi1, Subsingleton.elim (x 0) 0, Subsingleton.elim (x 1) 0,
          Subsingleton.elim (θ 0) 0, Subsingleton.elim (θ 1) 0]
        simp [f, e4]; ring]
      exact Fintype.sum_prod_type _
    have hpi3_symm : (leftSvdProj (Matrix.modeUnfold 3 f) 3)ᵀ =
        leftSvdProj (Matrix.modeUnfold 3 f) 3 := by
      rw [hpi3]; simp only [Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    have hprod_eq : leftSvdProj (Matrix.modeUnfold 2 f) 3 * (Q * C * Qᵀ) *
        (leftSvdProj (Matrix.modeUnfold 3 f) 3)ᵀ = Q * C₁ * Qᵀ := by
      rw [hpi3_symm, hpi2, hpi3]
      have hUcT_C_Vc : Ucᵀ * C * Vc = Matrix.diagonal d51 := by
        have hC' : C = Uc * Matrix.diagonal d51 * Vcᴴ := hC_svd
        rw [hC', Matrix.conjTranspose_eq_transpose_of_trivial]
        have h1 : Ucᵀ * Uc = 1 := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hUc_ortho
        have h2 : Vcᵀ * Vc = 1 := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hVc_ortho
        calc Ucᵀ * (Uc * Matrix.diagonal d51 * Vcᵀ) * Vc
            = (Ucᵀ * Uc) * Matrix.diagonal d51 * (Vcᵀ * Vc) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal d51 := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      have hd_prod : Matrix.diagonal d10 * Matrix.diagonal d51 *
          Matrix.diagonal d10 = Matrix.diagonal d50 := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext k; fin_cases k <;> norm_num [d10, d51, d50]
      calc ((Q * Uc) * Matrix.diagonal d10 * (Q * Uc)ᵀ) * (Q * C * Qᵀ) *
            ((Q * Vc) * Matrix.diagonal d10 * (Q * Vc)ᵀ)
          = Q * Uc * Matrix.diagonal d10 * Ucᵀ * (Qᵀ * Q) * C * (Qᵀ * Q) * Vc *
              Matrix.diagonal d10 * Vcᵀ * Qᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Q * (Uc * (Matrix.diagonal d10 * (Ucᵀ * C * Vc) * Matrix.diagonal d10) *
              Vcᵀ) * Qᵀ := by
            rw [hQTQ, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q * C₁ * Qᵀ := by
            rw [hUcT_C_Vc, hd_prod, show Uc * Matrix.diagonal d50 * Vcᵀ = C₁ from hC1_eq]
    rw [hsum_pi, ← hprod_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  obtain ⟨_, _, _, hrb, hj1b, hj2b, hkb, _⟩ := conj_matrix_moments_and_proj hsum hv3 h1v hv2v C₁
  have hC1_00 : C₁ 0 0 ≠ 0 := by change ((1 / 6 : ℝ) * (-1)) ≠ 0; norm_num
  have hC1_10 : C₁ 1 0 ≠ 0 := by change ((1 / 6 : ℝ) * (-2)) ≠ 0; norm_num
  have hC1_01 : C₁ 0 1 ≠ 0 := by change ((1 / 6 : ℝ) * 2) ≠ 0; norm_num
  have hC1_20_02 : C₁ 2 0 + C₁ 0 2 = 0 := by
    change ((1 / 6 : ℝ) * (-5)) + ((1 / 6 : ℝ) * 5) = 0; norm_num
  have hrho_bad : discRho2D 1 1 (naiveWeightedHosvd2D2V w f 3) ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun₂ h0 0 0; rw [hnaive, hrb] at h00
    exact hC1_00 ((mul_eq_zero.mp h00).resolve_left (pow_ne_zero 2 hc0.ne'))
  have hj1_bad : discJ1_2D 1 1 v (naiveWeightedHosvd2D2V w f 3) ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun₂ h0 0 0; rw [hnaive, hj1b] at h00
    exact hC1_10 ((mul_eq_zero.mp h00).resolve_left (mul_ne_zero hc0.ne' hc1.ne'))
  have hj2_bad : discJ2_2D 1 1 v (naiveWeightedHosvd2D2V w f 3) ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun₂ h0 0 0; rw [hnaive, hj2b] at h00
    exact hC1_01 ((mul_eq_zero.mp h00).resolve_left (mul_ne_zero hc0.ne' hc1.ne'))
  have hkappa_bad : discKappa2D 1 1 v v (naiveWeightedHosvd2D2V w f 3) ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun₂ h0 0 0; rw [hnaive, hkb] at h00
    rw [hC1_20_02, mul_zero, zero_add, hc] at h00
    exact hC1_00
      ((mul_eq_zero.mp h00).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc0.ne')))
  obtain ⟨cr, cj1, cj2, ck⟩ := consTrunc2D2V_moments_eq zero_lt_one hw hsum hv3 h1v hv2v f 3
  exact ⟨hQTQ, hQQT, hPf, hrho_f, hj1_f, hj2_f, hk_f, hnaive,
    hrho_bad, hj1_bad, hj2_bad, hkappa_bad,
    cr.trans hrho_f, cj1.trans hj1_f, cj2.trans hj2_f, ck.trans hk_f⟩

end NaiveHosvdWitness

end Papers.arxiv_2201_10397
