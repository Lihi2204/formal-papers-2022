module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Derȩgowska, Matthew Fickus, Simon
   Foucart, Barbara Lewandowska, "On the value of the fifth maximal projection constant",
   arXiv:2206.01596v2, https://arxiv.org/abs/2206.01596v2, DOI:
   https://doi.org/10.1016/j.jfa.2022.109634. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.HyperbolicPaired

/-!
# Construction of Mutually Unbiased Equiangular Tight Frames

Formalization of the Hadamard and flat real ETF constructions, explicit `6 × 16` flat real
unit-norm ETF, sign-matrix characterization, parameter integrality conditions, explicit `6 × 10`
rank-`5` sign-matrix construction, and infinite hyperbolic-symplectic family of real unit-norm
mutually unbiased equiangular tight frames (MUETFs) from Section 3 of
`main.tex`, built on
`PaperLib.Analysis.EquiangularTightFrame.HyperbolicPaired`.

## Main declarations

- Hadamard and flat real ETF MUETF constructions:
  `Papers.«arxiv-2206.01596».isMutuallyUnbiased_one_of_flat_etf`,
  `Papers.«arxiv-2206.01596».exists_unit_muetf_of_hadamard`.
- Explicit `6 × 16` flat real unit-norm ETF and MUETF pair in `ℝ^6`:
  `Papers.«arxiv-2206.01596».explicitSixSixteenIntMatrix`,
  `Papers.«arxiv-2206.01596».explicitSixSixteenIntMatrix_def`,
  `Papers.«arxiv-2206.01596».explicitSixSixteenIntMatrix_apply`,
  `Papers.«arxiv-2206.01596».explicitSixSixteenFlatMatrix`,
  `Papers.«arxiv-2206.01596».explicitSixSixteenFlatMatrix_def`,
  `Papers.«arxiv-2206.01596».explicitSixSixteenFlatMatrix_apply`,
  `Papers.«arxiv-2206.01596».isETF_explicitSixSixteenFlatMatrix`,
  `Papers.«arxiv-2206.01596».abs_explicitSixSixteenFlatMatrix`,
  `Papers.«arxiv-2206.01596».exists_flat_unit_muetf_six_sixteen`.
- Sign-matrix characterization and integrality:
  `Papers.«arxiv-2206.01596».exists_unit_muetf_iff_pairedBiEquiangularSignMatrix_and_integrality`.
- Explicit `6 × 10` rank-`5` paired bi-equiangular sign matrix:
  `Papers.«arxiv-2206.01596».explicitSixTenIntMatrix`,
  `Papers.«arxiv-2206.01596».explicitSixTenIntMatrix_def`,
  `Papers.«arxiv-2206.01596».explicitSixTenIntMatrix_apply`,
  `Papers.«arxiv-2206.01596».explicitSixTenSignMatrix`,
  `Papers.«arxiv-2206.01596».explicitSixTenSignMatrix_def`,
  `Papers.«arxiv-2206.01596».explicitSixTenSignMatrix_apply`,
  `Papers.«arxiv-2206.01596».explicitSixTenSignMatrix_mem_pm_one`,
  `Papers.«arxiv-2206.01596».explicitSixTenSignMatrix_mul_transpose_mul_self`,
  `Papers.«arxiv-2206.01596».explicitSixTenSignMatrix_mul_transpose_offDiag`,
  `Papers.«arxiv-2206.01596».transpose_mul_explicitSixTenSignMatrix_offDiag`,
  `Papers.«arxiv-2206.01596».rank_explicitSixTenSignMatrix`,
  `Papers.«arxiv-2206.01596».isPairedBiEquiangularSignMatrix_explicitSixTenSignMatrix`,
  `Papers.«arxiv-2206.01596».exists_unit_muetf_five_six_ten`.
- Infinite hyperbolic-symplectic MUETF family and parameter identities:
  `Papers.«arxiv-2206.01596».hyperbolic_card_add_eq`,
  `Papers.«arxiv-2206.01596».one_lt_hyperbolic_dim`,
  `Papers.«arxiv-2206.01596».hyperbolic_dim_le_k`,
  `Papers.«arxiv-2206.01596».hyperbolic_dim_le_l`,
  `Papers.«arxiv-2206.01596».hyperbolic_params_two`,
  `Papers.«arxiv-2206.01596».exists_muetf_hyperbolic_family`.

## Source correspondence

From `main.tex` (Section 3):

- Hadamard MUETF example (`main.tex` lines 619–623): `exists_unit_muetf_of_hadamard`.
- Flat real ETF MUETF example (`main.tex` lines 626–633): `isMutuallyUnbiased_one_of_flat_etf`.
- Explicit `6 × 16` flat real unit-norm ETF example (`main.tex` lines 634–638):
  `explicitSixSixteenIntMatrix`, `explicitSixSixteenIntMatrix_def`,
  `explicitSixSixteenIntMatrix_apply`, `explicitSixSixteenFlatMatrix`,
  `explicitSixSixteenFlatMatrix_def`, `explicitSixSixteenFlatMatrix_apply`,
  `isETF_explicitSixSixteenFlatMatrix`, `abs_explicitSixSixteenFlatMatrix`,
  `exists_flat_unit_muetf_six_sixteen`.
- `\label{muetfCharacterization}` and `\label{integrality}`:
  `exists_unit_muetf_iff_pairedBiEquiangularSignMatrix_and_integrality`.
- Explicit `6 × 10` matrix example (`main.tex` lines 745–764):
  `explicitSixTenIntMatrix`, `explicitSixTenIntMatrix_def`, `explicitSixTenIntMatrix_apply`,
  `explicitSixTenSignMatrix`, `explicitSixTenSignMatrix_def`, `explicitSixTenSignMatrix_apply`,
  `explicitSixTenSignMatrix_mem_pm_one`, `explicitSixTenSignMatrix_mul_transpose_mul_self`,
  `explicitSixTenSignMatrix_mul_transpose_offDiag`,
  `transpose_mul_explicitSixTenSignMatrix_offDiag`, `rank_explicitSixTenSignMatrix`,
  `isPairedBiEquiangularSignMatrix_explicitSixTenSignMatrix`, `exists_unit_muetf_five_six_ten`.
- `\label{muetfFamily}`: `hyperbolic_card_add_eq`, `one_lt_hyperbolic_dim`, `hyperbolic_dim_le_k`,
  `hyperbolic_dim_le_l`, `hyperbolic_params_two`, `exists_muetf_hyperbolic_family`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_01596

open Matrix
open scoped Matrix

/-! ### Hadamard and flat real ETF MUETF examples -/

section HadamardAndFlatExamples

/-- Pairing the canonical basis of `ℝ^m` with any flat real unit-norm equiangular tight frame
`W` (whose entries all have absolute value `1 / √m`) yields a pair of mutually unbiased
unit-norm equiangular tight frames in `ℝ^m` with cross-coherence `1 / √m`. -/
theorem isMutuallyUnbiased_one_of_flat_etf {m l : ℕ} (hm : 1 ≤ m)
    {W : Matrix (Fin m) (Fin l) ℝ} {A a : ℝ} (hW : IsETF W A 1 a)
    (hflat : ∀ i j, |W i j| = 1 / Real.sqrt m) :
    IsETF (1 : Matrix (Fin m) (Fin m) ℝ) 1 1 0 ∧
      IsMutuallyUnbiased (1 : Matrix (Fin m) (Fin m) ℝ) W (1 / Real.sqrt m) := by
  refine ⟨?_, ?_⟩
  · rw [isETF_iff_orthogonal_of_card_eq hW.isEquiangular.sq_norm_pos rfl]
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · rw [← real_inner_self_eq_norm_sq, inner_frameCol_eq_conjTranspose_mul]
      simp
    · rw [inner_frameCol_eq_conjTranspose_mul]
      simp [hjk]
  · rw [isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    refine ⟨div_nonneg zero_le_one (Real.sqrt_pos.mpr hm_pos).le, fun j₁ j₂ ↦ ?_⟩
    simp [Real.norm_eq_abs, hflat j₁ j₂]

/-- Pairing the canonical basis of `ℝ^m` with `(1 / √m) • H` for an `m × m` Hadamard matrix `H`
yields a pair of mutually unbiased unit-norm orthonormal bases (equiangular tight frames with
parameters `(1, 1, 0)`) in `ℝ^m` with cross-coherence `1 / √m`. -/
theorem exists_unit_muetf_of_hadamard {m : ℕ} (hm : 1 ≤ m) {H : Matrix (Fin m) (Fin m) ℝ}
    (hpm : ∀ i j, H i j = 1 ∨ H i j = -1) (hH : H * Hᵀ = (m : ℝ) • 1) :
    IsETF (1 : Matrix (Fin m) (Fin m) ℝ) 1 1 0 ∧
      IsETF ((1 / Real.sqrt m) • H) 1 1 0 ∧
      IsMutuallyUnbiased (1 : Matrix (Fin m) (Fin m) ℝ) ((1 / Real.sqrt m) • H)
        (1 / Real.sqrt m) := by
  let W : Matrix (Fin m) (Fin m) ℝ := (1 / Real.sqrt m) • H
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
  have hW_mul : W * Wᵀ = 1 := by
    simp only [W, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hH, smul_smul]
    have hcoeff : (1 / Real.sqrt m) * ((1 / Real.sqrt m) * (m : ℝ)) = 1 := by
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
      exact hsq.symm
    rw [hcoeff, one_smul]
  have hW_tmul : Wᵀ * W = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin m))).mp hW_mul
  have hW : IsETF W 1 1 0 := by
    rw [isETF_iff_orthogonal_of_card_eq zero_lt_one rfl]
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · rw [← real_inner_self_eq_norm_sq, inner_frameCol_eq_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, hW_tmul]
      simp
    · rw [inner_frameCol_eq_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial, hW_tmul]
      simp [hjk]
  have hflat : ∀ i j, |W i j| = 1 / Real.sqrt m := by
    intro i j
    simp only [W, Matrix.smul_apply, smul_eq_mul, abs_mul]
    have habs : |H i j| = 1 := by
      rcases hpm i j with h | h <;> simp [h]
    rw [habs, mul_one, abs_of_nonneg (by positivity)]
  obtain ⟨h1, hμ⟩ := isMutuallyUnbiased_one_of_flat_etf hm hW hflat
  exact ⟨h1, hW, hμ⟩

/-- Explicit `6 × 16` integer sign matrix whose columns are `(-1)^c` for the 16 binary vectors
`c = (0, b₀, b₁, b₂, b₃, b₀ ⊕ b₁ ⊕ b₂ ⊕ b₃)` over `b ∈ {0, 1}^4`. -/
def explicitSixSixteenIntMatrix : Matrix (Fin 6) (Fin 16) ℤ :=
  Matrix.of fun i j ↦
    let b₀ := j.val % 2
    let b₁ := (j.val / 2) % 2
    let b₂ := (j.val / 4) % 2
    let b₃ := (j.val / 8) % 2
    let bit : ℕ :=
      match i with
      | 0 => 0
      | 1 => b₀
      | 2 => b₁
      | 3 => b₂
      | 4 => b₃
      | 5 => (b₀ + b₁ + b₂ + b₃) % 2
    if bit = 0 then 1 else -1

/-- Definitional equation for `explicitSixSixteenIntMatrix`. -/
theorem explicitSixSixteenIntMatrix_def :
    explicitSixSixteenIntMatrix =
      Matrix.of fun (i : Fin 6) (j : Fin 16) ↦
        let b₀ := j.val % 2
        let b₁ := (j.val / 2) % 2
        let b₂ := (j.val / 4) % 2
        let b₃ := (j.val / 8) % 2
        let bit : ℕ :=
          match i with
          | 0 => 0
          | 1 => b₀
          | 2 => b₁
          | 3 => b₂
          | 4 => b₃
          | 5 => (b₀ + b₁ + b₂ + b₃) % 2
        if bit = 0 then 1 else -1 := by rfl

/-- Entrywise evaluation of `explicitSixSixteenIntMatrix`. -/
@[simp, grind =]
theorem explicitSixSixteenIntMatrix_apply (i : Fin 6) (j : Fin 16) :
    explicitSixSixteenIntMatrix i j =
      let b₀ := j.val % 2
      let b₁ := (j.val / 2) % 2
      let b₂ := (j.val / 4) % 2
      let b₃ := (j.val / 8) % 2
      let bit : ℕ :=
        match i with
        | 0 => 0
        | 1 => b₀
        | 2 => b₁
        | 3 => b₂
        | 4 => b₃
        | 5 => (b₀ + b₁ + b₂ + b₃) % 2
      if bit = 0 then 1 else -1 := by rfl

private lemma explicitSixSixteenIntMatrix_abs_eq_one :
    ∀ (i : Fin 6) (j : Fin 16), |explicitSixSixteenIntMatrix i j| = 1 := by
  decide

private lemma explicitSixSixteenIntMatrix_mul_transpose :
    explicitSixSixteenIntMatrix * explicitSixSixteenIntMatrixᵀ = (16 : ℤ) • 1 := by
  decide

private lemma transpose_mul_explicitSixSixteenIntMatrix_offDiag :
    ∀ j₁ j₂ : Fin 16, j₁ ≠ j₂ →
      |(explicitSixSixteenIntMatrixᵀ * explicitSixSixteenIntMatrix) j₁ j₂| = 2 := by
  decide

private lemma transpose_mul_explicitSixSixteenIntMatrix_diag :
    ∀ j : Fin 16, (explicitSixSixteenIntMatrixᵀ * explicitSixSixteenIntMatrix) j j = 6 := by
  decide

/-- Explicit `6 × 16` flat real unit-norm equiangular tight frame obtained by scaling
`explicitSixSixteenIntMatrix` by `1 / √6`. -/
noncomputable def explicitSixSixteenFlatMatrix : Matrix (Fin 6) (Fin 16) ℝ :=
  (1 / Real.sqrt 6) • Matrix.of fun i j ↦ (explicitSixSixteenIntMatrix i j : ℝ)

/-- Definitional equation for `explicitSixSixteenFlatMatrix`. -/
theorem explicitSixSixteenFlatMatrix_def :
    explicitSixSixteenFlatMatrix =
      (1 / Real.sqrt 6) • Matrix.of fun i j ↦ (explicitSixSixteenIntMatrix i j : ℝ) := by
  rfl

/-- Entrywise evaluation of `explicitSixSixteenFlatMatrix`. -/
@[simp, grind =]
theorem explicitSixSixteenFlatMatrix_apply (i : Fin 6) (j : Fin 16) :
    explicitSixSixteenFlatMatrix i j =
      (1 / Real.sqrt 6) * (explicitSixSixteenIntMatrix i j : ℝ) := by
  rfl

private lemma transpose_mul_explicitSixSixteenFlatMatrix_apply (j₁ j₂ : Fin 16) :
    (explicitSixSixteenFlatMatrixᵀ * explicitSixSixteenFlatMatrix) j₁ j₂ =
      (1 / 6 : ℝ) *
        (((explicitSixSixteenIntMatrixᵀ * explicitSixSixteenIntMatrix) j₁ j₂ : ℤ) : ℝ) := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, explicitSixSixteenFlatMatrix_apply,
    Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hs6_ne]
  rw [hsq6]
  ring

/-- `explicitSixSixteenFlatMatrix` is a `(8 / 3, 1, 1 / 3)` real unit-norm equiangular tight
frame for `ℝ^6`. -/
theorem isETF_explicitSixSixteenFlatMatrix :
    IsETF explicitSixSixteenFlatMatrix (8 / 3) 1 (1 / 3) := by
  rw [isETF_iff, isTightFrameMatrix_iff, isEquiangular_iff]
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨⟨by norm_num, ?_⟩, zero_lt_one, by norm_num, ?_, ?_⟩
  · ext i₁ i₂
    have hmul : (explicitSixSixteenIntMatrix * explicitSixSixteenIntMatrixᵀ) i₁ i₂ =
        ((16 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ)) i₁ i₂ := by
      rw [explicitSixSixteenIntMatrix_mul_transpose]
    have hcast :
        (explicitSixSixteenFlatMatrix * explicitSixSixteenFlatMatrixᴴ) i₁ i₂ =
          (1 / Real.sqrt 6) * (1 / Real.sqrt 6) *
            (((explicitSixSixteenIntMatrix * explicitSixSixteenIntMatrixᵀ) i₁ i₂ : ℤ) : ℝ) := by
      simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Matrix.transpose_apply,
        explicitSixSixteenFlatMatrix_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hcast, hmul]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_ofNat,
      Int.cast_ite, Int.cast_zero, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · field_simp [hs6_ne]
      rw [hsq6]
      norm_num
    · simp
  · intro j
    rw [← real_inner_self_eq_norm_sq, inner_frameCol_eq_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, transpose_mul_explicitSixSixteenFlatMatrix_apply,
      transpose_mul_explicitSixSixteenIntMatrix_diag j]
    norm_num
  · intro j₁ j₂ hj
    rw [inner_frameCol_eq_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_mul_explicitSixSixteenFlatMatrix_apply, Real.norm_eq_abs, abs_mul,
      ← Int.cast_abs, transpose_mul_explicitSixSixteenIntMatrix_offDiag j₁ j₂ hj]
    norm_num

/-- Every entry of `explicitSixSixteenFlatMatrix` has absolute value `1 / √6`. -/
theorem abs_explicitSixSixteenFlatMatrix (i : Fin 6) (j : Fin 16) :
    |explicitSixSixteenFlatMatrix i j| = 1 / Real.sqrt 6 := by
  rw [explicitSixSixteenFlatMatrix_apply, abs_mul, ← Int.cast_abs,
    explicitSixSixteenIntMatrix_abs_eq_one i j, Int.cast_one, mul_one,
    abs_of_nonneg (by positivity)]

/-- Existence of a pair of mutually unbiased real unit-norm equiangular tight frames of sizes
`6` and `16` in `ℝ^6` with cross-coherence `1 / √6`, obtained by pairing the canonical basis of
`ℝ^6` with `explicitSixSixteenFlatMatrix`. -/
theorem exists_flat_unit_muetf_six_sixteen :
    ∃ (V : Matrix (Fin 6) (Fin 6) ℝ) (W : Matrix (Fin 6) (Fin 16) ℝ),
      IsETF V 1 1 0 ∧ IsETF W (8 / 3) 1 (1 / 3) ∧
        IsMutuallyUnbiased V W (1 / Real.sqrt 6) := by
  obtain ⟨hV, hμ⟩ := isMutuallyUnbiased_one_of_flat_etf (by omega : 1 ≤ 6)
    isETF_explicitSixSixteenFlatMatrix abs_explicitSixSixteenFlatMatrix
  exact ⟨1, explicitSixSixteenFlatMatrix, hV, isETF_explicitSixSixteenFlatMatrix, hμ⟩

end HadamardAndFlatExamples

/-! ### Sign-matrix characterization and parameter integrality -/

section Characterization

/-- Given natural numbers `k, l, m` with `1 < m`, `m ≤ k`, and `m ≤ l`, real unit-norm mutually
unbiased equiangular tight frames of sizes `k` and `l` in `ℝ^m` exist if and only if there exists
a `k × l` paired bi-equiangular `±1` sign matrix of rank `m`; whenever this occurs, the three
quantities `(k * l) / m`, `k * √((l - m) / (m * (l - 1)))`, and
`l * √((k - m) / (m * (k - 1)))` are integers. -/
theorem exists_unit_muetf_iff_pairedBiEquiangularSignMatrix_and_integrality
    {k l m : ℕ} (hm : 1 < m) (hk : m ≤ k) (hl : m ≤ l) :
    ((∃ (V : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin m) (Fin l) ℝ) (A₁ a₁ A₂ a₂ c : ℝ),
        IsETF V A₁ 1 a₁ ∧ IsETF W A₂ 1 a₂ ∧ IsMutuallyUnbiased V W c) ↔
      ∃ X : Matrix (Fin k) (Fin l) ℝ, IsPairedBiEquiangularSignMatrix X m) ∧
    ((∃ X : Matrix (Fin k) (Fin l) ℝ, IsPairedBiEquiangularSignMatrix X m) →
      ((k * l : ℕ) : ℝ) / m ∈ Set.range (Int.cast : ℤ → ℝ) ∧
        (k : ℝ) * Real.sqrt (((l : ℝ) - m) / ((m : ℝ) * ((l : ℝ) - 1))) ∈
          Set.range (Int.cast : ℤ → ℝ) ∧
        (l : ℝ) * Real.sqrt (((k : ℝ) - m) / ((m : ℝ) * ((k : ℝ) - 1))) ∈
          Set.range (Int.cast : ℤ → ℝ)) := by
  have hm1 : 1 ≤ m := hm.le
  refine ⟨exists_unit_muetf_iff_exists_isPairedBiEquiangularSignMatrix hm1, ?_⟩
  rintro ⟨X, hX⟩
  have hint := hX.integrality hm1
  simp only [Fintype.card_fin] at hint
  exact ⟨hint.1, hint.2.2 (lt_of_lt_of_le hm hl), hint.2.1 (lt_of_lt_of_le hm hk)⟩

end Characterization

/-! ### Explicit `6 × 10` paired bi-equiangular sign matrix -/

section ExplicitSixTen

/-- Explicit `6 × 10` integer sign matrix whose rows and columns form paired `5`-dimensional
equiangular tight frames. -/
def explicitSixTenIntMatrix : Matrix (Fin 6) (Fin 10) ℤ :=
  Matrix.of fun i j ↦
    match i with
    | 0 => ![ 1,  1,  1,  1,  1,  1,  1,  1,  1,  1] j
    | 1 => ![ 1,  1, -1,  1, -1, -1,  1, -1, -1, -1] j
    | 2 => ![ 1, -1,  1, -1,  1, -1, -1,  1, -1, -1] j
    | 3 => ![-1,  1,  1, -1, -1,  1, -1, -1,  1, -1] j
    | 4 => ![-1, -1, -1,  1,  1,  1, -1, -1, -1,  1] j
    | 5 => ![-1, -1, -1, -1, -1, -1,  1,  1,  1,  1] j

/-- Definitional equation for `explicitSixTenIntMatrix`. -/
theorem explicitSixTenIntMatrix_def :
    explicitSixTenIntMatrix =
      Matrix.of fun (i : Fin 6) (j : Fin 10) ↦
        match i with
        | 0 => ![ 1,  1,  1,  1,  1,  1,  1,  1,  1,  1] j
        | 1 => ![ 1,  1, -1,  1, -1, -1,  1, -1, -1, -1] j
        | 2 => ![ 1, -1,  1, -1,  1, -1, -1,  1, -1, -1] j
        | 3 => ![-1,  1,  1, -1, -1,  1, -1, -1,  1, -1] j
        | 4 => ![-1, -1, -1,  1,  1,  1, -1, -1, -1,  1] j
        | 5 => ![-1, -1, -1, -1, -1, -1,  1,  1,  1,  1] j := by rfl

/-- Entrywise evaluation of `explicitSixTenIntMatrix`. -/
@[simp, grind =]
theorem explicitSixTenIntMatrix_apply (i : Fin 6) (j : Fin 10) :
    explicitSixTenIntMatrix i j =
      match i with
      | 0 => ![ 1,  1,  1,  1,  1,  1,  1,  1,  1,  1] j
      | 1 => ![ 1,  1, -1,  1, -1, -1,  1, -1, -1, -1] j
      | 2 => ![ 1, -1,  1, -1,  1, -1, -1,  1, -1, -1] j
      | 3 => ![-1,  1,  1, -1, -1,  1, -1, -1,  1, -1] j
      | 4 => ![-1, -1, -1,  1,  1,  1, -1, -1, -1,  1] j
      | 5 => ![-1, -1, -1, -1, -1, -1,  1,  1,  1,  1] j := by rfl

/-- Real cast of `explicitSixTenIntMatrix`. -/
def explicitSixTenSignMatrix : Matrix (Fin 6) (Fin 10) ℝ :=
  Matrix.of fun i j ↦ (explicitSixTenIntMatrix i j : ℝ)

/-- Definitional equation for `explicitSixTenSignMatrix`. -/
theorem explicitSixTenSignMatrix_def :
    explicitSixTenSignMatrix = Matrix.of fun i j ↦ (explicitSixTenIntMatrix i j : ℝ) := by rfl

/-- Entrywise evaluation of `explicitSixTenSignMatrix`. -/
@[simp, grind =]
theorem explicitSixTenSignMatrix_apply (i : Fin 6) (j : Fin 10) :
    explicitSixTenSignMatrix i j = (explicitSixTenIntMatrix i j : ℝ) := by rfl

private lemma explicitSixTenIntMatrix_abs_eq_one :
    ∀ (i : Fin 6) (j : Fin 10), |explicitSixTenIntMatrix i j| = 1 := by
  decide

private lemma explicitSixTenIntMatrix_mul_transpose :
    ∀ i₁ i₂ : Fin 6,
      (explicitSixTenIntMatrix * explicitSixTenIntMatrixᵀ) i₁ i₂ =
        if i₁ = i₂ then 10 else -2 := by
  decide

private lemma explicitSixTenIntMatrix_col_sum :
    ∀ j : Fin 10, ∑ i : Fin 6, explicitSixTenIntMatrix i j = 0 := by
  decide

private lemma transpose_mul_explicitSixTenIntMatrix_offDiag :
    ∀ j₁ j₂ : Fin 10, j₁ ≠ j₂ →
      |(explicitSixTenIntMatrixᵀ * explicitSixTenIntMatrix) j₁ j₂| = 2 := by
  decide

private lemma explicitSixTenSignMatrix_mul_transpose_apply (i₁ i₂ : Fin 6) :
    (explicitSixTenSignMatrix * explicitSixTenSignMatrixᵀ) i₁ i₂ =
      if i₁ = i₂ then 10 else -2 := by
  have hcast : (explicitSixTenSignMatrix * explicitSixTenSignMatrixᵀ) i₁ i₂ =
      (((explicitSixTenIntMatrix * explicitSixTenIntMatrixᵀ) i₁ i₂ : ℤ) : ℝ) := by
    simp [Matrix.mul_apply]
  rw [hcast, explicitSixTenIntMatrix_mul_transpose i₁ i₂]
  split_ifs <;> norm_num

private lemma explicitSixTenSignMatrix_col_sum (j : Fin 10) :
    ∑ i : Fin 6, explicitSixTenSignMatrix i j = 0 := by
  have hcast : ∑ i : Fin 6, explicitSixTenSignMatrix i j =
      ((∑ i : Fin 6, explicitSixTenIntMatrix i j : ℤ) : ℝ) := by
    simp
  rw [hcast, explicitSixTenIntMatrix_col_sum j, Int.cast_zero]

private lemma explicitSixTenSignMatrix_mul_transpose_mulVec (v : Fin 6 → ℝ) (i : Fin 6) :
    ((explicitSixTenSignMatrix * explicitSixTenSignMatrixᵀ) *ᵥ v) i =
      12 * v i - 2 * ∑ j : Fin 6, v j := by
  rw [Matrix.mulVec, dotProduct]
  have hterm (j : Fin 6) :
      (explicitSixTenSignMatrix * explicitSixTenSignMatrixᵀ) i j * v j =
        (if i = j then (12 : ℝ) * v j else 0) - 2 * v j := by
    rw [explicitSixTenSignMatrix_mul_transpose_apply i j]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum]

/-- Every entry of `explicitSixTenSignMatrix` is either `1` or `-1`. -/
theorem explicitSixTenSignMatrix_mem_pm_one (i : Fin 6) (j : Fin 10) :
    explicitSixTenSignMatrix i j = 1 ∨ explicitSixTenSignMatrix i j = -1 := by
  have habs : |explicitSixTenSignMatrix i j| = 1 := by
    rw [explicitSixTenSignMatrix_apply, ← Int.cast_abs, explicitSixTenIntMatrix_abs_eq_one i j,
      Int.cast_one]
  exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs

/-- Cubic partial-isometry identity `X * Xᵀ * X = 12 • X` for `explicitSixTenSignMatrix`. -/
theorem explicitSixTenSignMatrix_mul_transpose_mul_self :
    explicitSixTenSignMatrix * explicitSixTenSignMatrixᵀ * explicitSixTenSignMatrix =
      (12 : ℝ) • explicitSixTenSignMatrix := by
  ext i j
  have hmul :=
    explicitSixTenSignMatrix_mul_transpose_mulVec (fun k ↦ explicitSixTenSignMatrix k j) i
  rw [Matrix.mulVec, dotProduct] at hmul
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hmul, explicitSixTenSignMatrix_col_sum j,
    mul_zero, sub_zero]

/-- Every off-diagonal entry of `X * Xᵀ` for `X = explicitSixTenSignMatrix` has absolute
value `2`. -/
theorem explicitSixTenSignMatrix_mul_transpose_offDiag {i₁ i₂ : Fin 6} (hi : i₁ ≠ i₂) :
    |(explicitSixTenSignMatrix * explicitSixTenSignMatrixᵀ) i₁ i₂| = 2 := by
  rw [explicitSixTenSignMatrix_mul_transpose_apply i₁ i₂]
  simp [hi]

/-- Every off-diagonal entry of `Xᵀ * X` for `X = explicitSixTenSignMatrix` has absolute
value `2`. -/
theorem transpose_mul_explicitSixTenSignMatrix_offDiag {j₁ j₂ : Fin 10} (hj : j₁ ≠ j₂) :
    |(explicitSixTenSignMatrixᵀ * explicitSixTenSignMatrix) j₁ j₂| = 2 := by
  have hcast : (explicitSixTenSignMatrixᵀ * explicitSixTenSignMatrix) j₁ j₂ =
      (((explicitSixTenIntMatrixᵀ * explicitSixTenIntMatrix) j₁ j₂ : ℤ) : ℝ) := by
    simp [Matrix.mul_apply]
  rw [hcast, ← Int.cast_abs, transpose_mul_explicitSixTenIntMatrix_offDiag j₁ j₂ hj]
  norm_num

/-- `explicitSixTenSignMatrix` has rank `5`. -/
theorem rank_explicitSixTenSignMatrix : explicitSixTenSignMatrix.rank = 5 := by
  let G : Matrix (Fin 6) (Fin 6) ℝ := explicitSixTenSignMatrix * explicitSixTenSignMatrixᵀ
  let ones : Fin 6 → ℝ := fun _ ↦ 1
  have hker : LinearMap.ker G.mulVecLin = Submodule.span ℝ {ones} := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨(∑ j : Fin 6, v j) / 6, ?_⟩
      ext i
      have hi := congrFun hv i
      simp only [G, Matrix.mulVecLin_apply, explicitSixTenSignMatrix_mul_transpose_mulVec,
        Pi.zero_apply] at hi
      simp only [Pi.smul_apply, smul_eq_mul, ones, mul_one]
      linarith
    · rintro ⟨c, rfl⟩
      ext i
      simp only [G, Matrix.mulVecLin_apply, explicitSixTenSignMatrix_mul_transpose_mulVec,
        Pi.smul_apply, smul_eq_mul, ones, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
      ring
  have hones_ne : ones ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [ones] at h0
  have hker_rank : Module.finrank ℝ (LinearMap.ker G.mulVecLin) = 1 := by
    rw [hker, finrank_span_singleton hones_ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  rw [hker_rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  change G.rank + 1 = 6 at hrn
  rw [← Matrix.rank_self_mul_transpose explicitSixTenSignMatrix]
  exact Nat.add_right_cancel hrn

/-- `explicitSixTenSignMatrix` is a paired bi-equiangular sign matrix of rank `5`. -/
theorem isPairedBiEquiangularSignMatrix_explicitSixTenSignMatrix :
    IsPairedBiEquiangularSignMatrix explicitSixTenSignMatrix 5 :=
  ⟨explicitSixTenSignMatrix_mem_pm_one,
    ⟨12, explicitSixTenSignMatrix_mul_transpose_mul_self⟩,
    ⟨2, fun _ _ hi ↦ explicitSixTenSignMatrix_mul_transpose_offDiag hi⟩,
    ⟨2, fun _ _ hj ↦ transpose_mul_explicitSixTenSignMatrix_offDiag hj⟩,
    rank_explicitSixTenSignMatrix⟩

/-- Existence of real unit-norm mutually unbiased equiangular tight frames of sizes `6` and `10` in
`ℝ^5` with cross-coherence `1 / √5`, obtained from `explicitSixTenSignMatrix`. -/
theorem exists_unit_muetf_five_six_ten :
    ∃ (V : Matrix (Fin 5) (Fin 6) ℝ) (W : Matrix (Fin 5) (Fin 10) ℝ) (A₁ a₁ A₂ a₂ : ℝ),
      IsETF V A₁ 1 a₁ ∧ IsETF W A₂ 1 a₂ ∧ IsMutuallyUnbiased V W (1 / Real.sqrt 5) := by
  simpa using exists_unit_muetf_of_isPairedBiEquiangularSignMatrix (by omega : 1 ≤ 5)
    isPairedBiEquiangularSignMatrix_explicitSixTenSignMatrix

end ExplicitSixTen

/-! ### Infinite hyperbolic-symplectic MUETF family -/

section HyperbolicFamily

/-- For `1 ≤ s`, the two frame sizes `k = 2 ^ (s - 1) * (2 ^ s - 1)` and
`l = 2 ^ (s - 1) * (2 ^ s + 1)` in the hyperbolic family sum to `4 ^ s`. -/
theorem hyperbolic_card_add_eq {s : ℕ} (hs : 1 ≤ s) :
    2 ^ (s - 1) * (2 ^ s - 1) + 2 ^ (s - 1) * (2 ^ s + 1) = 4 ^ s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  have h1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ 2 (by omega)
  have h4 : 4 ^ (t + 1) = 2 ^ t * (2 * 2 ^ (t + 1)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
      show 2 * (t + 1) = t + (t + 1) + 1 by omega, pow_add, pow_add, pow_one]
    ring
  simp only [Nat.add_sub_cancel]
  rw [← mul_add, h4]
  congr 1
  omega

/-- For `2 ≤ s`, the ambient dimension `m = (2 ^ (2 * s) - 1) / 3` of the hyperbolic family
satisfies `1 < m`. -/
theorem one_lt_hyperbolic_dim {s : ℕ} (hs : 2 ≤ s) : 1 < (2 ^ (2 * s) - 1) / 3 := by
  have h16 : 16 ≤ 2 ^ (2 * s) :=
    calc 16 = 2 ^ (2 * 2) := by norm_num
      _ ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- For every `s : ℕ`, the hyperbolic ambient dimension `(2 ^ (2 * s) - 1) / 3` is at most the
first frame size `2 ^ (s - 1) * (2 ^ s - 1)`. -/
theorem hyperbolic_dim_le_k (s : ℕ) :
    (2 ^ (2 * s) - 1) / 3 ≤ 2 ^ (s - 1) * (2 ^ s - 1) := by
  by_cases hs : 1 ≤ s
  · rw [← rank_hyperbolicPairedMatrix hs, ← card_hyperbolicOneSet hs]
    exact Matrix.rank_le_card_height (hyperbolicPairedMatrix s)
  · obtain rfl : s = 0 := by omega
    simp

/-- For every `s : ℕ`, the hyperbolic ambient dimension `(2 ^ (2 * s) - 1) / 3` is at most the
second frame size `2 ^ (s - 1) * (2 ^ s + 1)`. -/
theorem hyperbolic_dim_le_l (s : ℕ) :
    (2 ^ (2 * s) - 1) / 3 ≤ 2 ^ (s - 1) * (2 ^ s + 1) := by
  by_cases hs : 1 ≤ s
  · rw [← rank_hyperbolicPairedMatrix hs, ← card_hyperbolicZeroSet hs]
    exact Matrix.rank_le_card_width (hyperbolicPairedMatrix s)
  · obtain rfl : s = 0 := by omega
    simp

/-- Evaluating the hyperbolic family parameters at `s = 2` yields `m = 5`, `k = 6`, `l = 10`,
and `k + l = 16`. -/
theorem hyperbolic_params_two :
    (2 ^ (2 * 2) - 1) / 3 = 5 ∧
      2 ^ (2 - 1) * (2 ^ 2 - 1) = 6 ∧
      2 ^ (2 - 1) * (2 ^ 2 + 1) = 10 ∧
      2 ^ (2 - 1) * (2 ^ 2 - 1) + 2 ^ (2 - 1) * (2 ^ 2 + 1) = 16 := by
  norm_num

/-- Infinite family of real unit-norm mutually unbiased equiangular tight frames for every integer
`s ≥ 2`: in ambient dimension `m = (2 ^ (2 * s) - 1) / 3`, there exist unit-norm equiangular tight
frames of sizes `k = 2 ^ (s - 1) * (2 ^ s - 1)` and `l = 2 ^ (s - 1) * (2 ^ s + 1)` with
cross-coherence `1 / √m`. -/
theorem exists_muetf_hyperbolic_family {s : ℕ} (hs : 2 ≤ s) :
    ∃ (V : Matrix (Fin ((2 ^ (2 * s) - 1) / 3)) (Fin (2 ^ (s - 1) * (2 ^ s - 1))) ℝ)
      (W : Matrix (Fin ((2 ^ (2 * s) - 1) / 3)) (Fin (2 ^ (s - 1) * (2 ^ s + 1))) ℝ)
      (A₁ a₁ A₂ a₂ : ℝ),
      IsETF V A₁ 1 a₁ ∧ IsETF W A₂ 1 a₂ ∧
        IsMutuallyUnbiased V W (1 / Real.sqrt ((2 ^ (2 * s) - 1) / 3 : ℕ)) :=
  exists_hyperbolic_unit_muetf (by omega)

end HyperbolicFamily

end Papers.arxiv_2206_01596
