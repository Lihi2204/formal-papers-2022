module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, Nguyen Dat Thuc, Ajith
   Gunaratne, "Analysis and simulation of a variational stabilization for the Helmholtz equation
   with noisy Cauchy data", arXiv:2206.11323 (v2), https://arxiv.org/abs/2206.11323, DOI:
   https://doi.org/10.1007/s10543-023-00978-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11323.FourierBasis

/-!
# Spectral Properties, Operator Identities, and Estimates for `Q₁, Q₂, Q, P`

This module establishes the spectral summability, Dirichlet sine Fourier coefficients, and
single-mode actions of the perturbation and stabilization operators `Q₁`, `Q₂`, `Q`, and `P`,
proves the operator identity `P u = Q u + 2 u_{yy} + 2 k² u` on `H²(0, 1) ∩ H¹₀(0, 1)`
(`elsarticle-template.tex:L285, L306`), proves the guarded `\eqref{estQ}` high-frequency bound on
`Q₁`, proves the exact `\eqref{estP}` bound `‖P u‖² ≤ 4 (log γ)² ‖u_y‖²` on `H¹₀(0, 1)`
(`elsarticle-template.tex:L326`), and establishes boundedness, symmetry, and negative
semi-definiteness of `P` on `L²(0, 1)`.

## Main results

* `operatorQ1_summable_of_h2_dirichlet`, `hasSum_operatorQ1`: convergence of the `Q₁` series on
  `H²(0, 1) ∩ H¹₀(0, 1)`.
* `inner_operatorQ1_dirichletSineL2`, `inner_operatorQ2_dirichletSineL2`,
  `inner_operatorQ_dirichletSineL2`, `inner_operatorP_dirichletSineL2`: Dirichlet sine Fourier
  coefficients.
* `operatorQ1_dirichletSineL2`, `operatorQ2_dirichletSineL2`, `operatorQ_dirichletSineL2`,
  `operatorP_dirichletSineL2`: single-mode eigenmode actions.
* `operatorP_eq_Q_add_two_secondDeriv_add_two_k_sq`: identity `P u = Q u + 2 u_{yy} + 2 k² u` on
  `H²(0, 1) ∩ H¹₀(0, 1)`.
* `norm_operatorQ1_sq_eq_tsum`, `sum_operatorQ1_sq_finset_le`, `ofReal_norm_operatorQ1_sq_le`,
  `norm_operatorQ1_sq_le`: Parseval formula and `\eqref{estQ}` high-frequency bounds on `Q₁`.
* `norm_operatorP_sq_eq_tsum`, `norm_operatorP_sq_le`, `norm_operatorP_le_two_log_mul_grad`:
  Parseval formula and exact `\eqref{estP}` energy bound `‖P u‖² ≤ 4 (log γ)² ‖u_y‖²`.
* `inner_operatorP_eq_tsum`, `inner_operatorP_comm`, `inner_operatorP_self`,
  `inner_operatorP_self_nonpos`, `norm_operatorP_apply_le`, `norm_operatorP_le`,
  `norm_operatorQ2_apply_le`: boundedness, symmetry, and negative semi-definiteness on `L²`.

## Source correspondence

`elsarticle-template.tex` (`arXiv:2206.11323v2`):
* `\eqref{Q}`, `P = Q + 2 ∂²/∂y² + 2 k²` (L285, L299--307, L973):
  `operatorQ1_summable_of_h2_dirichlet`, `hasSum_operatorQ1`, `inner_operatorQ1_dirichletSineL2`,
  `inner_operatorQ2_dirichletSineL2`, `inner_operatorQ_dirichletSineL2`,
  `inner_operatorP_dirichletSineL2`, `operatorQ1_dirichletSineL2`, `operatorQ2_dirichletSineL2`,
  `operatorQ_dirichletSineL2`, `operatorP_dirichletSineL2`,
  `operatorP_eq_Q_add_two_secondDeriv_add_two_k_sq`.
* `\eqref{estQ}` (L311): `norm_operatorQ1_sq_eq_tsum`, `sum_operatorQ1_sq_finset_le`,
  `ofReal_norm_operatorQ1_sq_le`, `norm_operatorQ1_sq_le`.
* `\eqref{estP}` (L326): `norm_operatorP_sq_eq_tsum`, `norm_operatorP_sq_le`,
  `norm_operatorP_le_two_log_mul_grad`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11323

open MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Parseval Helpers on `UnitIntervalL2` -/

private lemma hasSum_inner_dirichletSineL2_sq (v : UnitIntervalL2) :
    HasSum (fun j : ℕ ↦ ⟪v, dirichletSineL2 j⟫ ^ 2) (‖v‖ ^ 2) := by
  have h := dirichletSineBasis.hasSum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun j ↦ ?_
  rw [dirichletSineBasis_apply, real_inner_comm (dirichletSineL2 j) v,
    sq]

private lemma hasSum_inner_dirichletSineL2_mul (u v : UnitIntervalL2) :
    HasSum (fun j : ℕ ↦
        ⟪u, dirichletSineL2 j⟫ * ⟪v, dirichletSineL2 j⟫)
      ⟪u, v⟫ := by
  have h := dirichletSineBasis.hasSum_inner_mul_inner u v
  refine h.congr_fun fun j ↦ ?_
  rw [dirichletSineBasis_apply, real_inner_comm (dirichletSineL2 j) v]

/-! ### Spectral Summability and Fourier Coefficients of `Q₁, Q₂, Q, P` -/

private def operatorQ1Coeff (k γ : ℝ) (v : UnitIntervalL2) (j : ℕ) : ℝ :=
  if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
    2 * eigenFreq k j * ⟪dirichletSineL2 j, v⟫
  else 0

private lemma memℓp_operatorQ1Coeff (k γ : ℝ) {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) :
    Memℓp (operatorQ1Coeff k γ (h2ValL u)) 2 := by
  have hsum := (summable_eigenvalue_sq_mul_sq_of_h2_dirichlet hu).mul_left (4 : ℝ)
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) hsum
  dsimp only [operatorQ1Coeff]
  split_ifs with hj
  · have hpos : 0 < eigenFreq k j := hj.1
    have hle : eigenFreq k j ≤ dirichletEigenvalue j := by
      rw [eigenFreq_def]
      linarith [sq_nonneg k]
    have hsq : eigenFreq k j ^ 2 ≤ dirichletEigenvalue j ^ 2 :=
      pow_le_pow_left₀ hpos.le hle 2
    rw [real_inner_comm]
    calc
      (2 * eigenFreq k j * ⟪h2ValL u, dirichletSineL2 j⟫) ^ 2
          = 4 * (eigenFreq k j ^ 2 * ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2) := by ring
      _ ≤ 4 * (dirichletEigenvalue j ^ 2 *
            ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2) := by
          gcongr
  · rw [zero_pow two_ne_zero]
    positivity

private lemma hasSum_operatorQ1_repr_symm (k γ : ℝ) {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) :
    HasSum (fun j : ℕ ↦ operatorQ1Coeff k γ (h2ValL u) j • dirichletSineL2 j)
      (dirichletSineBasis.repr.symm
        ⟨operatorQ1Coeff k γ (h2ValL u), memℓp_operatorQ1Coeff k γ hu⟩) := by
  have h := dirichletSineBasis.hasSum_repr_symm
    ⟨operatorQ1Coeff k γ (h2ValL u), memℓp_operatorQ1Coeff k γ hu⟩
  refine h.congr_fun fun j ↦ ?_
  rw [dirichletSineBasis_apply]

/-- Unconditional summability of the spectral expansion defining `operatorQ1 k γ (h2ValL u)` for
`u ∈ H²(0, 1) ∩ H¹₀(0, 1)`. -/
theorem operatorQ1_summable_of_h2_dirichlet (k γ : ℝ) {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) :
    Summable fun j : ℕ ↦
      (if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
        2 * eigenFreq k j * ⟪dirichletSineL2 j, h2ValL u⟫ else 0) •
        dirichletSineL2 j :=
  (hasSum_operatorQ1_repr_symm k γ hu).summable

private lemma operatorQ1_eq_repr_symm (k γ : ℝ) {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) :
    operatorQ1 k γ (h2ValL u) =
      dirichletSineBasis.repr.symm
        ⟨operatorQ1Coeff k γ (h2ValL u), memℓp_operatorQ1Coeff k γ hu⟩ := by
  rw [operatorQ1_def]
  exact (hasSum_operatorQ1_repr_symm k γ hu).tsum_eq

/-- Convergence (`HasSum`) of the spectral expansion of `operatorQ1 k γ (h2ValL u)` for
`u ∈ H²(0, 1) ∩ H¹₀(0, 1)`. -/
theorem hasSum_operatorQ1 (k γ : ℝ) {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) :
    HasSum (fun j : ℕ ↦
        (if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
          2 * eigenFreq k j * ⟪dirichletSineL2 j, h2ValL u⟫ else 0) •
          dirichletSineL2 j)
      (operatorQ1 k γ (h2ValL u)) := by
  rw [operatorQ1_eq_repr_symm k γ hu]
  exact hasSum_operatorQ1_repr_symm k γ hu

/-- Fourier sine coefficient of `operatorQ1 k γ (h2ValL u)` for `u ∈ H²(0, 1) ∩ H¹₀(0, 1)`. -/
theorem inner_operatorQ1_dirichletSineL2 (k γ : ℝ) {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) (j : ℕ) :
    ⟪operatorQ1 k γ (h2ValL u), dirichletSineL2 j⟫ =
      if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
        2 * eigenFreq k j * ⟪h2ValL u, dirichletSineL2 j⟫
      else 0 := by
  rw [operatorQ1_eq_repr_symm k γ hu, real_inner_comm,
    ← dirichletSineBasis_repr_apply, LinearIsometryEquiv.apply_symm_apply]
  change operatorQ1Coeff k γ (h2ValL u) j = _
  simp only [operatorQ1Coeff, real_inner_comm]

/-- Fourier sine coefficient of `operatorQ2 k v` for any `v ∈ L²(0, 1)`. -/
theorem inner_operatorQ2_dirichletSineL2 (k : ℝ) (v : UnitIntervalL2) (j : ℕ) :
    ⟪operatorQ2 k v, dirichletSineL2 j⟫ =
      if eigenFreq k j < 0 then 2 * eigenFreq k j * ⟪v, dirichletSineL2 j⟫
      else 0 := by
  rw [operatorQ2_apply, inner_smul_left, sum_inner, conj_trivial]
  simp only [inner_smul_left, conj_trivial, inner_dirichletSineL2, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', mem_finsetA3_iff, mem_setA3_iff]
  rw [real_inner_comm v (dirichletSineL2 j)]
  split_ifs <;> ring

/-- Fourier sine coefficient of `operatorQ k γ (h2ValL u)` for `u ∈ H²(0, 1) ∩ H¹₀(0, 1)`. -/
theorem inner_operatorQ_dirichletSineL2 (k γ : ℝ) {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) (j : ℕ) :
    ⟪operatorQ k γ (h2ValL u), dirichletSineL2 j⟫ =
      if (0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j) ∨ eigenFreq k j < 0 then
        2 * eigenFreq k j * ⟪h2ValL u, dirichletSineL2 j⟫
      else 0 := by
  rw [operatorQ_def, inner_add_left, inner_operatorQ1_dirichletSineL2 k γ hu j,
    inner_operatorQ2_dirichletSineL2]
  by_cases h1 : 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j <;>
    by_cases h2 : eigenFreq k j < 0
  · linarith [h1.1]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Fourier sine coefficient of `operatorP k γ v` for any `v ∈ L²(0, 1)`. -/
theorem inner_operatorP_dirichletSineL2 (k γ : ℝ) (v : UnitIntervalL2) (j : ℕ) :
    ⟪operatorP k γ v, dirichletSineL2 j⟫ =
      if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then
        -2 * eigenFreq k j * ⟪v, dirichletSineL2 j⟫
      else 0 := by
  rw [operatorP_apply, inner_smul_left, sum_inner, conj_trivial]
  simp only [inner_smul_left, conj_trivial, inner_dirichletSineL2, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', mem_finsetNotBUnionA3_iff_bounds]
  rw [real_inner_comm v (dirichletSineL2 j)]
  split_ifs <;> ring

/-- Action of `operatorQ1 k γ` on a single Dirichlet sine mode `dirichletSineL2 j`. -/
theorem operatorQ1_dirichletSineL2 (k γ : ℝ) (j : ℕ) :
    operatorQ1 k γ (dirichletSineL2 j) =
      (if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
        2 * eigenFreq k j else 0) • dirichletSineL2 j := by
  rw [operatorQ1_def]
  have hts : ∑' i : ℕ,
      (if 0 < eigenFreq k i ∧ (Real.log γ) ^ 2 < eigenFreq k i then
        2 * eigenFreq k i * ⟪dirichletSineL2 i, dirichletSineL2 j⟫
      else 0) • dirichletSineL2 i =
      (if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
        2 * eigenFreq k j * ⟪dirichletSineL2 j, dirichletSineL2 j⟫
      else 0) • dirichletSineL2 j := by
    refine tsum_eq_single j fun i hi ↦ ?_
    simp [inner_dirichletSineL2, hi]
  rw [hts, inner_dirichletSineL2]
  simp

/-- Action of `operatorQ2 k` on a single Dirichlet sine mode `dirichletSineL2 j`. -/
theorem operatorQ2_dirichletSineL2 (k : ℝ) (j : ℕ) :
    operatorQ2 k (dirichletSineL2 j) =
      (if eigenFreq k j < 0 then 2 * eigenFreq k j else 0) • dirichletSineL2 j := by
  rw [operatorQ2_apply]
  simp only [inner_dirichletSineL2, mul_ite, mul_one, mul_zero, ite_smul,
    zero_smul, Finset.sum_ite_eq', mem_finsetA3_iff, mem_setA3_iff]
  split_ifs <;> simp [smul_smul]

/-- Action of `operatorQ k γ` on a single Dirichlet sine mode `dirichletSineL2 j`. -/
theorem operatorQ_dirichletSineL2 (k γ : ℝ) (j : ℕ) :
    operatorQ k γ (dirichletSineL2 j) =
      (if (0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j) ∨ eigenFreq k j < 0 then
        2 * eigenFreq k j else 0) • dirichletSineL2 j := by
  rw [operatorQ_def, operatorQ1_dirichletSineL2, operatorQ2_dirichletSineL2, ← add_smul]
  congr 1
  by_cases h1 : 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j <;>
    by_cases h2 : eigenFreq k j < 0
  · linarith [h1.1]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Action of `operatorP k γ` on a single Dirichlet sine mode `dirichletSineL2 j`. -/
theorem operatorP_dirichletSineL2 (k γ : ℝ) (j : ℕ) :
    operatorP k γ (dirichletSineL2 j) =
      (if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then
        -2 * eigenFreq k j else 0) • dirichletSineL2 j := by
  rw [operatorP_apply]
  simp only [inner_dirichletSineL2, mul_ite, mul_one, mul_zero, ite_smul,
    zero_smul, Finset.sum_ite_eq', mem_finsetNotBUnionA3_iff_bounds]
  split_ifs <;> simp [smul_smul]

/-! ### Operator Identity `P = Q + 2 ∂²_{yy} + 2 k²` on `H² ∩ H¹₀` -/

/-- Exact operator identity `P u = Q u + 2 u_{yy} + 2 k² u` in `L²(0, 1)` for
`u ∈ H²(0, 1) ∩ H¹₀(0, 1)` (`elsarticle-template.tex:L285, L306`). -/
theorem operatorP_eq_Q_add_two_secondDeriv_add_two_k_sq (k γ : ℝ) {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) :
    operatorP k γ (h2ValL u) =
      operatorQ k γ (h2ValL u) + (2 : ℝ) • h2SecondDerivL u + (2 * k ^ 2) • h2ValL u := by
  apply dirichletSineBasis.repr.injective
  refine lp.ext (funext fun j ↦ ?_)
  rw [dirichletSineBasis_repr_apply, dirichletSineBasis_repr_apply,
    real_inner_comm (operatorP k γ (h2ValL u)) (dirichletSineL2 j),
    real_inner_comm (operatorQ k γ (h2ValL u) + _ + _) (dirichletSineL2 j),
    inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
    inner_operatorP_dirichletSineL2, inner_operatorQ_dirichletSineL2 k γ hu j,
    inner_h2SecondDeriv_dirichletSineL2 hu j]
  split_ifs with h1 h2 h2
  · exfalso
    rcases h2 with ⟨_, hgt⟩ | hlt <;> linarith [h1.1, h1.2]
  · rw [eigenFreq_def]
    ring
  · rw [eigenFreq_def]
    ring
  · exfalso
    push Not at h1 h2
    have hgt : (Real.log γ) ^ 2 < eigenFreq k j := h1 h2.2
    linarith [h2.1 (lt_of_le_of_lt (sq_nonneg _) hgt)]

/-! ### Parseval Formula and High-Frequency Bounds for `Q₁` -/

private lemma hasSum_norm_operatorQ1_sq_terms (k γ : ℝ) {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) :
    HasSum (fun j : ℕ ↦
        (if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
          (eigenFreq k j) ^ 2 * ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2 else 0))
      (‖operatorQ1 k γ (h2ValL u)‖ ^ 2 / 4) := by
  have hp := hasSum_inner_dirichletSineL2_sq (operatorQ1 k γ (h2ValL u))
  have hp4 := hp.div_const (4 : ℝ)
  refine hp4.congr_fun fun j ↦ ?_
  rw [inner_operatorQ1_dirichletSineL2 k γ hu j]
  split_ifs <;> ring

/-- Summability of `λ_{j,k}² ⟨u, φ_j⟩²` on the high-frequency set `B` for
`u ∈ H²(0, 1) ∩ H¹₀(0, 1)`. -/
theorem summable_operatorQ1_sq_of_h2_dirichlet (k γ : ℝ) {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) :
    Summable fun j : ℕ ↦
      if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
        (eigenFreq k j) ^ 2 * ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2
      else 0 :=
  (hasSum_norm_operatorQ1_sq_terms k γ hu).summable

/-- Parseval identity for `‖Q₁ u‖²` on `H²(0, 1) ∩ H¹₀(0, 1)`. -/
theorem norm_operatorQ1_sq_eq_tsum (k γ : ℝ) {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) :
    ‖operatorQ1 k γ (h2ValL u)‖ ^ 2 =
      4 * ∑' j : ℕ,
        if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
          (eigenFreq k j) ^ 2 * ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2
        else 0 := by
  have h := (hasSum_norm_operatorQ1_sq_terms k γ hu).tsum_eq
  linarith

private lemma operatorQ1_term_le_exp {k γ : ℝ} (hγ : 1 < γ) (u : H2Unit) (j : ℕ) :
    (if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
      (eigenFreq k j) ^ 2 * ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2 else 0) ≤
      γ ^ (-2 : ℝ) *
        (if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
          (eigenFreq k j) ^ 2 * Real.exp (2 * Real.sqrt (eigenFreq k j)) *
            ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2 else 0) := by
  split_ifs with hj
  · have hγpos : 0 < γ := zero_lt_one.trans hγ
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ
    have hsqrt_gt : Real.log γ < Real.sqrt (eigenFreq k j) := by
      by_contra hnot
      have hle : Real.sqrt (eigenFreq k j) ≤ Real.log γ := le_of_not_gt hnot
      have hsq : eigenFreq k j ≤ (Real.log γ) ^ 2 := by
        simpa [Real.sq_sqrt hj.1.le] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      linarith [hj.2]
    have hexp_le : Real.exp (-2 * Real.sqrt (eigenFreq k j)) ≤ γ ^ (-2 : ℝ) := by
      rw [Real.rpow_def_of_pos hγpos (-2), mul_comm (Real.log γ) (-2)]
      exact Real.exp_le_exp.mpr (by linarith)
    have hnn : 0 ≤ (eigenFreq k j) ^ 2 * Real.exp (2 * Real.sqrt (eigenFreq k j)) *
        ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2 := by positivity
    calc
      (eigenFreq k j) ^ 2 * ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2
          = (Real.exp (-2 * Real.sqrt (eigenFreq k j)) *
              Real.exp (2 * Real.sqrt (eigenFreq k j))) *
              ((eigenFreq k j) ^ 2 * ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2) := by
            rw [← Real.exp_add]
            simp
      _ = Real.exp (-2 * Real.sqrt (eigenFreq k j)) *
              ((eigenFreq k j) ^ 2 * Real.exp (2 * Real.sqrt (eigenFreq k j)) *
                ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2) := by ring
      _ ≤ γ ^ (-2 : ℝ) *
            ((eigenFreq k j) ^ 2 * Real.exp (2 * Real.sqrt (eigenFreq k j)) *
              ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le hnn
  · rw [mul_zero]

/-- Unconditional finite-sum high-frequency bound for `Q₁` on `H²(0, 1) ∩ H¹₀(0, 1)` when `1 < γ`.
-/
theorem sum_operatorQ1_sq_finset_le {k γ : ℝ} (hγ : 1 < γ) (s : Finset ℕ) (u : H2Unit) :
    4 * ∑ j ∈ s,
        (if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
          (eigenFreq k j) ^ 2 * ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2 else 0) ≤
      4 * γ ^ (-2 : ℝ) * ∑ j ∈ s,
        (if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
          (eigenFreq k j) ^ 2 * Real.exp (2 * Real.sqrt (eigenFreq k j)) *
            ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2 else 0) := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ operatorQ1_term_le_exp hγ u j

/-- Unconditional `ℝ≥0∞`-valued `\eqref{estQ}` bound for `Q₁` on `H²(0, 1) ∩ H¹₀(0, 1)` when
`1 < γ`, avoiding the totalized `tsum = 0` fallback on divergent series. -/
theorem ofReal_norm_operatorQ1_sq_le {k γ : ℝ} (hγ : 1 < γ) {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) :
    ENNReal.ofReal (‖operatorQ1 k γ (h2ValL u)‖ ^ 2) ≤
      ENNReal.ofReal (4 * γ ^ (-2 : ℝ)) * ∑' j : ℕ, ENNReal.ofReal
        (if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
          (eigenFreq k j) ^ 2 * Real.exp (2 * Real.sqrt (eigenFreq k j)) *
            ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2 else 0) := by
  have hsum := summable_operatorQ1_sq_of_h2_dirichlet k γ hu
  rw [norm_operatorQ1_sq_eq_tsum k γ hu,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by split_ifs <;> positivity) hsum,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← ENNReal.tsum_mul_left]
  refine CompleteLattice.summable.tsum_le_tsum (fun j ↦ ?_) CompleteLattice.summable
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_lt_one.trans hγ).le _)]
  exact ENNReal.ofReal_le_ofReal (operatorQ1_term_le_exp hγ u j)

/-- High-frequency `Q₁` estimate in `ℝ` for `1 < γ` and `u ∈ H²(0, 1) ∩ H¹₀(0, 1)`, guarded by
summability of the exponentially weighted series. -/
theorem norm_operatorQ1_sq_le {k γ : ℝ} (hγ : 1 < γ) {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2)
    (hs : Summable fun j : ℕ ↦
      if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
        (eigenFreq k j) ^ 2 * Real.exp (2 * Real.sqrt (eigenFreq k j)) *
          ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2
      else 0) :
    ‖operatorQ1 k γ (h2ValL u)‖ ^ 2 ≤
      4 * γ ^ (-2 : ℝ) * ∑' j : ℕ,
        if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
          (eigenFreq k j) ^ 2 * Real.exp (2 * Real.sqrt (eigenFreq k j)) *
            ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2
        else 0 := by
  have hsum_lhs := summable_operatorQ1_sq_of_h2_dirichlet k γ hu
  have hsum_rhs := hs.mul_left (γ ^ (-2 : ℝ))
  rw [norm_operatorQ1_sq_eq_tsum k γ hu, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← tsum_mul_left]
  exact hsum_lhs.tsum_le_tsum (fun j ↦ operatorQ1_term_le_exp hγ u j) hsum_rhs

/-! ### Parseval Formula and Exact `\eqref{estP}` Bound for `P` -/

private lemma hasSum_norm_operatorP_sq_of_l2 (k γ : ℝ) (v : UnitIntervalL2) :
    HasSum (fun j : ℕ ↦
        (if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then
          4 * (eigenFreq k j) ^ 2
        else 0) * ⟪v, dirichletSineL2 j⟫ ^ 2)
      (‖operatorP k γ v‖ ^ 2) := by
  refine (hasSum_inner_dirichletSineL2_sq (operatorP k γ v)).congr_fun fun j ↦ ?_
  rw [inner_operatorP_dirichletSineL2]
  split_ifs <;> ring

/-- Parseval identity for `‖P u‖²` on `H¹₀(0, 1)`. -/
theorem norm_operatorP_sq_eq_tsum (k γ : ℝ) (u : H01Unit) :
    ‖operatorP k γ (h01ValL u)‖ ^ 2 =
      ∑' j : ℕ,
        (if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then
          4 * (eigenFreq k j) ^ 2
        else 0) * ⟪h01ValL u, dirichletSineL2 j⟫ ^ 2 :=
  (hasSum_norm_operatorP_sq_of_l2 k γ (h01ValL u)).tsum_eq.symm

/-- Exact `\eqref{estP}` energy bound (`elsarticle-template.tex:L326`): for ALL `k, γ : ℝ` and
`u : H¹₀(0, 1)`, `‖P u‖² ≤ 4 (log γ)² ‖u_y‖²`. -/
theorem norm_operatorP_sq_le (k γ : ℝ) (u : H01Unit) :
    ‖operatorP k γ (h01ValL u)‖ ^ 2 ≤ 4 * (Real.log γ) ^ 2 * ‖h01GradL u‖ ^ 2 := by
  have hP := hasSum_norm_operatorP_sq_of_l2 k γ (h01ValL u)
  have hRHS := (hasSum_norm_h01Grad_sq u).mul_left (4 * (Real.log γ) ^ 2)
  rw [← hP.tsum_eq, ← hRHS.tsum_eq]
  refine hP.summable.tsum_le_tsum (fun j ↦ ?_) hRHS.summable
  have hsq_nn : 0 ≤ ⟪h01ValL u, dirichletSineL2 j⟫ ^ 2 := sq_nonneg _
  have hμ_nn : 0 ≤ dirichletEigenvalue j := (dirichletEigenvalue_pos j).le
  split_ifs with hj
  · have hlam_le_mu : eigenFreq k j ≤ dirichletEigenvalue j := by
      rw [eigenFreq_def]; linarith [sq_nonneg k]
    have hstep : 4 * eigenFreq k j ^ 2 ≤ 4 * (Real.log γ) ^ 2 * dirichletEigenvalue j := by
      have h1 : eigenFreq k j * eigenFreq k j ≤ (Real.log γ) ^ 2 * dirichletEigenvalue j :=
        mul_le_mul hj.2 hlam_le_mu hj.1 (sq_nonneg _)
      nlinarith
    calc
      4 * eigenFreq k j ^ 2 * ⟪h01ValL u, dirichletSineL2 j⟫ ^ 2
          ≤ (4 * (Real.log γ) ^ 2 * dirichletEigenvalue j) *
              ⟪h01ValL u, dirichletSineL2 j⟫ ^ 2 :=
            mul_le_mul_of_nonneg_right hstep hsq_nn
      _ = 4 * (Real.log γ) ^ 2 * (dirichletEigenvalue j *
            ⟪h01ValL u, dirichletSineL2 j⟫ ^ 2) := by ring
  · simp only [zero_mul]; positivity

/-- Square-root form of `\eqref{estP}`: for `1 ≤ γ` and `u ∈ H¹₀(0, 1)`,
`‖P u‖ ≤ 2 (log γ) ‖u_y‖`. -/
theorem norm_operatorP_le_two_log_mul_grad {k γ : ℝ} (hγ : 1 ≤ γ) (u : H01Unit) :
    ‖operatorP k γ (h01ValL u)‖ ≤ 2 * Real.log γ * ‖h01GradL u‖ := by
  have hlog : 0 ≤ Real.log γ := Real.log_nonneg hγ
  have hsq : ‖operatorP k γ (h01ValL u)‖ ^ 2 ≤ (2 * Real.log γ * ‖h01GradL u‖) ^ 2 := by
    calc
      ‖operatorP k γ (h01ValL u)‖ ^ 2
          ≤ 4 * (Real.log γ) ^ 2 * ‖h01GradL u‖ ^ 2 := norm_operatorP_sq_le k γ u
      _ = (2 * Real.log γ * ‖h01GradL u‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-! ### Boundedness, Symmetry, and Quadratic Form of `P` and `Q₂` on `L²(0, 1)` -/

/-- Spectral series expansion of `⟪P u, v⟫` for `u, v ∈ L²(0, 1)`. -/
theorem inner_operatorP_eq_tsum (k γ : ℝ) (u v : UnitIntervalL2) :
    ⟪operatorP k γ u, v⟫ =
      ∑' j : ℕ,
        (if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then
          -2 * eigenFreq k j
        else 0) *
          ⟪u, dirichletSineL2 j⟫ * ⟪v, dirichletSineL2 j⟫ := by
  have h := (hasSum_inner_dirichletSineL2_mul (operatorP k γ u) v).tsum_eq.symm
  rw [h]
  congr 1
  ext j
  rw [inner_operatorP_dirichletSineL2]
  split_ifs <;> ring

/-- Symmetry of `operatorP k γ` on `L²(0, 1)`: `⟪P u, v⟫ = ⟪u, P v⟫`. -/
theorem inner_operatorP_comm (k γ : ℝ) (u v : UnitIntervalL2) :
    ⟪operatorP k γ u, v⟫ = ⟪u, operatorP k γ v⟫ := by
  rw [inner_operatorP_eq_tsum, real_inner_comm (operatorP k γ v) u, inner_operatorP_eq_tsum]
  congr 1
  ext j
  ring

/-- Spectral quadratic form identity for `⟪P v, v⟫` on `L²(0, 1)`. -/
theorem inner_operatorP_self (k γ : ℝ) (v : UnitIntervalL2) :
    ⟪operatorP k γ v, v⟫ =
      ∑' j : ℕ,
        (if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then
          -2 * eigenFreq k j
        else 0) * ⟪v, dirichletSineL2 j⟫ ^ 2 := by
  rw [inner_operatorP_eq_tsum]
  congr 1
  ext j
  ring

/-- Negative semi-definiteness of `operatorP k γ` on `L²(0, 1)`: `⟪P v, v⟫ ≤ 0`. -/
theorem inner_operatorP_self_nonpos (k γ : ℝ) (v : UnitIntervalL2) :
    ⟪operatorP k γ v, v⟫ ≤ 0 := by
  rw [operatorP_apply, inner_smul_left, conj_trivial, sum_inner]
  have hsum : 0 ≤ ∑ j ∈ finsetNotBUnionA3 k γ,
      ⟪(eigenFreq k j * ⟪dirichletSineL2 j, v⟫) •
        dirichletSineL2 j, v⟫ := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    rw [mem_finsetNotBUnionA3_iff_bounds] at hj
    rw [inner_smul_left, conj_trivial, mul_assoc, ← sq]
    exact mul_nonneg hj.1 (sq_nonneg _)
  linarith

/-- `L²(0, 1)` operator-application bound `‖P v‖ ≤ 2 (log γ)² ‖v‖`. -/
theorem norm_operatorP_apply_le (k γ : ℝ) (v : UnitIntervalL2) :
    ‖operatorP k γ v‖ ≤ 2 * (Real.log γ) ^ 2 * ‖v‖ := by
  have hP := hasSum_norm_operatorP_sq_of_l2 k γ v
  have hRHS := (hasSum_inner_dirichletSineL2_sq v).mul_left ((2 * (Real.log γ) ^ 2) ^ 2)
  have hsq : ‖operatorP k γ v‖ ^ 2 ≤ (2 * (Real.log γ) ^ 2 * ‖v‖) ^ 2 := by
    rw [mul_pow, ← hP.tsum_eq, ← hRHS.tsum_eq]
    refine hP.summable.tsum_le_tsum (fun j ↦ ?_) hRHS.summable
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    split_ifs with hj
    · have : eigenFreq k j ^ 2 ≤ ((Real.log γ) ^ 2) ^ 2 := pow_le_pow_left₀ hj.1 hj.2 2
      linarith
    · positivity
  exact le_of_sq_le_sq hsq (by positivity)

/-- Operator norm bound `‖operatorP k γ‖ ≤ 2 (log γ)²` in `L²(0, 1) →L[ℝ] L²(0, 1)`. -/
theorem norm_operatorP_le (k γ : ℝ) :
    ‖operatorP k γ‖ ≤ 2 * (Real.log γ) ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound (operatorP k γ) (by positivity) (norm_operatorP_apply_le k γ)

/-- `L²(0, 1)` operator-application bound `‖Q₂ v‖ ≤ 2 k² ‖v‖`. -/
theorem norm_operatorQ2_apply_le (k : ℝ) (v : UnitIntervalL2) :
    ‖operatorQ2 k v‖ ≤ 2 * k ^ 2 * ‖v‖ := by
  have hQ2 : HasSum (fun j : ℕ ↦
      (if eigenFreq k j < 0 then 4 * eigenFreq k j ^ 2 else 0) *
        ⟪v, dirichletSineL2 j⟫ ^ 2)
      (‖operatorQ2 k v‖ ^ 2) := by
    refine (hasSum_inner_dirichletSineL2_sq (operatorQ2 k v)).congr_fun fun j ↦ ?_
    rw [inner_operatorQ2_dirichletSineL2]
    split_ifs <;> ring
  have hRHS := (hasSum_inner_dirichletSineL2_sq v).mul_left ((2 * k ^ 2) ^ 2)
  have hsq : ‖operatorQ2 k v‖ ^ 2 ≤ (2 * k ^ 2 * ‖v‖) ^ 2 := by
    rw [mul_pow, ← hQ2.tsum_eq, ← hRHS.tsum_eq]
    refine hQ2.summable.tsum_le_tsum (fun j ↦ ?_) hRHS.summable
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    split_ifs with hj
    · have hμ : 0 < dirichletEigenvalue j :=
        dirichletEigenvalue_pos j
      have hbnd : eigenFreq k j ^ 2 ≤ k ^ 4 := by rw [eigenFreq_def] at hj ⊢; nlinarith
      linarith
    · positivity
  exact le_of_sq_le_sq hsq (by positivity)

end Papers.arxiv_2206_11323
