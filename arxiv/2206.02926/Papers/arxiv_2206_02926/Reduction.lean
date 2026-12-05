module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graeme W. Milton, Mihai Putinar, "A theory
   of composites perspective on matrix valued Stieltjes functions", arXiv:2206.02926,
   https://arxiv.org/abs/2206.02926, DOI: https://doi.org/10.1016/j.exmath.2022.12.005. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02926.Composites
public import Papers.arxiv_2206_02926.MatrixInversion

/-!
# One-Step Degree Reduction and Continued-Fraction Algorithm for Class `𝒢` (Section 3.2)

Formalizes Section 3.2 of Milton and Putinar (`arXiv:2206.02926`), establishing the algebraic
reduction identity `\eqref{mainstep}`, **Theorem 3.5 (`\ref{reduction}`)**, and finite J-fraction
termination in at most `δ(f)` steps.

## Main declarations

* `Papers.«arxiv-2206.02926».mainStepRemainder_eq_purePole`: algebraic identity `\eqref{mainstep}`
  `-(f(z) - f(0) - f'(0) z) / z^2 = ∑_{j=1}^d (C_j / λ_j^2) / (z + λ_j)`.
* `Papers.«arxiv-2206.02926».reflectedSubtracted_eq`: decomposition into reflection
  `g₁(z) = z (f(1/z) - f(0))` followed by subtraction at infinity (`lines 756–771`).
* `Papers.«arxiv-2206.02926».reductionStep_isInClassG_and_degree_lt`: **Theorem 3.5
  (`\ref{reduction}`)** — invariance of `𝒢` and strict degree reduction `δ(f₁) < δ(f)`.
* `Papers.«arxiv-2206.02926».exists_matrix_continued_fraction`: finite termination at an affine
  element `A_k z + B_k` (`δ = 0`) in at most `δ(f)` steps with explicit matrix continued-fraction
  and reflected J-fraction expansions.
* `Papers.«arxiv-2206.02926».exists_noncommuting_classG_witness`: explicit `2 × 2` non-commuting
  realization in `𝒢` of partial McMillan degree `2`.

## Source correspondence

* `RationalFunction11.tex`, Section 3 (equation `\eqref{mainstep}`, Theorem 3.5 /
  `\label{reduction}`, and J-fraction termination, lines 748–801).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_02926

open scoped ComplexOrder Matrix

section AlgebraicStep

variable {n : Type*} [Fintype n]

/-- Scalar identity behind `\eqref{mainstep}` (lines 783–784):
`z⁻² (-(z + λ)⁻¹ + λ⁻¹ - z λ⁻²) = -λ⁻² (z + λ)⁻¹` for `z ≠ 0`, `λ ≠ 0`, `z + λ ≠ 0`. -/
private lemma mainStep_scalar_id {z l : ℂ} (hz : z ≠ 0) (hl : l ≠ 0) (hzl : z + l ≠ 0) :
    (z ^ 2)⁻¹ * (-(z + l)⁻¹ + l⁻¹ - z * (l ^ 2)⁻¹) = -((l ^ 2)⁻¹ * (z + l)⁻¹) := by
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  field_simp [hz, hz2, hl, hl2, hzl]
  ring

/-- **Algebraic Reduction Identity (`\eqref{mainstep}`, lines 766–785)**: for any
`rep : ClassGRep n d` and `z ≠ 0` outside the pole set `{-λ_1, …, -λ_d}`,
`(f(z) - f(0) - f'(0) z) / z^2 = -∑_{j=1}^d (C_j / λ_j^2) / (z + λ_j)`. -/
theorem mainStepRemainder_eq_purePole {d : ℕ} (rep : ClassGRep n d) {z : ℂ}
    (hz : z ≠ 0) (hpole : ∀ j, z + (rep.lam j : ℂ) ≠ 0) :
    (z ^ 2)⁻¹ • (rep.eval z - rep.eval 0 - z • rep.derivZero) =
      purePoleEval rep.lam (fun j => (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j) z := by
  rw [rep.eval_zero]
  simp only [ClassGRep.eval_def, ClassGRep.derivZero_def, purePoleEval_def]
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.neg_apply, smul_eq_mul]
  have hsum : ∑ j, (-(z + (rep.lam j : ℂ))⁻¹ + (rep.lam j : ℂ)⁻¹ -
      z * ((rep.lam j : ℂ) ^ 2)⁻¹) * rep.C j u v =
      -∑ j, (z + (rep.lam j : ℂ))⁻¹ * rep.C j u v +
        ∑ j, (rep.lam j : ℂ)⁻¹ * rep.C j u v -
        z * ∑ j, ((rep.lam j : ℂ) ^ 2)⁻¹ * rep.C j u v := by
    simp only [sub_eq_add_neg, add_mul, neg_mul, mul_assoc, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.mul_sum]
  have hlin : z * rep.A u v + rep.B u v - ∑ j, (z + (rep.lam j : ℂ))⁻¹ * rep.C j u v -
      (rep.B u v - ∑ j, (rep.lam j : ℂ)⁻¹ * rep.C j u v) -
      z * (rep.A u v + ∑ j, ((rep.lam j : ℂ) ^ 2)⁻¹ * rep.C j u v) =
      ∑ j, (-(z + (rep.lam j : ℂ))⁻¹ + (rep.lam j : ℂ)⁻¹ -
        z * ((rep.lam j : ℂ) ^ 2)⁻¹) * rep.C j u v := by
    rw [hsum]
    ring
  rw [hlin, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hl : (rep.lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rep.lam_pos j).ne'
  calc (z ^ 2)⁻¹ * ((-(z + (rep.lam j : ℂ))⁻¹ + (rep.lam j : ℂ)⁻¹ -
          z * ((rep.lam j : ℂ) ^ 2)⁻¹) * rep.C j u v)
      = ((z ^ 2)⁻¹ * (-(z + (rep.lam j : ℂ))⁻¹ + (rep.lam j : ℂ)⁻¹ -
          z * ((rep.lam j : ℂ) ^ 2)⁻¹)) * rep.C j u v := by ring
    _ = -(((rep.lam j : ℂ) ^ 2)⁻¹ * (z + (rep.lam j : ℂ))⁻¹) * rep.C j u v := by
          rw [mainStep_scalar_id hz hl (hpole j)]
    _ = -((z + (rep.lam j : ℂ))⁻¹ * (((rep.lam j : ℂ) ^ 2)⁻¹ * rep.C j u v)) := by ring

/-- Two-step decomposition of the reduction operator (lines 756–771): setting
`g₁(w) = w (f(1/w) - f(0))` (`rep.reflect.eval w - w • rep.eval 0`), we have
`z⁻¹ (g₁(1/z) - f'(0)) = (f(z) - f(0) - f'(0) z) / z^2`. -/
theorem reflectedSubtracted_eq {d : ℕ} (rep : ClassGRep n d) {z : ℂ}
    (hz : z ≠ 0) (hpole : ∀ j, z + (rep.lam j : ℂ) ≠ 0) :
    z⁻¹ • (rep.reflect.eval z⁻¹ - z⁻¹ • rep.eval 0 - rep.derivZero) =
      purePoleEval rep.lam (fun j => (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j) z := by
  have hzinv : z⁻¹ ≠ 0 := inv_ne_zero hz
  have hpole_inv : ∀ j, z⁻¹ + ((rep.lam j : ℂ)⁻¹) ≠ 0 := by
    intro j h0
    apply hpole j
    have hl : (rep.lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rep.lam_pos j).ne'
    have hmul : z * (z⁻¹ + (rep.lam j : ℂ)⁻¹) * (rep.lam j : ℂ) = 0 := by
      rw [h0, mul_zero, zero_mul]
    calc z + (rep.lam j : ℂ)
        = (z * z⁻¹) * (rep.lam j : ℂ) + z * ((rep.lam j : ℂ)⁻¹ * (rep.lam j : ℂ)) := by
            rw [mul_inv_cancel₀ hz, inv_mul_cancel₀ hl, one_mul, mul_one, add_comm]
      _ = z * (z⁻¹ + (rep.lam j : ℂ)⁻¹) * (rep.lam j : ℂ) := by ring
      _ = 0 := hmul
  have href := rep.reflect_eval_eq hzinv hpole_inv
  rw [inv_inv] at href
  have hsub : z⁻¹ • (rep.reflect.eval z⁻¹ - z⁻¹ • rep.eval 0 - rep.derivZero) =
      (z ^ 2)⁻¹ • (rep.eval z - rep.eval 0 - z • rep.derivZero) := by
    rw [href, sq, mul_inv]
    ext u v
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    calc z⁻¹ * (z⁻¹ * rep.eval z u v - z⁻¹ * rep.eval 0 u v - rep.derivZero u v)
        = z⁻¹ * (z⁻¹ * (rep.eval z u v - rep.eval 0 u v) -
            (z⁻¹ * z) * rep.derivZero u v) := by
            rw [inv_mul_cancel₀ hz]
            ring
      _ = (z⁻¹ * z⁻¹) * (rep.eval z u v - rep.eval 0 u v - z * rep.derivZero u v) := by ring
  rw [hsub]
  exact mainStepRemainder_eq_purePole rep hz hpole

end AlgebraicStep

section MainReduction

variable {n : Type*} [Fintype n]

/-- **Theorem 3.5 (`\ref{reduction}`, `RationalFunction11.tex`, lines 775–786)**:
Let `f(z)` belong to the class `𝒢` with representation `rep : ClassGRep n d`. Then the
range-compressed negative partial inverse of `(f(z) - f(0) - f'(0) z) / z^2` onto
`range(∑_j λ_j⁻² C_j)` has a rational continuation `rep₁.eval` belonging to `𝒢` whose partial
McMillan degree strictly decreases (`δ(f₁) < δ(f)`) whenever `δ(f) > 0`. -/
theorem reductionStep_isInClassG_and_degree_lt {f : ℂ → Matrix n n ℂ}
    {d : ℕ} {rep : ClassGRep n d} (hrep : ∀ z ∉ rep.poleSet, f z = rep.eval z) :
    ∃ (σ m₁ : ℕ) (Q_V : Matrix n (Fin σ) ℂ) (rep₁ : ClassGRep n m₁),
      σ = (∑ j, (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j).rank ∧
      Q_Vᴴ * Q_V = 1 ∧
      (∀ j, Q_V * Q_Vᴴ * rep.C j = rep.C j ∧ rep.C j * (Q_V * Q_Vᴴ) = rep.C j) ∧
      IsInClassG rep₁.eval ∧
      rep₁.partialMcMillanDegree + σ ≤ rep.partialMcMillanDegree ∧
      (0 < rep.partialMcMillanDegree → rep₁.partialMcMillanDegree < rep.partialMcMillanDegree) ∧
      (∀ z : ℂ, z ≠ 0 → z ∉ rep.poleSet → z ∉ rep₁.poleSet →
        IsUnit (Q_Vᴴ * ((z ^ 2)⁻¹ • (f z - f 0 - z • rep.derivZero)) * Q_V) ∧
        -partialInverse Q_V (fun w => (w ^ 2)⁻¹ • (f w - f 0 - w • rep.derivZero)) z =
          rep₁.eval z) := by
  let C_step : Fin d → Matrix n n ℂ := fun j => (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j
  have hC_step_pos : ∀ j, (C_step j).PosSemidef := by
    intro j
    have hr : 0 ≤ ((rep.lam j) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    have h := posSemidef_smul_real (rep.C_posSemidef j) hr
    simpa only [C_step, Complex.ofReal_inv, Complex.ofReal_pow] using h
  have hrank_step : ∑ j, (C_step j).rank = rep.partialMcMillanDegree := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hl : (((rep.lam j : ℂ) ^ 2)⁻¹) ≠ 0 :=
      inv_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (rep.lam_pos j).ne'))
    exact rank_smul_of_ne_zero hl (rep.C j)
  obtain ⟨σ, m₁, Q_V, rep₁, hσ, hQ_orth, hQC_step, _, hdeg, hEval⟩ :=
    exists_negPartialInverse_rep rep.lam C_step rep.lam_pos hC_step_pos
  have hQC : ∀ j, Q_V * Q_Vᴴ * rep.C j = rep.C j ∧ rep.C j * (Q_V * Q_Vᴴ) = rep.C j := by
    intro j
    have hl2 : ((rep.lam j : ℂ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (rep.lam_pos j).ne')
    have h1 := congrArg (((rep.lam j : ℂ) ^ 2) • ·) (hQC_step j).1
    have h2 := congrArg (((rep.lam j : ℂ) ^ 2) • ·) (hQC_step j).2
    simp only [C_step, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hl2,
      one_smul] at h1 h2
    exact ⟨h1, h2⟩
  rw [hrank_step] at hdeg
  have hf0 : f 0 = rep.eval 0 := hrep 0 (rep.not_mem_poleSet_of_nonneg le_rfl)
  refine ⟨σ, m₁, Q_V, rep₁, hσ, hQ_orth, hQC, ⟨m₁, rep₁, fun _ _ => rfl⟩, hdeg, ?_, ?_⟩
  · intro hpos
    rw [← hrank_step] at hpos
    obtain ⟨_, _, _, _, _, hσ_pos', _, _, _, _, _⟩ :=
      partialMcMillanDegree_negPartialInverse_lt rep.lam C_step rep.lam_pos hC_step_pos hpos
    have hσ_pos : 0 < σ := by
      have hσ_eq : σ = (∑ j, C_step j).rank := hσ
      linarith [hσ_pos']
    omega
  · intro z hz0 hz_pole hz_pole₁
    have hpole : ∀ j, z + (rep.lam j : ℂ) ≠ 0 := by
      intro j hj
      exact hz_pole ⟨j, (eq_neg_of_add_eq_zero_left hj).symm⟩
    have hfn_eq : (z ^ 2)⁻¹ • (f z - f 0 - z • rep.derivZero) = purePoleEval rep.lam C_step z := by
      rw [hrep z hz_pole, hf0]
      exact mainStepRemainder_eq_purePole rep hz0 hpole
    have hpi_eq : partialInverse Q_V (fun w => (w ^ 2)⁻¹ • (f w - f 0 - w • rep.derivZero)) z =
        partialInverse Q_V (purePoleEval rep.lam C_step) z := by
      simp only [partialInverse_def, hfn_eq]
    rw [hfn_eq, hpi_eq]
    exact hEval z hpole hz_pole₁

/-- When `rep.partialMcMillanDegree = 0`, every pole weight `rep.C j` vanishes and `rep.eval z`
reduces to an affine function `z • rep.A + rep.B` with `rep.A ≥ 0` and `rep.B ≥ 0`. -/
theorem ClassGRep.eval_eq_affine_of_partialMcMillanDegree_eq_zero {d : ℕ} (rep : ClassGRep n d)
    (hdeg : rep.partialMcMillanDegree = 0) :
    (∀ j, rep.C j = 0) ∧ ∀ z : ℂ, rep.eval z = z • rep.A + rep.B := by
  have hC0 : ∀ j, rep.C j = 0 := by
    intro j
    have hr0 : (rep.C j).rank = 0 := by
      have hle : (rep.C j).rank ≤ rep.partialMcMillanDegree :=
        Finset.single_le_sum (f := fun i => (rep.C i).rank)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    obtain ⟨r, _, L, hr, _, hfac, _⟩ := posSemidef_factor (rep.C_posSemidef j)
    have hr' : r = 0 := hr.trans hr0
    rw [hfac]
    ext u v
    simp [Matrix.mul_apply, hr']
  refine ⟨hC0, fun z => ?_⟩
  simp [ClassGRep.eval_def, hC0]

end MainReduction

section MatrixContinuedFraction

/-- One reduction step `(σ, A, B, Q)` in the finite matrix continued-fraction expansion
(`RationalFunction11.tex`, Section 3.2, lines 788–793), carrying positive semidefinite matrix
coefficients `A, B ≥ 0` and an isometric range-compression frame `Q : Matrix n (Fin σ) ℂ`
(`Qᴴ * Q = 1`). -/
structure MatrixCFStep (n : Type*) [Fintype n] where
  /-- Rank `σ` of the compressed pole space at this stage. -/
  σ : ℕ
  /-- Linear coefficient `A ≥ 0` at this stage. -/
  A : Matrix n n ℂ
  /-- Constant coefficient `B ≥ 0` at this stage. -/
  B : Matrix n n ℂ
  /-- Isometric basis `Q : Matrix n (Fin σ) ℂ` (`Qᴴ * Q = 1`) of the range space. -/
  Q : Matrix n (Fin σ) ℂ
  /-- Positive semidefiniteness `A ≥ 0`. -/
  hA : A.PosSemidef
  /-- Positive semidefiniteness `B ≥ 0`. -/
  hB : B.PosSemidef
  /-- Isometry condition `Qᴴ * Q = 1`. -/
  hQ : Qᴴ * Q = 1

variable {n : Type*} [Fintype n]

/-- Recursive evaluation of the finite matrix continued-fraction expansion
(`RationalFunction11.tex`, Section 3.2, lines 788–793):
`f(z) = A₀ + B₀ z - z² [A₁ + B₁ z - z² [⋯]⁻¹]⁻¹`. -/
noncomputable def evalMatrixCF (A₀ B₀ : Matrix n n ℂ) : List (MatrixCFStep n) → ℂ → Matrix n n ℂ
  | [], z => A₀ + z • B₀
  | s :: rest, z => A₀ + z • B₀ - (z ^ 2) • partialInverse s.Q (evalMatrixCF s.A s.B rest) z

@[simp]
theorem evalMatrixCF_nil (A₀ B₀ : Matrix n n ℂ) (z : ℂ) :
    evalMatrixCF A₀ B₀ [] z = A₀ + z • B₀ :=
  rfl

@[simp]
theorem evalMatrixCF_cons (A₀ B₀ : Matrix n n ℂ) (s : MatrixCFStep n)
    (rest : List (MatrixCFStep n)) (z : ℂ) :
    evalMatrixCF A₀ B₀ (s :: rest) z =
      A₀ + z • B₀ - (z ^ 2) • partialInverse s.Q (evalMatrixCF s.A s.B rest) z :=
  rfl

/-- Recursive evaluation of the reflected finite matrix continued-fraction expansion
(`RationalFunction11.tex`, Section 3.2, lines 791–793):
`z f(1/z) = A₀ z + B₀ - [A₁ z + B₁ - [⋯]⁻¹]⁻¹`. -/
noncomputable def evalReflectedMatrixCF (A₀ B₀ : Matrix n n ℂ) :
    List (MatrixCFStep n) → ℂ → Matrix n n ℂ
  | [], z => z • A₀ + B₀
  | s :: rest, z =>
      z • A₀ + B₀ - partialInverse s.Q (evalReflectedMatrixCF s.A s.B rest) z

@[simp]
theorem evalReflectedMatrixCF_nil (A₀ B₀ : Matrix n n ℂ) (z : ℂ) :
    evalReflectedMatrixCF A₀ B₀ [] z = z • A₀ + B₀ :=
  rfl

@[simp]
theorem evalReflectedMatrixCF_cons (A₀ B₀ : Matrix n n ℂ) (s : MatrixCFStep n)
    (rest : List (MatrixCFStep n)) (z : ℂ) :
    evalReflectedMatrixCF A₀ B₀ (s :: rest) z =
      z • A₀ + B₀ - partialInverse s.Q (evalReflectedMatrixCF s.A s.B rest) z :=
  rfl

/-- Involutivity of negative range-compressed partial inversion on `V = range(Q)`:
if `Qᴴ * Q = 1`, `Q * Qᴴ * M = M = M * (Q * Qᴴ)`, `IsUnit (Qᴴ * M * Q)`, and
`M₁ = -partialInverse Q (fun _ => M) z`, then `IsUnit (Qᴴ * M₁ * Q)` and
`-partialInverse Q (fun _ => M₁) z = M`. -/
private lemma neg_partialInverse_involutive {σ : ℕ} {Q : Matrix n (Fin σ) ℂ}
    (hQ : Qᴴ * Q = 1) {M M₁ : Matrix n n ℂ}
    (hleft : Q * Qᴴ * M = M) (hright : M * (Q * Qᴴ) = M)
    (hunit : IsUnit (Qᴴ * M * Q)) (hM₁ : M₁ = -partialInverse Q (fun _ => M) 0) :
    IsUnit (Qᴴ * M₁ * Q) ∧ -partialInverse Q (fun _ => M₁) 0 = M := by
  set S : Matrix (Fin σ) (Fin σ) ℂ := Qᴴ * M * Q
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hS_mul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS_det
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hS_det
  have hQM₁Q : Qᴴ * M₁ * Q = -S⁻¹ := by
    rw [hM₁, partialInverse_def]
    calc Qᴴ * -(Q * S⁻¹ * Qᴴ) * Q
        = -((Qᴴ * Q) * S⁻¹ * (Qᴴ * Q)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -S⁻¹ := by rw [hQ, Matrix.one_mul, Matrix.mul_one]
  have hunit₁ : IsUnit (Qᴴ * M₁ * Q) := by
    rw [hQM₁Q]
    refine ⟨⟨-S⁻¹, -S, ?_, ?_⟩, rfl⟩
    · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hS_inv_mul]
    · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hS_mul]
  have hinv₁ : (-S⁻¹)⁻¹ = -S := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hS_mul]
  refine ⟨hunit₁, ?_⟩
  simp only [partialInverse_def]
  rw [hQM₁Q, hinv₁]
  calc -(Q * -S * Qᴴ)
      = (Q * Qᴴ) * M * (Q * Qᴴ) := by
          simp only [S, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    _ = M * (Q * Qᴴ) := by rw [hleft]
    _ = M := hright

/-- Scaling covariance of `partialInverse` under reflection `w ↦ w • R₁ w⁻¹` for `z ≠ 0`:
`partialInverse Q (fun w => w • R₁ w⁻¹) z = z⁻¹ • partialInverse Q R₁ z⁻¹` whenever
`IsUnit (Qᴴ * R₁ z⁻¹ * Q)`. -/
private lemma partialInverse_smul_inv {σ : ℕ} (Q : Matrix n (Fin σ) ℂ)
    (R₁ : ℂ → Matrix n n ℂ) {z : ℂ} (hz : z ≠ 0)
    (hunit : IsUnit (Qᴴ * R₁ z⁻¹ * Q)) :
    partialInverse Q (fun w => w • R₁ w⁻¹) z = z⁻¹ • partialInverse Q R₁ z⁻¹ := by
  set S : Matrix (Fin σ) (Fin σ) ℂ := Qᴴ * R₁ z⁻¹ * Q
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hS_det
  have hQ_smul : Qᴴ * (z • R₁ z⁻¹) * Q = z • S := by
    simp only [S, Matrix.mul_smul, Matrix.smul_mul]
  have hsmul_inv : (z • S)⁻¹ = z⁻¹ • S⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hz, one_smul, hS_inv_mul]
  simp only [partialInverse_def]
  rw [hQ_smul, hsmul_inv, Matrix.mul_smul, Matrix.smul_mul]

/-- Denominator-cleared determinant polynomial `det(∏ k, (X + λ_k) • (Q_Vᴴ * rep₁.eval X * Q_V))`
used to certify that `IsUnit (Q_Vᴴ * rep₁.eval z * Q_V)` holds outside a finite `Finset ℂ` of
roots (`RationalFunction11.tex`, Section 3.2). -/
private noncomputable def clearedCompressedDetPoly {σ m₁ : ℕ}
    (Q_V : Matrix n (Fin σ) ℂ) (rep₁ : ClassGRep n m₁) : Polynomial ℂ :=
  let P : Polynomial ℂ := ∏ k : Fin m₁, (Polynomial.X + Polynomial.C (rep₁.lam k : ℂ))
  let P_erase : Fin m₁ → Polynomial ℂ := fun k =>
    ∏ i ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (rep₁.lam i : ℂ))
  let M_poly : Matrix n n (Polynomial ℂ) := fun u v =>
    (Polynomial.X * Polynomial.C (rep₁.A u v) + Polynomial.C (rep₁.B u v)) * P -
      ∑ k : Fin m₁, Polynomial.C (rep₁.C k u v) * P_erase k
  ((Q_Vᴴ.map Polynomial.C) * M_poly * (Q_V.map Polynomial.C)).det

private lemma clearedCompressedDetPoly_eval {σ m₁ : ℕ}
    (Q_V : Matrix n (Fin σ) ℂ) (rep₁ : ClassGRep n m₁) {z : ℂ} (hz : z ∉ rep₁.poleSet) :
    (clearedCompressedDetPoly Q_V rep₁).eval z =
      (∏ k : Fin m₁, (z + (rep₁.lam k : ℂ))) ^ σ *
        (Q_Vᴴ * rep₁.eval z * Q_V).det := by
  have hzk : ∀ k : Fin m₁, z + (rep₁.lam k : ℂ) ≠ 0 := fun k hk =>
    hz ⟨k, (eq_neg_of_add_eq_zero_left hk).symm⟩
  let ev : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom z
  let P : Polynomial ℂ := ∏ k : Fin m₁, (Polynomial.X + Polynomial.C (rep₁.lam k : ℂ))
  let P_erase : Fin m₁ → Polynomial ℂ := fun k =>
    ∏ i ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (rep₁.lam i : ℂ))
  let M_poly : Matrix n n (Polynomial ℂ) := fun u v =>
    (Polynomial.X * Polynomial.C (rep₁.A u v) + Polynomial.C (rep₁.B u v)) * P -
      ∑ k : Fin m₁, Polynomial.C (rep₁.C k u v) * P_erase k
  have hP_ev : P.eval z = ∏ k : Fin m₁, (z + (rep₁.lam k : ℂ)) := by
    change ev P = _
    simp [ev, P]
  have hPe_ev : ∀ k : Fin m₁,
      (P_erase k).eval z = ∏ i ∈ Finset.univ.erase k, (z + (rep₁.lam i : ℂ)) := by
    intro k
    change ev (P_erase k) = _
    simp [ev, P_erase]
  have hM_ev : M_poly.map ev = (ev P) • rep₁.eval z := by
    ext u v
    change (M_poly u v).eval z = P.eval z * rep₁.eval z u v
    simp only [M_poly, ClassGRep.eval_def, Matrix.sub_apply, Matrix.add_apply,
      Matrix.sum_apply, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [mul_sub]
    refine congrArg₂ (fun a b : ℂ => a - b) ?_ ?_
    · simp only [hP_ev, Matrix.smul_apply, smul_eq_mul]
      ring
    · simp only [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
      refine Finset.sum_congr (M := ℂ) rfl fun k _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Matrix.smul_apply, smul_eq_mul, hP_ev, hPe_ev]
      have hprod : ∏ i : Fin m₁, (z + (rep₁.lam i : ℂ)) =
          (z + (rep₁.lam k : ℂ)) * ∏ i ∈ Finset.univ.erase k, (z + (rep₁.lam i : ℂ)) :=
        (Finset.mul_prod_erase Finset.univ (fun i => z + (rep₁.lam i : ℂ)) (Finset.mem_univ k)).symm
      rw [hprod]
      field_simp [hzk k]
  have hQH_ev : (Q_Vᴴ.map Polynomial.C).map ev = Q_Vᴴ := by
    ext i u
    simp [ev]
  have hQ_ev : (Q_V.map Polynomial.C).map ev = Q_V := by
    ext u j
    simp [ev]
  have hdet_ev : ev (clearedCompressedDetPoly Q_V rep₁) =
      (((Q_Vᴴ.map Polynomial.C) * M_poly * (Q_V.map Polynomial.C)).map ev).det := by
    dsimp only [clearedCompressedDetPoly]
    exact RingHom.map_det ev _
  change ev (clearedCompressedDetPoly Q_V rep₁) = _
  rw [hdet_ev, Matrix.map_mul, Matrix.map_mul, hQH_ev, hM_ev, hQ_ev]
  change (Q_Vᴴ * (P.eval z • rep₁.eval z) * Q_V).det = _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.det_smul, Fintype.card_fin, hP_ev]

/-- Cofinite invertibility of `Q_Vᴴ * rep₁.eval z * Q_V`: at `z = 1`,
`IsUnit (Q_Vᴴ * rep₁.eval 1 * Q_V)` holds by involutivity from `exists_negPartialInverse_rep`,
so the cleared determinant polynomial is nonzero at `X = 1` and `IsUnit (Q_Vᴴ * rep₁.eval z * Q_V)`
holds for all `z ∉ rep₁.poleSet` outside the finite root set of
`clearedCompressedDetPoly Q_V rep₁`. -/
private lemma exists_finset_isUnit_compressed {d σ m₁ : ℕ} (rep : ClassGRep n d)
    (Q_V : Matrix n (Fin σ) ℂ) (rep₁ : ClassGRep n m₁)
    (hQ : Q_Vᴴ * Q_V = 1)
    (hQC : ∀ j, Q_V * Q_Vᴴ * (((rep.lam j : ℂ) ^ 2)⁻¹ • rep.C j) =
      (((rep.lam j : ℂ) ^ 2)⁻¹ • rep.C j) ∧
      (((rep.lam j : ℂ) ^ 2)⁻¹ • rep.C j) * (Q_V * Q_Vᴴ) =
        (((rep.lam j : ℂ) ^ 2)⁻¹ • rep.C j))
    (hEval : ∀ z : ℂ, (∀ j, z + (rep.lam j : ℂ) ≠ 0) → z ∉ rep₁.poleSet →
      IsUnit (Q_Vᴴ * purePoleEval rep.lam
        (fun j => (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j) z * Q_V) ∧
      -partialInverse Q_V (purePoleEval rep.lam
        (fun j => (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j)) z = rep₁.eval z) :
    ∃ roots : Finset ℂ,
      ∀ z : ℂ, z ∉ rep₁.poleSet → z ∉ roots → IsUnit (Q_Vᴴ * rep₁.eval z * Q_V) := by
  let C_step : Fin d → Matrix n n ℂ := fun j => (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j
  have h1_pole : ∀ j, (1 : ℂ) + (rep.lam j : ℂ) ≠ 0 := by
    intro j h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [rep.lam_pos j]
  have h1_pole₁ : (1 : ℂ) ∉ rep₁.poleSet := by
    simpa using rep₁.not_mem_poleSet_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  obtain ⟨hunitR1, hrep₁1⟩ := hEval 1 h1_pole h1_pole₁
  have hleft1 : Q_V * Q_Vᴴ * purePoleEval rep.lam C_step 1 = purePoleEval rep.lam C_step 1 := by
    simp only [purePoleEval_def, C_step, Matrix.mul_neg, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, (hQC j).1]
  have hright1 : purePoleEval rep.lam C_step 1 * (Q_V * Q_Vᴴ) = purePoleEval rep.lam C_step 1 := by
    simp only [purePoleEval_def, C_step, Matrix.neg_mul, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, (hQC j).2]
  have hunit1 : IsUnit (Q_Vᴴ * rep₁.eval 1 * Q_V) :=
    (neg_partialInverse_involutive hQ hleft1 hright1 hunitR1 hrep₁1.symm).1
  have hpoly_ne : clearedCompressedDetPoly Q_V rep₁ ≠ 0 := by
    intro h0
    have hev0 : (clearedCompressedDetPoly Q_V rep₁).eval 1 = 0 := by simp [h0]
    rw [clearedCompressedDetPoly_eval Q_V rep₁ h1_pole₁] at hev0
    rcases mul_eq_zero.mp hev0 with hprod0 | hdet0
    · obtain ⟨k, _, hk0⟩ := Finset.prod_eq_zero_iff.mp (eq_zero_of_pow_eq_zero hprod0)
      have hre := congrArg Complex.re hk0
      simp at hre
      linarith [rep₁.lam_pos k]
    · exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit1).ne_zero hdet0
  refine ⟨(clearedCompressedDetPoly Q_V rep₁).roots.toFinset, fun z hz_pole₁ hz_root => ?_⟩
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq] at hz_root
  have hev_ne : (clearedCompressedDetPoly Q_V rep₁).eval z ≠ 0 := fun hev0 =>
    hz_root ⟨hpoly_ne, hev0⟩
  rw [clearedCompressedDetPoly_eval Q_V rep₁ hz_pole₁] at hev_ne
  have hdet_ne : (Q_Vᴴ * rep₁.eval z * Q_V).det ≠ 0 := right_ne_zero_of_mul hev_ne
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit

/-- One-step direct and reflected matrix continued-fraction identities (`RationalFunction11.tex`,
Section 3.2, lines 788–793) for a reduction step `(σ, rep₁.eval 0, rep₁.derivZero, Q_V)`. -/
private lemma oneStep_matrixCF_and_reflected {d σ m₁ : ℕ} (rep : ClassGRep n d)
    (Q_V : Matrix n (Fin σ) ℂ) (rep₁ : ClassGRep n m₁)
    (hQ : Q_Vᴴ * Q_V = 1)
    (hQC : ∀ j, Q_V * Q_Vᴴ * (((rep.lam j : ℂ) ^ 2)⁻¹ • rep.C j) =
      (((rep.lam j : ℂ) ^ 2)⁻¹ • rep.C j) ∧
      (((rep.lam j : ℂ) ^ 2)⁻¹ • rep.C j) * (Q_V * Q_Vᴴ) =
        (((rep.lam j : ℂ) ^ 2)⁻¹ • rep.C j))
    (hEval : ∀ z : ℂ, (∀ j, z + (rep.lam j : ℂ) ≠ 0) → z ∉ rep₁.poleSet →
      IsUnit (Q_Vᴴ * purePoleEval rep.lam
        (fun j => (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j) z * Q_V) ∧
      -partialInverse Q_V (purePoleEval rep.lam
        (fun j => (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j)) z = rep₁.eval z) :
    (∀ z : ℂ, z ≠ 0 → z ∉ rep.poleSet → z ∉ rep₁.poleSet →
      IsUnit (Q_Vᴴ * rep₁.eval z * Q_V) ∧
      rep.eval z =
        rep.eval 0 + z • rep.derivZero - (z ^ 2) • partialInverse Q_V rep₁.eval z) ∧
    (∀ z : ℂ, z ≠ 0 → z⁻¹ ∉ rep.poleSet → z⁻¹ ∉ rep₁.poleSet →
      z • rep.eval z⁻¹ =
        z • rep.eval 0 + rep.derivZero -
          partialInverse Q_V (fun w => w • rep₁.eval w⁻¹) z) := by
  let C_step : Fin d → Matrix n n ℂ := fun j => (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j
  have hdirect : ∀ z : ℂ, z ≠ 0 → z ∉ rep.poleSet → z ∉ rep₁.poleSet →
      IsUnit (Q_Vᴴ * rep₁.eval z * Q_V) ∧
      rep.eval z =
        rep.eval 0 + z • rep.derivZero - (z ^ 2) • partialInverse Q_V rep₁.eval z := by
    intro z hz0 hz_pole hz_pole₁
    have hpole : ∀ j, z + (rep.lam j : ℂ) ≠ 0 := fun j hj =>
      hz_pole ⟨j, (eq_neg_of_add_eq_zero_left hj).symm⟩
    obtain ⟨hunitR, hrep₁_eq⟩ := hEval z hpole hz_pole₁
    have hleft : Q_V * Q_Vᴴ * purePoleEval rep.lam C_step z = purePoleEval rep.lam C_step z := by
      simp only [purePoleEval_def, C_step, Matrix.mul_neg, Matrix.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, (hQC j).1]
    have hright : purePoleEval rep.lam C_step z * (Q_V * Q_Vᴴ) = purePoleEval rep.lam C_step z := by
      simp only [purePoleEval_def, C_step, Matrix.neg_mul, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, (hQC j).2]
    have hrep₁_eq' : rep₁.eval z =
      -partialInverse Q_V (fun _ => purePoleEval rep.lam C_step z) 0 := by
      simpa only [partialInverse_def] using hrep₁_eq.symm
    obtain ⟨hunit₁, hinv₁⟩ := neg_partialInverse_involutive hQ hleft hright hunitR hrep₁_eq'
    have hinv₁' : -partialInverse Q_V rep₁.eval z = purePoleEval rep.lam C_step z := by
      simpa only [partialInverse_def] using hinv₁
    have hrem := mainStepRemainder_eq_purePole rep hz0 hpole
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    have hdiff : rep.eval z - rep.eval 0 - z • rep.derivZero =
        (z ^ 2) • purePoleEval rep.lam C_step z := by
      rw [← hrem, smul_smul, mul_inv_cancel₀ hz2, one_smul]
    refine ⟨hunit₁, ?_⟩
    rw [← hinv₁', smul_neg] at hdiff
    calc rep.eval z = (rep.eval z - rep.eval 0 - z • rep.derivZero) +
          (rep.eval 0 + z • rep.derivZero) := by abel
      _ = -((z ^ 2) • partialInverse Q_V rep₁.eval z) +
          (rep.eval 0 + z • rep.derivZero) := by rw [hdiff]
      _ = rep.eval 0 + z • rep.derivZero - (z ^ 2) • partialInverse Q_V rep₁.eval z := by abel
  refine ⟨hdirect, fun z hz0 hzinv_pole hzinv_pole₁ => ?_⟩
  have hzinv0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
  obtain ⟨hunit_inv, hdir_inv⟩ := hdirect z⁻¹ hzinv0 hzinv_pole hzinv_pole₁
  have hpi_ref := partialInverse_smul_inv Q_V rep₁.eval hz0 hunit_inv
  rw [hdir_inv, hpi_ref, smul_sub, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hz0, one_smul]
  have hpow : z * z⁻¹ ^ 2 = z⁻¹ := by
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
  rw [hpow]

private theorem matrix_continued_fraction_aux :
    ∀ (k d : ℕ) (rep : ClassGRep n d), rep.partialMcMillanDegree ≤ k →
      ∃ (steps : List (MatrixCFStep n)) (bad : Finset ℂ),
        steps.length ≤ rep.partialMcMillanDegree ∧
        ∀ z : ℂ, z ∉ bad →
          rep.eval z = evalMatrixCF (rep.eval 0) rep.derivZero steps z ∧
          z • rep.eval z⁻¹ = evalReflectedMatrixCF (rep.eval 0) rep.derivZero steps z := by
  intro k
  induction k with
  | zero =>
    intro d rep hk
    have hdeg0 : rep.partialMcMillanDegree = 0 := Nat.eq_zero_of_le_zero hk
    obtain ⟨hC0, haff⟩ := rep.eval_eq_affine_of_partialMcMillanDegree_eq_zero hdeg0
    have hev0 : rep.eval 0 = rep.B := by simpa using haff 0
    have hderiv0 : rep.derivZero = rep.A := by
      simp [ClassGRep.derivZero_def, hC0]
    refine ⟨[], {0}, by simp, fun z hz => ?_⟩
    have hz0 : z ≠ 0 := by simpa using hz
    rw [hev0, hderiv0, evalMatrixCF_nil, evalReflectedMatrixCF_nil, haff z, haff z⁻¹]
    refine ⟨by abel, ?_⟩
    rw [smul_add, smul_smul, mul_inv_cancel₀ hz0, one_smul]
    abel
  | succ k ih =>
    intro d rep hk
    by_cases hdeg0 : rep.partialMcMillanDegree = 0
    · exact ih d rep (by omega)
    · have hpos : 0 < rep.partialMcMillanDegree := Nat.pos_of_ne_zero hdeg0
      let C_step : Fin d → Matrix n n ℂ := fun j => (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j
      have hC_step_pos : ∀ j, (C_step j).PosSemidef := by
        intro j
        have hr : 0 ≤ ((rep.lam j) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
        have h := posSemidef_smul_real (rep.C_posSemidef j) hr
        simpa only [C_step, Complex.ofReal_inv, Complex.ofReal_pow] using h
      have hrank_step : ∑ j, (C_step j).rank = rep.partialMcMillanDegree := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hl : (((rep.lam j : ℂ) ^ 2)⁻¹) ≠ 0 :=
          inv_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (rep.lam_pos j).ne'))
        exact rank_smul_of_ne_zero hl (rep.C j)
      obtain ⟨σ, m₁, Q_V, rep₁, hσ, hQ, hQC, _, hdeg, hEval⟩ :=
        exists_negPartialInverse_rep rep.lam C_step rep.lam_pos hC_step_pos
      have hσ_pos : 0 < σ := by
        have hpos' : 0 < ∑ j, (C_step j).rank := by rw [hrank_step]; exact hpos
        obtain ⟨_, _, _, _, _, hσ_pos', _, _, _, _, _⟩ :=
          partialMcMillanDegree_negPartialInverse_lt rep.lam C_step rep.lam_pos hC_step_pos hpos'
        linarith
      rw [hrank_step] at hdeg
      have hdeg₁_lt : rep₁.partialMcMillanDegree < rep.partialMcMillanDegree := by omega
      obtain ⟨rest, bad₁, hrest_len, hrest_eval⟩ := ih m₁ rep₁ (by omega)
      obtain ⟨roots₁, _⟩ := exists_finset_isUnit_compressed rep Q_V rep₁ hQ hQC hEval
      obtain ⟨hstep_dir, hstep_ref⟩ := oneStep_matrixCF_and_reflected rep Q_V rep₁ hQ hQC hEval
      let s : MatrixCFStep n :=
        { σ := σ
          A := rep₁.eval 0
          B := rep₁.derivZero
          Q := Q_V
          hA := by rw [ClassGRep.eval_zero]; exact rep₁.at_zero_posSemidef
          hB := rep₁.derivZero_posSemidef
          hQ := hQ }
      let bad : Finset ℂ :=
        insert 0
          (bad₁ ∪ roots₁ ∪
            (Finset.univ.image fun j : Fin d => -(rep.lam j : ℂ)) ∪
            (Finset.univ.image fun j : Fin d => (-(rep.lam j : ℂ))⁻¹) ∪
            (Finset.univ.image fun k : Fin m₁ => -(rep₁.lam k : ℂ)) ∪
            (Finset.univ.image fun k : Fin m₁ => (-(rep₁.lam k : ℂ))⁻¹))
      refine ⟨s :: rest, bad, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro z hz
        simp only [bad, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, not_or, not_exists] at hz
        obtain ⟨hz0, ⟨⟨⟨⟨⟨hz_bad₁, _⟩, hz_pole⟩, hzinv_pole⟩, hz_pole₁⟩, hzinv_pole₁⟩⟩ := hz
        have hz_not_pole : z ∉ rep.poleSet := by rintro ⟨j, hj⟩; exact hz_pole j hj
        have hzinv_not_pole : z⁻¹ ∉ rep.poleSet := by
          rintro ⟨j, hj⟩
          dsimp only at hj
          exact hzinv_pole j (by rw [hj, inv_inv])
        have hz_not_pole₁ : z ∉ rep₁.poleSet := by rintro ⟨k, hk⟩; exact hz_pole₁ k hk
        have hzinv_not_pole₁ : z⁻¹ ∉ rep₁.poleSet := by
          rintro ⟨k, hk⟩
          dsimp only at hk
          exact hzinv_pole₁ k (by rw [hk, inv_inv])
        obtain ⟨hih_dir, hih_ref⟩ := hrest_eval z hz_bad₁
        refine ⟨?_, ?_⟩
        · rw [evalMatrixCF_cons]
          have hpi : partialInverse s.Q (evalMatrixCF s.A s.B rest) z =
              partialInverse Q_V rep₁.eval z := by
            simp only [partialInverse_def, s, hih_dir]
          rw [hpi]
          exact (hstep_dir z hz0 hz_not_pole hz_not_pole₁).2
        · rw [evalReflectedMatrixCF_cons]
          have hpi : partialInverse s.Q (evalReflectedMatrixCF s.A s.B rest) z =
              partialInverse Q_V (fun w => w • rep₁.eval w⁻¹) z := by
            simp only [partialInverse_def, s, hih_ref]
          rw [hpi]
          exact hstep_ref z hz0 hzinv_not_pole hzinv_not_pole₁

/-- **Finite Matrix Continued-Fraction Expansion (`RationalFunction11.tex`, Section 3.2,
lines 788–793)**: Every `rep : ClassGRep n d` admits a finite sequence of reduction steps
`steps : List (MatrixCFStep n)` of length at most `rep.partialMcMillanDegree` and a finite
exceptional set `bad : Finset ℂ` such that for all `z ∉ bad`,
`rep.eval z = evalMatrixCF (rep.eval 0) rep.derivZero steps z` and
`z • rep.eval z⁻¹ = evalReflectedMatrixCF (rep.eval 0) rep.derivZero steps z`. -/
theorem exists_matrix_continued_fraction {d : ℕ} (rep : ClassGRep n d) :
    ∃ (steps : List (MatrixCFStep n)) (bad : Finset ℂ),
      steps.length ≤ rep.partialMcMillanDegree ∧
      ∀ z : ℂ, z ∉ bad →
        rep.eval z = evalMatrixCF (rep.eval 0) rep.derivZero steps z ∧
        z • rep.eval z⁻¹ = evalReflectedMatrixCF (rep.eval 0) rep.derivZero steps z :=
  matrix_continued_fraction_aux rep.partialMcMillanDegree d rep le_rfl

end MatrixContinuedFraction

section NonVacuityWitness

/-- Explicit `2 × 2` pole grid `λ = (1, 2)` for the non-commuting class `𝒢` witness. -/
private def witnessLam : Fin 2 → ℝ
  | 0 => 1
  | 1 => 2

/-- Explicit `2 × 2` rank-1 matrix weights `C₀ = diag(1, 0)` and `C₁ = ½ [[1, 1], [1, 1]]`, which
are positive semidefinite and fail to commute (`C₀ C₁ ≠ C₁ C₀`). -/
private noncomputable def witnessC : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 0]
  | 1 => ((2 : ℂ)⁻¹) • !![1, 1; 1, 1]

private lemma witnessC_posSemidef (j : Fin 2) : (witnessC j).PosSemidef := by
  fin_cases j
  · have hfac : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
        (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ) * (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ)ᴴ := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    dsimp only [witnessC]
    rw [hfac]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  · have hfac : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ) =
        (!![1; 1] : Matrix (Fin 2) (Fin 1) ℂ) * (!![1; 1] : Matrix (Fin 2) (Fin 1) ℂ)ᴴ := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    dsimp only [witnessC]
    rw [hfac]
    have hr := posSemidef_smul_real
      (Matrix.posSemidef_self_mul_conjTranspose (!![1; 1] : Matrix (Fin 2) (Fin 1) ℂ))
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
    simpa [Complex.ofReal_inv] using hr

/-- Helper: a `2 × 1` outer product `L * Lᴴ` with nonzero `(0, 0)` entry has rank `1`. -/
private lemma rank_outer_fin2_fin1_eq_one (L : Matrix (Fin 2) (Fin 1) ℂ)
    (h00 : (L * Lᴴ) 0 0 ≠ 0) :
    (L * Lᴴ).rank = 1 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_width L
  · by_contra hlt
    have hr0 : (L * Lᴴ).rank = 0 := by omega
    obtain ⟨r, _, M, hr, _, hfac, _⟩ :=
      posSemidef_factor (Matrix.posSemidef_self_mul_conjTranspose L)
    have hr' : r = 0 := hr.trans hr0
    have hzero : (L * Lᴴ) 0 0 = 0 := by
      rw [hfac]
      simp [Matrix.mul_apply, hr']
    exact h00 hzero

/-- Explicit `2 × 2` non-commuting representation in `𝒢` (`A = I₂`, `B = 2 I₂`, `λ = (1, 2)`). -/
private noncomputable def noncommutingClassGWitness : ClassGRep (Fin 2) 2 where
  A := 1
  B := (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  lam := witnessLam
  C := witnessC
  A_posSemidef := Matrix.PosSemidef.one
  B_posSemidef := by
    have hr := posSemidef_smul_real (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ))
      (show (0 : ℝ) ≤ 2 by norm_num)
    simpa using hr
  lam_pos := fun j => by fin_cases j <;> norm_num [witnessLam]
  lam_injective := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [witnessLam]
  C_posSemidef := witnessC_posSemidef
  at_zero_posSemidef := by
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ∑ j : Fin 2, ((witnessLam j : ℂ)⁻¹) • witnessC j
    have h00 : M 0 0 = (3 / 4 : ℂ) := by
      simp [M, Fin.sum_univ_two, witnessLam, witnessC]; norm_num
    have h01 : M 0 1 = -(1 / 4 : ℂ) := by
      simp [M, Fin.sum_univ_two, witnessLam, witnessC]; norm_num
    have h10 : M 1 0 = -(1 / 4 : ℂ) := by
      simp [M, Fin.sum_univ_two, witnessLam, witnessC]; norm_num
    have h11 : M 1 1 = (7 / 4 : ℂ) := by
      simp [M, Fin.sum_univ_two, witnessLam, witnessC]; norm_num
    change M.PosSemidef
    refine posSemidef_of_isHermitian_of_forall_dotProduct ?_ fun x => ?_
    · ext i k
      fin_cases i <;> fin_cases k <;> simp [Matrix.conjTranspose_apply, h00, h01, h10, h11]
    · have hquad : star x ⬝ᵥ M.mulVec x =
          star (x 0) * ((3 / 4 : ℂ) * x 0 + -(1 / 4 : ℂ) * x 1) +
          star (x 1) * (-(1 / 4 : ℂ) * x 0 + (7 / 4 : ℂ) * x 1) := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h01, h10, h11]
      rw [hquad, Complex.nonneg_iff]
      refine ⟨?_, ?_⟩
      · have hre : (star (x 0) * ((3 / 4 : ℂ) * x 0 + -(1 / 4 : ℂ) * x 1) +
            star (x 1) * (-(1 / 4 : ℂ) * x 0 + (7 / 4 : ℂ) * x 1)).re =
            (1 / 2 : ℝ) * ((x 0).re ^ 2 + (x 0).im ^ 2) +
            (3 / 2 : ℝ) * ((x 1).re ^ 2 + (x 1).im ^ 2) +
            (1 / 4 : ℝ) * (((x 0).re - (x 1).re) ^ 2 + ((x 0).im - (x 1).im) ^ 2) := by
          simp [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        rw [hre]
        positivity
      · simp [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring

/-- **Joint Non-Vacuity & Non-Commuting Witness**: `noncommutingClassGWitness` lies in `𝒢`,
has positive partial McMillan degree `2`, has non-commuting matrix weights `C₀ C₁ ≠ C₁ C₀`
(as well as non-commuting `Re f(i)` and `Im f(i)`), and undergoes strict degree reduction under
Theorem 3.5. -/
theorem exists_noncommuting_classG_witness :
    ∃ (rep : ClassGRep (Fin 2) 2),
      IsInClassG rep.eval ∧
      rep.partialMcMillanDegree = 2 ∧
      rep.C 0 * rep.C 1 ≠ rep.C 1 * rep.C 0 ∧
      ∃ (m₁ : ℕ) (rep₁ : ClassGRep (Fin 2) m₁),
        IsInClassG rep₁.eval ∧ rep₁.partialMcMillanDegree < rep.partialMcMillanDegree := by
  have hr0 : (noncommutingClassGWitness.C 0).rank = 1 := by
    have hfac : noncommutingClassGWitness.C 0 =
        (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ) * (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ)ᴴ := by
      ext i k; fin_cases i <;> fin_cases k <;>
        simp [noncommutingClassGWitness, witnessC, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hfac]
    exact rank_outer_fin2_fin1_eq_one _ (by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply])
  have hr1 : (noncommutingClassGWitness.C 1).rank = 1 := by
    have hfac : noncommutingClassGWitness.C 1 =
        (((2 : ℂ)⁻¹) • (!![1; 1] : Matrix (Fin 2) (Fin 1) ℂ)) *
          (!![1; 1] : Matrix (Fin 2) (Fin 1) ℂ)ᴴ := by
      ext i k; fin_cases i <;> fin_cases k <;>
        simp [noncommutingClassGWitness, witnessC, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hfac]
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left _ _).trans (by
        simpa using Matrix.rank_le_card_width
          (((2 : ℂ)⁻¹) • (!![1; 1] : Matrix (Fin 2) (Fin 1) ℂ)))
    · by_contra hlt
      have hr0' : ((((2 : ℂ)⁻¹) • (!![1; 1] : Matrix (Fin 2) (Fin 1) ℂ)) *
          (!![1; 1] : Matrix (Fin 2) (Fin 1) ℂ)ᴴ).rank = 0 := by omega
      obtain ⟨r, _, M, hr, _, hfac', _⟩ :=
        posSemidef_factor (hfac ▸ noncommutingClassGWitness.C_posSemidef 1)
      have hr' : r = 0 := hr.trans hr0'
      have hzero : noncommutingClassGWitness.C 1 0 0 = 0 := by
        rw [hfac, hfac']
        simp [Matrix.mul_apply, hr']
      simp [noncommutingClassGWitness, witnessC] at hzero
  have hdeg2 : noncommutingClassGWitness.partialMcMillanDegree = 2 := by
    simp [ClassGRep.partialMcMillanDegree_def, Fin.sum_univ_two, hr0, hr1]
  refine ⟨noncommutingClassGWitness, ⟨2, noncommutingClassGWitness, fun _ _ => rfl⟩,
    hdeg2, ?_, ?_⟩
  · intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [noncommutingClassGWitness, witnessC, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · obtain ⟨_, m₁, _, rep₁, _, _, _, hG₁, _, hlt, _⟩ :=
      reductionStep_isInClassG_and_degree_lt
        (f := noncommutingClassGWitness.eval) (fun _ _ => rfl)
    exact ⟨m₁, rep₁, hG₁, hlt (by omega)⟩

end NonVacuityWitness

end Papers.arxiv_2206_02926
